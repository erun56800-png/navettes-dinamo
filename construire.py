"""Construit navettes-dinamo.html à partir des horaires officiels (GTFS) du réseau Dinamo.

Usage :
    py construire.py                 télécharge les horaires et met la page à jour si besoin
    py construire.py chemin/gtfs.zip utilise un GTFS déjà téléchargé
    py construire.py --forcer        remplace la page même si les données semblent anormales

Aucune bibliothèque à installer : Python 3.9+ suffit.
"""
import csv
import hashlib
import io
import json
import math
import sys
import urllib.request
import zipfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import date, timedelta
from pathlib import Path

URL_GTFS = "https://www.data.gouv.fr/api/1/datasets/r/7ec415c9-a963-40fc-8350-7ca77cb824c8"
URL_COMMUNE = "https://geo.api.gouv.fr/communes?lat={}&lon={}&fields=nom"
ICI = Path(__file__).resolve().parent
JOURS = "monday tuesday wednesday thursday friday saturday sunday".split()
NOMS_JOURS = "lundi mardi mercredi jeudi vendredi samedi dimanche".split()
PAS = 10  # finesse (m) du calage des arrêts sur le tracé

# Autres réseaux en correspondance : nom affiché, adresse du GTFS, distance maximale (m)
# entre leur arrêt et l'arrêt Dinamo. Une gare peut être un peu plus loin.
AUTRES_RESEAUX = [
    ("TER", "https://eu.ftp.opendatasoft.com/sncf/plandata/Export_OpenData_SNCF_GTFS_NewTripId.zip", 200),
    ("Cars BreizhGo des Côtes-d'Armor",
     "https://www.korrigo.bzh/ftp/OPENDATA/BREIZHGO_CAR_22.gtfs.zip", 100),
    ("Cars BreizhGo d'Ille-et-Vilaine",
     "https://www.korrigo.bzh/ftp/OPENDATA/BREIZHGO_CAR_35.gtfs.zip", 100),
]


def telecharger(url, timeout=60):
    req = urllib.request.Request(url, headers={"User-Agent": "simulateur-navettes"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def lire_gtfs(octets):
    z = zipfile.ZipFile(io.BytesIO(octets))

    def table(nom):
        with z.open(nom + ".txt") as f:
            return list(csv.DictReader(io.TextIOWrapper(f, "utf-8-sig")))

    return {n: table(n) for n in
            "routes trips stops stop_times shapes calendar calendar_dates feed_info".split()}


def services_par_jour(g, aujourdhui):
    """Pour chaque jour de semaine, les services du prochain jour où des bus circulent.

    On obtient ainsi les horaires en vigueur, sans être gêné par les jours fériés ni par
    les trous du calendrier. Renvoie aussi les dates retenues et le dernier jour couvert."""
    exceptions = defaultdict(dict)
    for c in g["calendar_dates"]:
        exceptions[c["date"]][c["service_id"]] = c["exception_type"]
    utiles = {t["service_id"] for t in g["trips"]}
    dates = [c[k] for c in g["calendar"] for k in ("start_date", "end_date")] + list(exceptions)
    jour, fin = date.fromisoformat(min(dates)), date.fromisoformat(max(dates))
    choix, retenus, dernier = [frozenset()] * 7, [None] * 7, None
    while jour <= fin:
        k, js = jour.strftime("%Y%m%d"), jour.weekday()
        actifs = {c["service_id"] for c in g["calendar"]
                  if c["start_date"] <= k <= c["end_date"] and c[JOURS[js]] == "1"}
        for sid, typ in exceptions[k].items():
            (actifs.add if typ == "1" else actifs.discard)(sid)
        actifs &= utiles
        if actifs:
            dernier = jour
            if jour >= aujourdhui and not choix[js]:
                choix[js], retenus[js] = frozenset(actifs), jour
        jour += timedelta(days=1)
    return choix, retenus, dernier


def horaires(d):
    """Horaires de chaque ligne, sous une forme comparable d'une version à l'autre."""
    res = defaultdict(set)
    for c in d["courses"]:
        m = d["motifs"][c["m"]]
        noms = tuple(d["arrets"][a][0] for a in m["a"])
        res[d["lignes"][m["l"]]["n"]].update((j, noms, tuple(c["h"])) for j in c["j"])
    return res


def page_actuelle(fichier):
    if not fichier.exists():
        return None
    for ligne in fichier.read_text("utf-8").splitlines():
        if ligne.startswith("const D = {"):
            return json.loads(ligne[len("const D = "):].rstrip(";"))
    return None


def anomalies(d, ancien, ecart):
    """Raisons de ne pas remplacer une page qui fonctionne par des données douteuses."""
    pb = [f"aucune course le {nom}" for j, nom in enumerate(NOMS_JOURS[:6])
          if not any(j in c["j"] for c in d["courses"])]
    if ecart > 200:
        pb.append(f"un arrêt est à {ecart:.0f} m du tracé de sa ligne")
    if ancien and len(d["courses"]) < len(ancien["courses"]) / 2:
        pb.append(f"{len(d['courses'])} courses au lieu de {len(ancien['courses'])}")
    return pb


def metres(a, b):
    """Distance entre deux points (lat, lon) entiers en 1e-5 degré. Même formule dans la page."""
    kx = math.cos(math.radians((a[0] + b[0]) / 2e5))
    return 1.11195 * math.hypot(a[0] - b[0], (a[1] - b[1]) * kx)


def caler(trace, arrets, reperes):
    """Position (m) de chaque arrêt le long du tracé, en imposant l'ordre de passage.

    Les distances du GTFS (`reperes`) sont décalées sur certaines lignes : elles ne servent
    qu'à départager deux passages au même endroit."""
    pts, pos, cumul = [trace[0]], [0.0], 0.0
    for a, b in zip(trace, trace[1:]):
        d = metres(a, b)
        n = max(1, math.ceil(d / PAS))
        for i in range(1, n + 1):
            pts.append((a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n))
            pos.append(cumul + d * i / n)
        cumul += d
    cout, retours = [0.0] * len(pts), []
    for arret, rep in zip(arrets, reperes):
        meilleur, imin, nouveau, retour = math.inf, 0, [], []
        for i, p in enumerate(pts):
            if cout[i] < meilleur:
                meilleur, imin = cout[i], i
            nouveau.append(meilleur + metres(p, arret) ** 2 + (0.003 * (pos[i] - rep)) ** 2)
            retour.append(imin)
        cout = nouveau
        retours.append(retour)
    i = min(range(len(cout)), key=cout.__getitem__)
    choix = []
    for retour in reversed(retours):
        choix.append(i)
        i = retour[i]
    choix.reverse()
    ecart = max(metres(pts[i], a) for i, a in zip(choix, arrets))
    return [round(pos[i]) for i in choix], ecart


def communes(arrets):
    """Nom de commune de chaque arrêt (API officielle geo.api.gouv.fr), avec cache local."""
    cache_f = ICI / "communes.json"
    cache = json.loads(cache_f.read_text("utf-8")) if cache_f.exists() else {}

    def chercher(a):
        try:
            r = json.loads(telecharger(URL_COMMUNE.format(a["stop_lat"], a["stop_lon"]), 15))
            return a["stop_id"], r[0]["nom"] if r else ""
        except Exception as e:  # la page reste utilisable sans le nom de commune
            print("  commune introuvable pour", a["stop_name"], "-", e)
            return a["stop_id"], None

    manquants = [a for a in arrets if a["stop_id"] not in cache]
    with ThreadPoolExecutor(6) as ex:
        cache.update({k: v for k, v in ex.map(chercher, manquants) if v is not None})
    cache_f.write_text(json.dumps(cache, ensure_ascii=False, indent=0, sort_keys=True), "utf-8")
    return cache


def minutes(h):
    hh, mm, _ = h.split(":")
    return int(hh) * 60 + int(mm)


def lire_autre_reseau(octets, dates, arrets, rayon, est_sncf):
    """Départs d'un autre réseau près des arrêts Dinamo, aux dates retenues pour chaque jour.

    Renvoie les jours et la date de fin couverts par le fichier, puis la liste des départs."""
    z = zipfile.ZipFile(io.BytesIO(octets))

    def table(nom):
        if nom + ".txt" in z.namelist():
            with z.open(nom + ".txt") as f:
                yield from csv.DictReader(io.TextIOWrapper(f, "utf-8-sig"))

    # Quels services circulent aux dates voulues ?
    jours_service, bornes = defaultdict(set), []
    cles = {d.strftime("%Y%m%d"): j for j, d in enumerate(dates) if d}
    for c in table("calendar"):
        bornes += [c["start_date"], c["end_date"]]
        for k, j in cles.items():
            if c["start_date"] <= k <= c["end_date"] and c[JOURS[j]] == "1":
                jours_service[c["service_id"]].add(j)
    for c in table("calendar_dates"):
        if c["exception_type"] == "1":
            bornes.append(c["date"])
        if c["date"] in cles:
            js = jours_service[c["service_id"]]
            (js.add if c["exception_type"] == "1" else js.discard)(cles[c["date"]])
    couverts = sorted(j for k, j in cles.items() if min(bornes) <= k <= max(bornes))

    # Quels arrêts sont assez proches d'un arrêt Dinamo ?
    stops, proches = {s["stop_id"]: s for s in table("stops")}, {}
    coords = [(float(a["stop_lat"]) * 1e5, float(a["stop_lon"]) * 1e5) for a in arrets]
    for i, s in stops.items():
        p = (float(s["stop_lat"] or 0) * 1e5, float(s["stop_lon"] or 0) * 1e5)
        v = [(n, metres(p, c)) for n, c in enumerate(coords)
             if abs(p[0] - c[0]) < 500 and abs(p[1] - c[1]) < 500]
        # Jusqu'à 60 m, même lieu ; au-delà, temps de marche à 4 km/h avec 30 % de détour
        v = [[n, 0 if m <= 60 else math.ceil(m * 1.3 / 67)] for n, m in v if m <= rayon]
        if v:
            proches[i] = v

    lignes = {r["route_id"]: r["route_short_name"] for r in table("routes")}
    trajets = {t["trip_id"]: t for t in table("trips") if jours_service.get(t["service_id"])}
    fins, passages = {}, []
    for s in table("stop_times"):
        t = s["trip_id"]
        if t not in trajets:
            continue
        rang = int(s["stop_sequence"])
        if t not in fins or rang > fins[t][0]:
            fins[t] = (rang, s["stop_id"])
        if s["stop_id"] in proches and s.get("pickup_type") != "1":
            passages.append((t, rang, s))
    departs = []
    for t, rang, s in passages:
        if rang == fins[t][0]:
            continue  # terminus : on n'y monte pas
        if est_sncf:
            nom = "TER" if "Train TER" in s["stop_id"] else "Car TER" if "Car" in s["stop_id"] else "Train"
        else:
            nom = "Car " + lignes[trajets[t]["route_id"]]
        departs.append({"nom": nom, "de": proches[s["stop_id"]], "h": minutes(s["departure_time"]),
                        "j": sorted(jours_service[trajets[t]["service_id"]]),
                        "vers": stops[fins[t][1]], "resa": s.get("pickup_type") in ("2", "3")})
    fin = max(bornes)
    return couverts, f"{fin[:4]}-{fin[4:6]}-{fin[6:]}", departs


def autres_reseaux(dates, arrets):
    """Correspondances avec les TER et les cars. Une source en panne n'empêche pas le reste."""
    def charger(source):
        nom, url, rayon = source
        erreur = None
        for _ in range(2):
            try:
                return lire_autre_reseau(telecharger(url), dates, arrets, rayon, nom == "TER")
            except Exception as e:
                erreur = e
        print(f"  {nom} : source indisponible ({erreur})")
        return None

    with ThreadPoolExecutor(3) as ex:
        lus = list(ex.map(charger, AUTRES_RESEAUX))
    # Commune de destination des cars : « Médiathèque » seul ne dirait rien
    a_situer = {}
    for (nom, _, _), lu in zip(AUTRES_RESEAUX, lus):
        if lu and nom != "TER":
            for d in lu[2]:
                v = d["vers"]
                a_situer[f"{nom}:{v['stop_id']}"] = {**v, "stop_id": f"{nom}:{v['stop_id']}"}
    noms = communes(list(a_situer.values()))

    sources, lieux, num_lieu, departs = [], [], {}, {}
    for s, ((nom, _, _), lu) in enumerate(zip(AUTRES_RESEAUX, lus)):
        if not lu:
            sources.append({"nom": nom, "j": [], "fin": ""})
            continue
        couverts, fin, liste = lu
        sources.append({"nom": nom, "j": couverts, "fin": fin})
        print(f"  {nom} : {sum(len(d['j']) for d in liste)} départs, horaires connus jusqu'au {fin}")
        for d in liste:
            cle = json.dumps(d["de"])
            if cle not in num_lieu:
                num_lieu[cle] = len(lieux)
                lieux.append(d["de"])
            arret = d["vers"]["stop_name"]
            commune = arret if nom == "TER" else noms.get(f"{nom}:{d['vers']['stop_id']}") or arret
            detail = "" if commune == arret else arret.replace(" /", " ")
            k = (s, d["nom"], commune, detail, num_lieu[cle], d["h"], int(d["resa"]))
            departs.setdefault(k, set()).update(d["j"])
    return {"sources": sources, "lieux": lieux,
            "departs": [[*k, sorted(j)] for k, j in sorted(departs.items())]}


def main():
    args = sys.argv[1:]
    forcer = "--forcer" in args
    fichiers = [a for a in args if a != "--forcer"]
    if fichiers:
        octets = Path(fichiers[0]).read_bytes()
    else:
        print("Téléchargement du GTFS Dinamo…")
        octets = telecharger(URL_GTFS)
    g = lire_gtfs(octets)
    services, dates, dernier = services_par_jour(g, date.today())

    passages = defaultdict(list)
    for s in g["stop_times"]:
        passages[s["trip_id"]].append(s)
    formes = defaultdict(list)
    for p in g["shapes"]:
        formes[p["shape_id"]].append((int(p["shape_pt_sequence"]),
                                      round(float(p["shape_pt_lat"]) * 1e5),
                                      round(float(p["shape_pt_lon"]) * 1e5)))
    stops = {s["stop_id"]: s for s in g["stops"]}
    routes = sorted(g["routes"], key=lambda r: int(r["route_short_name"]))
    num_ligne = {r["route_id"]: i for i, r in enumerate(routes)}

    arrets, num_arret, traces, num_trace = [], {}, [], {}
    motifs, num_motif, courses = [], {}, []
    ecart_max = 0
    for t in g["trips"]:
        jours = [j for j in range(7) if t["service_id"] in services[j]]
        if not jours:
            continue
        ps = sorted(passages[t["trip_id"]], key=lambda s: int(s["stop_sequence"]))
        ids = tuple(p["stop_id"] for p in ps)
        # Arrêts (hors terminus) où l'on ne peut pas monter / descendre
        sans_montee = [i for i, p in enumerate(ps[:-1]) if p.get("pickup_type") == "1"]
        sans_descente = [i for i, p in enumerate(ps) if i and p.get("drop_off_type") == "1"]
        cle = (t["route_id"], t["shape_id"], ids, tuple(sans_montee), tuple(sans_descente))
        if cle not in num_motif:
            if t["shape_id"] not in num_trace:
                pts = []
                for _, la, lo in sorted(formes[t["shape_id"]]):
                    if not pts or pts[-1] != (la, lo):
                        pts.append((la, lo))
                num_trace[t["shape_id"]] = len(traces)
                traces.append(pts)
            for i in ids:
                if i not in num_arret:
                    num_arret[i] = len(arrets)
                    arrets.append(stops[i])
            n = num_trace[t["shape_id"]]
            coords = [(float(stops[i]["stop_lat"]) * 1e5, float(stops[i]["stop_lon"]) * 1e5)
                      for i in ids]
            pos, ecart = caler(traces[n], coords, [float(p["shape_dist_traveled"] or 0) for p in ps])
            ecart_max = max(ecart_max, ecart)
            num_motif[cle] = len(motifs)
            motifs.append({"l": num_ligne[t["route_id"]], "f": n,
                           "a": [num_arret[i] for i in ids], "d": pos,
                           **({"sm": sans_montee} if sans_montee else {}),
                           **({"sd": sans_descente} if sans_descente else {})})
        courses.append({"m": num_motif[cle], "j": jours, "v": t["block_id"],
                        "h": [minutes(p["departure_time"]) for p in ps]})

    print("Recherche des communes…")
    noms = communes(arrets)
    print("Correspondances avec les TER et les cars…")
    autres = autres_reseaux(dates, arrets)
    info = g["feed_info"][0]
    donnees = {
        "version": info["feed_version"],
        "empreinte": hashlib.sha1(octets).hexdigest(),
        "fin": dernier.isoformat() if dernier else "",
        "lignes": [{"n": r["route_short_name"], "nom": r["route_long_name"].strip(),
                    "c": "#" + r["route_color"]} for r in routes],
        "arrets": [[a["stop_name"], noms.get(a["stop_id"], ""), round(float(a["stop_lat"]), 6),
                    round(float(a["stop_lon"]), 6)] for a in arrets],
        "traces": [[c for p in t for c in p] for t in traces],
        "motifs": motifs,
        "courses": courses,
        "autres": autres,
    }
    sortie = ICI / "navettes-dinamo.html"
    ancien = page_actuelle(sortie)
    pb = anomalies(donnees, ancien, ecart_max)
    if pb and not forcer:
        sys.exit("Page NON modifiée, données douteuses : " + " ; ".join(pb)
                 + ".\nPour passer outre : py construire.py --forcer")

    js = json.dumps(donnees, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    page = (ICI / "modele.html").read_text("utf-8").replace("/*DONNEES*/null", js)
    if ancien and sortie.read_text("utf-8") == page:
        print("Aucun changement : la page est déjà à jour.")
        return
    provisoire = sortie.with_suffix(".tmp")
    provisoire.write_text(page, "utf-8")
    provisoire.replace(sortie)  # remplacement d'un bloc : jamais de page à moitié écrite

    for j, nom in enumerate(NOMS_JOURS):
        print(f"  {nom:9} {sum(j in c['j'] for c in courses)} courses")
    if ancien:
        avant, apres = horaires(ancien), horaires(donnees)
        modif = sorted(n for n in set(avant) | set(apres) if avant.get(n) != apres.get(n))
        print("Horaires modifiés : ligne(s) " + ", ".join(modif) if modif else "Horaires inchangés.")
    print(f"Page créée : {sortie}")


if __name__ == "__main__":
    main()
