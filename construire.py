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
    les trous du calendrier. Renvoie aussi le dernier jour couvert par les données."""
    exceptions = defaultdict(dict)
    for c in g["calendar_dates"]:
        exceptions[c["date"]][c["service_id"]] = c["exception_type"]
    utiles = {t["service_id"] for t in g["trips"]}
    dates = [c[k] for c in g["calendar"] for k in ("start_date", "end_date")] + list(exceptions)
    jour, fin = date.fromisoformat(min(dates)), date.fromisoformat(max(dates))
    choix, dernier = [frozenset()] * 7, None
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
                choix[js] = frozenset(actifs)
        jour += timedelta(days=1)
    return choix, dernier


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
    services, dernier = services_par_jour(g, date.today())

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
