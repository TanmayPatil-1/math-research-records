"""Regenerate the small OSM PBF and, optionally, both scheduled samples.

Use --vbb with a local copy of the pinned archive. No downloads. The OSM
input here is our filtered ODbL derivative. Pass --osm-dir to start instead
with the two exact, separately retained original OSM responses.
"""

import argparse
import csv
import collections
import io
import zipfile
from pathlib import Path
from xml.etree import ElementTree as ET
from decimal import Decimal
from hashlib import sha256
import struct
import json

FIX = Path(__file__).resolve().parent.parent / "fixture"
VBB = "5bf0855623e20722ce5a87fa1c152a92591dff4c3488c8afcb6fb31d55a789cd"
OSM = {
    "berlin.osm": "1a64e175bb90b6898ef4263b0ecc7b3888ae7f03f6aafa9584dd745626346e6b",
    "berlin-ends.osm": "aaea3f20c9eec77171960056a70bb4f99828d23200c39ad066d8bee6706db754",
}


def check(flag, message):
    if not flag:
        raise ValueError(message)


def pinned(path, digest):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1048576), b""):
            h.update(chunk)
    check(h.hexdigest() == digest, f"wrong release of {path.name}")


def feed(z, n):
    f = io.TextIOWrapper(z.open(n + ".txt"), encoding="utf-8-sig", newline="")
    for i, row in enumerate(csv.DictReader(f, strict=True), 2):
        yield {**row, "record": i}


def get_stops(z):
    return {
        r["stop_id"]: r
        for r in feed(z, "stops")
        if r["stop_id"].startswith(("de:11000:900003201:", "de:11000:900003200:"))
        and r["platform_code"] in {str(i) for i in (*range(1, 9), *range(11, 17))}
    }


def select(archive, day="20261228", weekday="monday"):
    with zipfile.ZipFile(archive) as z:
        services = {
            r["service_id"]
            for r in feed(z, "calendar")
            if r[weekday] == "1" and r["start_date"] <= day <= r["end_date"]
        }
        for r in feed(z, "calendar_dates"):
            if r["date"] == day:
                (services.add if r["exception_type"] == "1" else services.discard)(
                    r["service_id"]
                )
        routes = {r["route_id"]: r for r in feed(z, "routes")}
        stops = get_stops(z)

        trips = {
            r["trip_id"]: r
            for r in feed(z, "trips")
            if r["service_id"] in services
            and routes[r["route_id"]]["route_type"].startswith("10")
        }

        times = collections.defaultdict(list)
        with io.TextIOWrapper(
            z.open("stop_times.txt"), encoding="utf-8-sig", newline=""
        ) as f:
            rows = csv.reader(f, strict=True)
            header = next(rows)
            check(header[0] == "trip_id", header)
            for i, line in enumerate(rows, 2):
                if line[0] in trips:
                    times[line[0]].append(dict(zip(header, line)) | {"record": i})
        selection = {}
        for trip, calls in times.items():
            if any(row["stop_id"] in stops for row in calls):
                selection[trip] = dict(
                    trip=trips[trip], route=routes[trips[trip]["route_id"]], calls=calls
                )

        return dict(day=day, stops=stops, selected=selection)


sel = ["315044776", "314923237"]


def table(rows):
    out = io.StringIO(newline="")
    cols = [x for x in rows[0] if x != "record"]
    w = csv.DictWriter(out, cols, lineterminator="\n", extrasaction="ignore")
    w.writeheader()
    w.writerows(rows)
    return out.getvalue().encode()


def schedule(archive, source, tp=sel, short=True):
    trips = source["selected"]
    with zipfile.ZipFile(archive) as z:
        t = [trips[k]["trip"].copy() for k in tp]
        for x in t:
            x["shape_id"] = ""
        routes = {trips[k]["route"]["route_id"]: trips[k]["route"] for k in tp}
        agencies = {r["agency_id"] for r in routes.values()}
        tab = {
            "agency": [r for r in feed(z, "agency") if r["agency_id"] in agencies],
            "routes": list(routes.values()),
            "trips": t,
            "calendar": [
                r
                for r in feed(z, "calendar")
                if r["service_id"] in {y["service_id"] for y in t}
            ],
            "calendar_dates": [
                r
                for r in feed(z, "calendar_dates")
                if r["service_id"] in {y["service_id"] for y in t}
            ],
            "stop_times": [],
        }
        for k in tp:
            calls = trips[k]["calls"]
            j = next(n for n, x in enumerate(calls) if x["stop_id"] in source["stops"])
            if short:
                tab["stop_times"].extend(
                    calls[j - 1 : j + 1] if k == sel[0] else calls[j : j + 2]
                )
            else:
                tab["stop_times"].extend(calls)
        ids = {r["stop_id"] for r in tab["stop_times"]}
        stops = {r["stop_id"]: r for r in feed(z, "stops")}
        parents = {stops[i]["parent_station"] for i in ids} - {""}
        tab["stops"] = [r for i, r in stops.items() if i in ids | parents]
        tab["levels"] = [
            r
            for r in feed(z, "levels")
            if r["level_id"] in {t["level_id"] for t in tab["stops"]}
        ]
        return {k: v for k, v in tab.items() if v}


def seconds(clock):
    h, m, s = map(int, clock.split(":"))
    return 3600 * h + 60 * m + s


def choose(data):
    picks = {}
    for k, t in data["selected"].items():
        for j, c in enumerate(t["calls"]):
            if c["stop_id"] not in data["stops"] or not 0 < j < len(t["calls"]) - 1:
                continue
            if c["pickup_type"] != "0" or c["drop_off_type"] != "0":
                continue
            p = int(data["stops"][c["stop_id"]]["platform_code"])
            order = (
                k not in sel,
                t["trip"]["wheelchair_accessible"] != "1",
                abs(seconds(c["arrival_time"]) - 9 * 3600),
                k,
                j,
            )
            picks[p] = min(order, picks.get(p, order))
    return {n: (k, j) for n, (_, _, _, k, j) in sorted(picks.items())}


def alltable(archive, data):
    picks = choose(data)
    check(len(picks) == len(set(k for k, j in picks.values())) == 14, picks)
    for n, (k, j) in picks.items():
        t = data["selected"][k]
        t["calls"] = t["calls"][j - 1 : j + 2]

    return schedule(archive, data, [k for k, _ in picks.values()], False)


def compare(name, rows):
    with zipfile.ZipFile(FIX / (name + ".gtfs.zip")) as z:
        check([k + ".txt" for k in rows] == z.namelist(), name)
        for k, x in rows.items():
            check(z.read(k + ".txt") == table(x), (name, k))
    print(
        name,
        len(rows["trips"]),
        "trips,",
        len(rows["stop_times"]),
        "calls. All file bytes agree.",
    )


TAGS = set(
    """
access area barrier bicycle bridge bus kerb crossing cutting cycleway cycleway:left cycleway:right
denomination disused door duration elevator entrance foot footway handrail highway incline indoor
junction layer level lighting lit local_ref motor_vehicle motorcycle motorcar name noexit oneway
oneway:bicycle oneway:foot operator parking pedestrian public_transport railway ramp ramp:wheelchair ref
ref:IFOPT shelter sidewalk smoothness step_count surface tactile_paving toll train tunnel type
vehicle wheelchair width route covered conveying node highway:crossing service
""".split()
)
TYPES = {"node": 0, "way": 1, "relation": 2}


def tags(e):
    return {t.get("k"): t.get("v") for t in e.findall("tag") if t.get("k") in TAGS}


def val(x):
    a = Decimal(x) * 10000000
    if int(a) != a:
        raise ValueError(x)
    return int(a)


def project(src):
    xml = ET.parse(src)
    xml.getroot().extend(ET.parse(src.with_name("berlin-ends.osm")).findall("way"))
    relations = []
    needed = set()
    for r in xml.findall("relation"):
        t = tags(r)
        if (
            t.get("type") != "multipolygon"
            or t.get("railway") != "platform"
            or t.get("level") not in ("2", "-2")
        ):
            continue
        mem = [
            (TYPES[e.get("type")], int(e.get("ref")), e.get("role", ""))
            for e in r.findall("member")
        ]
        relations.append((int(r.get("id")), mem, t))
        needed.update(m for k, m, role in mem if k == 1)
    ways = []
    nodes = set()
    for w in xml.findall("way"):
        i = int(w.get("id"))
        t = tags(w)
        if i not in needed:
            if not ("highway" in t or "public_transport" in t or "railway" in t):
                continue
        refs = [int(nd.get("ref")) for nd in w.findall("nd")]
        ways.append((i, refs, t))
        nodes.update(refs)
    ns = [
        (int(n.get("id")), val(n.get("lat")), val(n.get("lon")), tags(n))
        for n in xml.findall("node")
        if int(n.get("id")) in nodes
    ]
    if len(ns) != len(nodes) or not needed <= {i for i, _, _ in ways}:
        raise ValueError("missing members")
    return {
        "credit": "© OpenStreetMap contributors, ODbL 1.0",
        "nodes": ns,
        "ways": ways,
        "relations": relations,
    }


def v(n):
    if n < 0:
        raise ValueError(n)
    out = bytearray()
    while n >= 128:
        out.append(128 + (n & 127))
        n >>= 7
    out.append(n)
    return bytes(out)


def zz(n):
    return v(n * 2 if n >= 0 else -2 * n - 1)


def integer(i, n):
    return v(i * 8) + v(n)


def signed(i, n):
    return v(i * 8) + zz(n)


def blob(i, b):
    return v(i * 8 + 2) + v(len(b)) + b


def frame(name, payload):
    body = blob(1, payload)
    head = blob(1, name) + integer(3, len(body))
    return struct.pack(">I", len(head)) + head + body


def delta(ns):
    return b"".join(zz(b - a) for a, b in zip([0] + ns, ns))


def pbf(data):
    table = {"": 0}

    def sid(value):
        return v(table.setdefault(value, len(table)))

    def names(t):
        if not t:
            return b""
        return blob(2, b"".join(sid(x) for x in t)) + blob(
            3, b"".join(sid(y) for y in t.values())
        )

    nodes, ways, relations = bytearray(), bytearray(), bytearray()
    for i, lat, lon, t in data["nodes"]:
        nodes += blob(1, signed(1, i) + names(t) + signed(8, lat) + signed(9, lon))
    for i, refs, t in data["ways"]:
        ways += blob(3, integer(1, i) + names(t) + blob(8, delta(refs)))
    for i, mem, t in data["relations"]:
        roles = b"".join(sid(m[2]) for m in mem)
        ids = delta([m[1] for m in mem])
        types = b"".join(v(m[0]) for m in mem)
        relations += blob(
            4,
            integer(1, i) + names(t) + blob(8, roles) + blob(9, ids) + blob(10, types),
        )
    strings = b"".join(blob(1, k.encode("utf-8")) for k in table)
    body = (
        blob(1, strings)
        + blob(2, nodes)
        + blob(2, ways)
        + blob(2, relations)
        + integer(17, 100)
    )
    return frame(
        b"OSMHeader", blob(4, b"OsmSchema-V0.6") + blob(16, b"Transit test")
    ) + frame(b"OSMData", body)


def run(osm_dir=None, vbb=None):
    data = json.loads((FIX / "berlin.json").read_bytes())
    check(
        (len(data["nodes"]), len(data["ways"]), len(data["relations"]))
        == (1851, 730, 8),
        "map dimensions",
    )
    if osm_dir is not None:
        for name, digest in OSM.items():
            pinned(osm_dir / name, digest)
        original = project(osm_dir / "berlin.osm")
        check(json.loads(json.dumps(original)) == data, "wrong OSM derivative")
        print("Both original responses reproduce the filtered map.")
    check(pbf(data) == (FIX / "berlin.osm.pbf").read_bytes(), "PBF mismatch")
    print("Map derivative reproduces the PBF byte for byte.")
    if vbb is not None:
        pinned(vbb, VBB)
        source = select(vbb)
        compare("connection", schedule(vbb, source))
        compare("platforms", alltable(vbb, source))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--osm-dir", type=Path)
    parser.add_argument("--vbb", type=Path)
    a = parser.parse_args()
    run(a.osm_dir, a.vbb)
