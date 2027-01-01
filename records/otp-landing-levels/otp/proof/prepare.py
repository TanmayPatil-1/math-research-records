"""Recreate the small station experiments without visiting external services."""

import csv
import hashlib
import json
from io import BytesIO, StringIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
DATA = PACKET / "data"
BASE_PAIRS = [
    ("EN", "P"),
    ("P", "EX"),
    ("EX", "P"),
    ("P", "EN"),
    ("G0", "G4"),
    ("G4", "G0"),
    ("EN", "G0"),
    ("G0", "EX"),
    ("G4", "P"),
    ("P", "G4"),
    ("G0", "EN"),
    ("EX", "G0"),
]
VARIANTS = (
    "base",
    "oneWay",
    "explicit",
    "equal",
    "missing",
    "fraction",
    "bothRegular",
    "mixed",
    "unnamed",
)
VBB_PAIRS = [
    ("000300258020", "000300258076"),
    ("000300258076", "000300258020"),
    ("000300003032", "000300003151"),
    ("000300003151", "000300003032"),
]


def check(b, msg):
    if not b:
        raise ValueError(msg)


def digest(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def read(data):
    table = csv.DictReader(StringIO(data.decode("utf-8-sig"), newline=""), strict=True)
    check(
        table.fieldnames and len(table.fieldnames) == len(set(table.fieldnames)),
        "CSV header",
    )
    for r in table:
        check(None not in r and None not in r.values(), "CSV shape")
        yield r


def dump(rows):
    buf = StringIO(newline="")
    w = csv.DictWriter(buf, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    return buf.getvalue().encode()


def archive(tables, compressed=False):
    out = BytesIO()
    with ZipFile(out, "w") as z:
        for k, b in sorted(tables.items()):
            z.writestr(
                ZipInfo(k, (2026, 12, 31, 0, 0, 0)),
                b,
                compress_type=ZIP_DEFLATED if compressed else 0,
            )
    return out.getvalue()


def source_tables(path, expected):
    with ZipFile(path) as z:
        check(sorted(z.namelist()) == sorted(expected), "source inventory")
        files = {n: z.read(n) for n in expected}
    check({k: digest(v) for k, v in files.items()} == expected, "raw table digest")
    return files


def fixture(variant):
    original = {p.name: p.read_bytes() for p in (PACKET / "feed").glob("*.txt")}
    if variant == "base":
        encoded = archive(original)
        check(
            encoded == (PACKET / "elevator-levels.zip").read_bytes(),
            "miniature feed differs",
        )
        return encoded
    tables = {name: list(read(blob)) for name, blob in original.items()}
    links = [r for r in tables["pathways.txt"] if r["pathway_id"] != "express"]
    tables["pathways.txt"] = links
    local = next(r for r in links if r["pathway_id"] == "local")
    points = {r["stop_id"]: r for r in tables["stops.txt"]}
    upper = next(r for r in tables["levels.txt"] if r["level_id"] == "L4")
    if variant == "oneWay":
        local["is_bidirectional"] = "0"
    elif variant == "explicit":
        local["traversal_time"] = "73"
    elif variant == "equal":
        points["G4"]["level_id"] = "L0"
    elif variant == "missing":
        points["G4"]["level_id"] = ""
    elif variant == "fraction":
        upper["level_index"] = "1.5"
    elif variant == "bothRegular":
        points["G0"]["location_type"] = "0"
        points["G4"]["location_type"] = "0"
    elif variant == "mixed":
        points["G0"]["location_type"] = "2"
        points["G4"]["location_type"] = "0"
    elif variant == "unnamed":
        upper["level_name"] = ""
    elif variant == "boardingArea":
        points["G4"].update(location_type="4", parent_station="P")
        # OTP connects a boarding area to its parent platform automatically.
        tables["pathways.txt"] = [r for r in links if r["pathway_id"] != "hall"]
    elif variant in ("sparseLevels", "countedStairs", "shortStairs"):
        upper.update(level_id="L8", level_index="8", level_name="Gallery")
        points["G4"]["stop_id"] = "G8"
        for row in points.values():
            if row["level_id"] == "L4":
                row["level_id"] = "L8"
        for row in links:
            row["stair_count"] = ""
            for field in ("from_stop_id", "to_stop_id"):
                if row[field] == "G4":
                    row[field] = "G8"
        links.append(
            dict(
                local,
                pathway_id="stairs", pathway_mode="2",
                length="5" if variant == "shortStairs" else "12",
                stair_count="24" if variant == "countedStairs" else "",
                signposted_as="Stairs up", reversed_signposted_as="Stairs down",
            )
        )
    else:
        raise ValueError(variant)
    return archive({k: dump(v) for k, v in tables.items()})


def vbb(meta):
    raw = source_tables(DATA / "vbb-tables.zip", meta["vbb"]["members"])
    lifts = []
    points = set()
    records = []
    for n, r in enumerate(read(raw["pathways.txt"]), 2):
        if r["pathway_mode"] != "5":
            continue
        for prefix in ("from", "to"):
            points.add(r[f"{prefix}_stop_id"])
        lifts.append(r)
        records.append(dict(pathway_id=r["pathway_id"], record=n))
    stops = list(read(raw["stops.txt"]))
    parents = {r["parent_station"] for r in stops if r["stop_id"] in points}
    clipped = [r for r in stops if r["stop_id"] in points | parents]
    check(
        len(clipped) == len(points | parents) and len(parents) == 314,
        "VBB station inventory",
    )
    check(
        len(lifts) == 1552 and all(int(r["traversal_time"]) > 0 for r in lifts),
        "VBB duration coverage",
    )
    tables = {
        "pathways.txt": dump(lifts),
        "stops.txt": dump(clipped),
        "levels.txt": raw["levels.txt"],
    }
    actual = archive(tables, True)
    chosen = next(r for r in lifts if r["pathway_id"] == "219490")
    check(chosen["traversal_time"] == "263", "Berlin example")
    chosen["traversal_time"] = ""
    tables["pathways.txt"] = dump(lifts)
    return actual, archive(tables, True), dump(records)


def edmonton(meta):
    file = DATA / "edmonton.zip"
    raw = source_tables(file, meta["edmonton"]["members"])
    stops = {s["stop_id"]: s for s in read(raw["stops.txt"])}
    links = list(read(raw["pathways.txt"]))
    endpoints = {p[k + "_stop_id"] for k in ("from", "to") for p in links}
    parents = {stops[x]["parent_station"] for x in endpoints}
    check(len(stops) == 6848 and len(links) == 295 and len(parents) == 30, "Edmonton scope")
    check(all(stops[s]["location_type"] == "1" for s in parents), "Edmonton parents")

    def at_station(station, kind):
        return sorted(
            x for x in endpoints if stops[x]["parent_station"] == station
            and stops[x]["location_type"] == kind
        )

    pairs = []
    for station in sorted(parents):
        for entrance in at_station(station, "2"):
            for platform in at_station(station, "0"):
                pairs.extend([(entrance, platform), (platform, entrance)])
    check(len(set(pairs)) == len(pairs) == 432, "Edmonton query coverage")
    return file.read_bytes(), [(a, b, f) for f in ("stepFree", "none") for a, b in pairs]


def inputs(folder):
    folder.mkdir(parents=True, exist_ok=False)
    meta = json.loads((DATA / "sources.json").read_bytes())
    records = {}
    cases = []

    def register(name, blob, pairs):
        cases.append(name)
        (folder / (name + ".zip")).write_bytes(blob)
        text = "".join(",".join(p) + "\n" for p in pairs)
        (folder / (name + ".txt")).write_text(text, encoding="utf-8")

    for key in VARIANTS:
        register(key, fixture(key), [(a, b, "none") for a, b in BASE_PAIRS])
    check(
        (folder / "explicit.zip").read_bytes()
        == (PACKET / "elevator-explicit.zip").read_bytes(),
        "explicit-time control differs",
    )
    file = DATA / "mbta-stations.zip"
    tables = source_tables(file, meta["mbta"]["members"])
    mbta = [(i, r) for i, r in enumerate(read(tables["pathways.txt"]), 2)]
    elevators = [r for n, r in mbta if r["pathway_mode"] == "5"]
    check(
        len(mbta) == 9535
        and len(elevators) == 498
        and all(int(r["traversal_time"]) > 0 for r in elevators),
        "MBTA pathways",
    )
    check(
        {r["pathway_id"] for _, r in mbta if r["facility_id"] == "905"}
        == {"haecl-100", "haecl-101"},
        "outage coverage",
    )
    check(
        {r["pathway_id"] for _, r in mbta if r["facility_id"] == "972"}
        == {"kencl-032", "kencl-033", "kencl-099", "kencl-100"},
        "same device example",
    )
    pairs = [
        ("door-kencl-elevator972", "70150", "stepFree"),
        ("70150", "door-kencl-elevator972", "stepFree"),
    ]
    pairs += [
        ("70024", t, policy)
        for t in ("70203", "70204")
        for policy in ("stepFree", "outage905")
    ]
    register("stationMBTA", file.read_bytes(), pairs)
    records["mbta_index.csv"] = dump(
        [
            dict(pathway_id=r["pathway_id"], record=n, facility_id=r["facility_id"])
            for n, r in mbta
            if r["pathway_mode"] == "5"
            or r["pathway_id"].startswith(("haecl-", "kencl-"))
        ]
    )
    actual, test, records["vbb_index.csv"] = vbb(meta)
    for name, b in (("stationVBB", actual), ("stationVBBTest", test)):
        register(name, b, [(a, z, "none") for a, z in VBB_PAIRS])
    register("stationEdmonton", *edmonton(meta))
    register(
        "boardingArea",
        fixture("boardingArea"),
        [("G0", "G4", "none"), ("G4", "G0", "none")],
    )
    for case in ("sparseLevels", "countedStairs", "shortStairs"):
        pairs = [("G0", "G8"), ("G8", "G0"), ("EN", "P"), ("P", "EX")]
        data = fixture(case)
        check((PACKET / (case + ".zip")).read_bytes() == data, "stair control differs")
        register(case, data, [(a, b, f) for f in ("none", "stepFree") for a, b in pairs])
    (folder / "cases.txt").write_text(
        "".join(k + "\n" for k in cases), encoding="ascii"
    )
    return records
