"""Derive the Massachusetts case from pinned historical inputs, retaining table values."""

import argparse
import csv
import hashlib
import io
import json
import sys
import xml.etree.ElementTree as ET
import zipfile
from decimal import Decimal
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from streets import block, field, frame, signed, streets, varint

HERE = Path(__file__).resolve().parents[1]
FIX = HERE / "fixture"
SERVICE_DAY = "20261231"
MBTA = "a21264e080294e9515cc8ef5a1953a3534eec7c5cae65d8843ea6f27c379efde"
MAPS = {
    "haymarket": {
        "bbox": "-71.0596,42.3612,-71.0569,42.3639",
        "input_sha256": "44f521c6e2961a73c0129f9eeefb8b944f9e71f072e9a1d525127bb890de7856",
    },
    "jackson": {
        "bbox": "-71.1017,42.3215,-71.0979,42.3245",
        "input_sha256": "e461c1c7de62c582241d3fd477f5b9a421cc389f72864105582325350279185c",
    },
}
KEEP = set(
    """
    highway footway sidewalk surface access barrier bicycle bus cycleway
    entrance crossing indoor inclined incline junction lane lanes layer
    level lit motor_vehicle motorcar name oneway railway ramp service steps
    step_count street_lamp tunnel bridge width wheelchair foot tactile_paving
    kerb kerb:height smoothness area covered vehicle passageway
""".split()
)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def transit(path):
    require(sha(path.read_bytes()) == MBTA, "unexpected MBTA archive")
    tables = {}
    with zipfile.ZipFile(path) as src:

        def rows(table):
            with src.open(table + ".txt") as stream:
                text = io.TextIOWrapper(stream, encoding="utf-8-sig", newline="")
                yield from csv.DictReader(text)

        def take(table, key, allowed):
            tables[table] = [r for r in rows(table) if r[key] in allowed]
            return tables[table]

        def refs(table, key):
            return {r[key] for r in tables[table]} - {""}

        active = {
            r["service_id"]
            for r in rows("calendar")
            if r["start_date"] <= SERVICE_DAY <= r["end_date"] and r["thursday"] == "1"
        }
        for row in rows("calendar_dates"):
            if row["date"] == SERVICE_DAY:
                (active.add if row["exception_type"] == "1" else active.discard)(
                    row["service_id"]
                )
        tables["trips"] = [
            r
            for r in rows("trips")
            if r["route_id"] == "Orange" and r["service_id"] in active
        ]
        require(len(tables["trips"]) == 459, "unexpected Orange Line trip count")
        take("routes", "route_id", refs("trips", "route_id"))
        take("agency", "agency_id", refs("routes", "agency_id"))
        take("calendar", "service_id", refs("trips", "service_id"))
        take("calendar_dates", "service_id", refs("trips", "service_id"))
        take("shapes", "shape_id", refs("trips", "shape_id"))
        # Every Orange Line trip active on Thursday, 31 December 2026.
        take("stop_times", "trip_id", refs("trips", "trip_id"))
        require(
            refs("stop_times", "trip_id") == refs("trips", "trip_id"),
            "missing stop times",
        )
        served = refs("stop_times", "stop_id")
        stations = {r["parent_station"] for r in rows("stops") if r["stop_id"] in served} - {
            ""
        }
        tables["stops"] = [
            r
            for r in rows("stops")
            if r["stop_id"] in served | stations or r["parent_station"] in stations
        ]
        locations = refs("stops", "stop_id")
        tables["pathways"] = [
            r
            for r in rows("pathways")
            if r["from_stop_id"] in locations and r["to_stop_id"] in locations
        ]
        take("levels", "level_id", refs("stops", "level_id"))
        tables["feed_info"] = list(rows("feed_info"))
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, mode="w", compression=zipfile.ZIP_DEFLATED) as zip_out:
        for name, records in sorted(tables.items()):
            require(records, name)
            out = io.StringIO(newline="")
            writer = csv.DictWriter(out, fieldnames=list(records[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(records)
            entry = zipfile.ZipInfo(name + ".txt", date_time=(2026, 12, 31, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            zip_out.writestr(
                entry,
                out.getvalue().encode("utf-8"),
                compress_type=zipfile.ZIP_DEFLATED,
                compresslevel=9,
            )
    return buf.getvalue()


def trace_feed(raw):
    """Make generic footpath edges identifiable in step.streetName for a control run."""
    result = io.BytesIO()
    with zipfile.ZipFile(io.BytesIO(raw)) as src, zipfile.ZipFile(result, "w") as dst:
        for member in src.infolist():
            data = src.read(member)
            if member.filename == "pathways.txt":
                table = list(csv.DictReader(io.StringIO(data.decode("utf-8"), newline="")))
                for row in table:
                    if row["pathway_mode"] != "5":
                        row["signposted_as"] = row["pathway_id"]
                stream = io.StringIO(newline="")
                writer = csv.DictWriter(
                    stream, fieldnames=list(table[0]), lineterminator="\n"
                )
                writer.writeheader()
                writer.writerows(table)
                data = stream.getvalue().encode("utf-8")
            dst.writestr(member, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return result.getvalue()


def extract(paths):
    """Keep highway ways and their node coordinates without account metadata."""
    nodes = {}
    ways = {}
    for key, path in zip(MAPS, paths, strict=True):
        raw = path.read_bytes()
        require(sha(raw) == MAPS[key]["input_sha256"], "unexpected " + key + " snapshot")
        source = ET.fromstring(raw)
        keep = set()

        def tags(element):
            return {
                i.attrib["k"]: i.attrib["v"]
                for i in element.findall("tag")
                if i.attrib["k"] in KEEP
            }

        for way in source.findall("way"):
            data = tags(way)
            if "highway" in data:
                refs = [int(n.attrib["ref"]) for n in way.findall("nd")]
                ways[int(way.attrib["id"])] = [refs, data]
                keep.update(refs)
        for node in source.findall("node"):
            index = int(node.attrib["id"])
            if index in keep:
                nodes[index] = [node.attrib["lat"], node.attrib["lon"], tags(node)]
    require({n for ids, _ in ways.values() for n in ids} == set(nodes), "unresolved node")
    return {
        "attribution": "© OpenStreetMap contributors, https://www.openstreetmap.org/copyright",
        "license": "https://opendatacommons.org/licenses/odbl/1-0/",
        "nodes": [[k, *nodes[k]] for k in sorted(nodes)],
        "ways": [[k, *ways[k]] for k in sorted(ways)],
    }


def pbf(data):
    strings = {"": 0}

    def ids(values):
        return b"".join(varint(strings.setdefault(x, len(strings))) for x in values)

    def tags(mapping):
        if not mapping:
            return b""
        keys = sorted(mapping)
        return block(2, ids(keys)) + block(3, ids(mapping[k] for k in keys))

    def coord(s):
        return signed(int(Decimal(s) * 10_000_000))

    nodes = bytearray()
    ways = bytearray()
    for index, lat, lon, values in data["nodes"]:
        payload = field(1, signed(index)) + tags(values)
        payload += field(8, coord(lat)) + field(9, coord(lon))
        nodes.extend(block(1, payload))
    for index, refs, values in data["ways"]:
        deltas = b"".join(signed(n - p) for n, p in zip(refs, [0, *refs[:-1]]))
        payload = field(1, varint(index)) + tags(values) + block(8, deltas)
        ways.extend(block(3, payload))
    table = b"".join(block(1, word.encode("utf-8")) for word in strings)
    header = block(4, b"OsmSchema-V0.6") + block(16, b"Offline test")
    header += block(17, data["attribution"].encode("utf-8"))
    primitive = block(1, table) + block(2, bytes(nodes)) + block(2, bytes(ways))
    return frame(b"OSMHeader", header) + frame(b"OSMData", primitive + field(17, varint(100)))


def identical(left, right):
    with (
        zipfile.ZipFile(io.BytesIO(left)) as a,
        zipfile.ZipFile(io.BytesIO(right)) as b,
    ):
        return sorted(a.namelist()) == sorted(b.namelist()) and all(
            a.read(name) == b.read(name) for name in a.namelist()
        )


def derived():
    """Build both street fixtures and a labelled GTFS control from the bundled inputs."""
    roads = json.loads((FIX / "highways.json").read_bytes())
    require((len(roads["nodes"]), len(roads["ways"])) == (1626, 326), "street coverage")
    require(all(set(r[-1]) <= KEEP for r in roads["nodes"] + roads["ways"]), "map tags")
    ma = pbf(roads)
    demo = streets()
    require(
        sha(ma) == "97eba7fddb90473af18d16af53963b5883dddefb2a19890f9b0687d2c1ffb783",
        "Boston map",
    )
    require(
        sha(demo) == "b1f9250f9dbdd734d9e7bcf2c40440c8eaa36eef7aeda3ddf81a48f033c26ca4",
        "synthetic map",
    )
    raw = (FIX / "orange.zip").read_bytes()
    labelled = trace_feed(raw)
    with (
        zipfile.ZipFile(io.BytesIO(raw)) as src,
        zipfile.ZipFile(io.BytesIO(labelled)) as dst,
    ):
        require(src.namelist() == dst.namelist(), "trace inventory")
        for member in src.namelist():
            if member != "pathways.txt":
                require(src.read(member) == dst.read(member), "trace altered " + member)
                continue
            require(
                sha(dst.read(member))
                == "44ccd4166849bba7ce0a815f7268d71f794be438eaf12778840a51aab7fd9774",
                "trace pathways",
            )

            def rows(z):
                return csv.DictReader(io.StringIO(z.read(member).decode(), newline=""))

            for row, actual in zip(rows(src), rows(dst), strict=True):
                if row["pathway_mode"] != "5":
                    row["signposted_as"] = row["pathway_id"]
                require(row == actual, "trace changed a non-label value")
    return {"streets.osm.pbf": demo, "streets-ma.osm.pbf": ma, "orange-ids.zip": labelled}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mbta", type=Path, help="original 20261221.zip")
    parser.add_argument(
        "--osm", nargs=2, type=Path, help="original XML pair, Haymarket then Jackson"
    )
    args = parser.parse_args()
    derived()
    print("PASS both street encodings and sign-label control")
    if args.osm:
        require(extract(args.osm) == json.loads((FIX / "highways.json").read_bytes()), "XML")
        print("PASS pinned original XML snapshots")
    if args.mbta:
        require(identical(transit(args.mbta), (FIX / "orange.zip").read_bytes()), "GTFS")
        print("PASS pinned original schedule")
