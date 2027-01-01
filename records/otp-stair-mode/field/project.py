"""Derive the December 28 S5 test using a user-supplied copy of VBB's GTFS schedule."""

from collections import defaultdict
import csv
from hashlib import sha256
import io
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

VBB_SHA = "5bf0855623e20722ce5a87fa1c152a92591dff4c3488c8afcb6fb31d55a789cd"
TPBI_SHA = "e4eb597d73605af4ad78ea7dec6e52d156de4250c23f01171f252118d7b40b01"
PARENT = "de:12064:900320007"
PLATFORM = PARENT + ":1:50"
GATE = "000300817002"
RAMP = "000300817003"
DEST = "de:12064:900320006:1:50"
DAY = "20261228"


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def file_hash(file):
    h = sha256()
    with Path(file).open("rb") as stream:
        while chunk := stream.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def rows(archive, table):
    with archive.open(table + ".txt") as raw, io.TextIOWrapper(raw, encoding="utf-8-sig", newline="") as stream:
        yield from csv.DictReader(stream, strict=True)


def encode(data):
    buf = io.StringIO(newline="")
    writer = csv.DictWriter(buf, tuple(data[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(data)
    return buf.getvalue().encode("utf-8")


def pack(tables):
    out = io.BytesIO()
    with ZipFile(out, "w") as archive:
        for table, data in sorted(tables.items()):
            if data:
                info = ZipInfo(table + ".txt", date_time=(2026, 12, 28, 0, 0, 0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                archive.writestr(info, encode(data), compress_type=ZIP_DEFLATED, compresslevel=9)
    return out.getvalue()


def services(z, date, weekday):
    active = {
        r["service_id"] for r in rows(z, "calendar")
        if r[weekday] == "1" and r["start_date"] <= date <= r["end_date"]
    }
    for r in rows(z, "calendar_dates"):
        if r["date"] == date:
            check(r["exception_type"] in ("1", "2"), "unexpected service change")
            (active.add if r["exception_type"] == "1" else active.discard)(r["service_id"])
    return active


def seconds(time):
    h, m, s = map(int, time.split(":"))
    return 3600 * h + 60 * m + s


def projected_calls(z, chosen, previous):
    """One streaming read. Preserve the order of entire selected trip records."""
    with z.open("stop_times.txt") as raw, io.TextIOWrapper(raw, encoding="utf-8-sig", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        fields = next(reader)
        check(fields[:2] == ["trip_id", "stop_id"] and fields[-1] == "departure_time", "VBB columns")
        for record in reader:
            if record[0] in chosen:
                yield dict(zip(fields, record, strict=True))
            elif record[0] in previous and record[1] in (PLATFORM, DEST):
                check(not 32 * 3600 <= seconds(record[-1]) < 36 * 3600, "previous-day overlap")


def vbb(source):
    check(file_hash(source) == VBB_SHA, "VBB hash mismatch")
    with ZipFile(source) as z:
        check(not list(rows(z, "frequencies")), "unexpected frequencies")
        active = services(z, DAY, "monday")
        previous = services(z, "20261227", "sunday")
        lines = {r["route_id"]: r for r in rows(z, "routes") if r["route_short_name"] == "S5"}
        trips = {}
        earlier = set()
        for t in rows(z, "trips"):
            if t["route_id"] not in lines:
                continue
            if t["service_id"] in previous:
                earlier.add(t["trip_id"])
            if t["service_id"] in active:
                check(t["trip_id"] not in trips, "duplicate trip")
                trips[t["trip_id"]] = t
        check(len(trips) == 266, "S5 trip count")
        events = list(projected_calls(z, trips, earlier - trips.keys()))
        check({r["trip_id"] for r in events} == trips.keys(), "missing calls")
        stops = {r["stop_id"]: r for r in rows(z, "stops")}
        ids = {r["stop_id"] for r in events}
        ids.update({stops[k]["parent_station"] for k in ids} - {""})
        ids.update(k for k, v in stops.items() if v["parent_station"] == PARENT)
        levels = {stops[k]["level_id"] for k in ids} - {""}
        paths = []
        for r in rows(z, "pathways"):
            u, v = r["from_stop_id"], r["to_stop_id"]
            if PARENT in (stops[u]["parent_station"], stops[v]["parent_station"]):
                check({u, v} <= ids, "external pathway")
                paths.append(r)
        routes = {r["route_id"] for r in trips.values()}
        agencies = {lines[k]["agency_id"] for k in routes}
        head = {r["service_id"] for r in trips.values()}
        shapes = {r["shape_id"] for r in trips.values()} - {""}

        def matches(r):
            for end in ("from_", "to_"):
                for kind, allowed in (("stop_id", ids), ("route_id", routes), ("trip_id", trips)):
                    if r[end + kind] and r[end + kind] not in allowed:
                        return False
            return True

        targets = {
            "agency": [r for r in rows(z, "agency") if r["agency_id"] in agencies],
            "calendar": [r for r in rows(z, "calendar") if r["service_id"] in head],
            "calendar_dates": [r for r in rows(z, "calendar_dates") if r["service_id"] in head],
            "routes": [r for k, r in lines.items() if k in routes],
            "trips": list(trips.values()),
            "stop_times": events,
            "stops": [r for k, r in stops.items() if k in ids],
            "levels": [r for r in rows(z, "levels") if r["level_id"] in levels],
            "pathways": paths,
            "shapes": [r for r in rows(z, "shapes") if r["shape_id"] in shapes],
            "transfers": [r for r in rows(z, "transfers") if matches(r)],
        }
        check({r["shape_id"] for r in targets["shapes"]} == shapes, "shape references")
    return targets
