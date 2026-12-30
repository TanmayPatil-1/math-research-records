"""Produce a compact stop-level index from the hash-pinned MassDOT schedule.

The index retains every stop and the evidence needed for the two static tests.
This module does not read validator results or real-time data.
"""
import csv
from collections import defaultdict
import hashlib
import io
import json
import re
from zipfile import ZipFile


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rows(z, name):
    with z.open(name + ".txt") as f, io.TextIOWrapper(f, encoding="utf-8-sig", newline="") as text:
        yield from csv.DictReader(text)


def build(path, sha):
    with path.open("rb") as f:
        require(hashlib.file_digest(f, "sha256").hexdigest() == sha, "Wrong MassDOT schedule")
    with ZipFile(path) as z:
        require(not {"route_networks.txt", "location_group_stops.txt"} & set(z.namelist()),
                "This projection is for the frozen feed only")
        networks = defaultdict(set)
        routes = {}
        for r in rows(z, "routes"):
            mode = r["route_type"]
            net = r["network_id"]
            replacement = mode == "3" and (
                net.lower() == "rail_replacement_bus" or
                bool(re.search(r"\brail replacement bus\b", r["route_desc"], re.I)))
            networks[net].add(mode)
            routes[r["route_id"]] = (mode, int(replacement))
        areas = defaultdict(set)
        for r in rows(z, "fare_leg_rules"):
            for field in ("from_area_id", "to_area_id"):
                if r[field] and r["network_id"]:
                    areas[r[field]].update(networks[r["network_id"]])
        fares = defaultdict(set)
        for r in rows(z, "stop_areas"):
            fares[r["stop_id"]].update(areas[r["area_id"]])

        # The service date for the sensitivity test is Tuesday, 29 December.
        day = "20261229"
        active = {c["service_id"] for c in rows(z, "calendar")
                  if c["start_date"] <= day <= c["end_date"] and c["tuesday"] == "1"}
        for e in rows(z, "calendar_dates"):
            if e["date"] == day:
                (active.add if e["exception_type"] == "1" else active.discard)(e["service_id"])
        trips = {t["trip_id"]: (t["route_id"], t["service_id"] in active) for t in rows(z, "trips")}
        stops = {}
        for n, s in enumerate(rows(z, "stops"), 2):
            i = s["stop_id"]
            require(i and i not in stops, "Duplicate stop")
            stops[i] = [n, s["location_type"] or "0", s["parent_station"], s["platform_code"],
                        s["vehicle_type"], sorted(fares[i]), {}]
        total = 0
        blocked = 0
        with z.open("stop_times.txt") as f, io.TextIOWrapper(f, encoding="utf-8-sig", newline="") as text:
            data = csv.reader(text)
            fields = next(data)
            ti, si, pi, di = map(fields.index, ("trip_id", "stop_id", "pickup_type", "drop_off_type"))
            require("location_group_id" not in fields, "Group service unsupported")
            for row in data:
                if not row:
                    continue
                rid, runs = trips[row[ti]]
                forbidden = row[pi] == row[di] == "1"
                blocked += int(forbidden)
                counts = stops[row[si]][6].setdefault(rid, [0, 0])
                counts[0] += 1
                counts[1] += int(runs and not forbidden)
                total += 1
    return dict(stops=stops, routes=routes, day=day, stop_times=total, both_blocked=blocked)


def encode(index):
    return (json.dumps(index, sort_keys=True, separators=(",", ":")) + "\n").encode()
