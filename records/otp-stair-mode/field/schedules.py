"""Service calendars, accessibility fields and boarding direction checks."""

from collections import Counter, defaultdict
from zipfile import ZipFile
import csv
import io

from project import (
    DAY, DEST, GATE, PARENT, PLATFORM, RAMP, TPBI_SHA, check, file_hash, rows, seconds, services,
)


def s5(source):
    with ZipFile(source) as z:
        lines = {r["route_id"]: r for r in rows(z, "routes")}
        active = services(z, DAY, "monday")
        trips = {r["trip_id"]: r for r in rows(z, "trips")}
        points = {r["stop_id"]: r for r in rows(z, "stops")}
        sequence = defaultdict(list)
        for n, call in enumerate(rows(z, "stop_times"), 2):
            sequence[call["trip_id"]].append(dict(call, row=n))
        pathways = list(rows(z, "pathways"))
    check(len(trips) == 266 and sequence.keys() == trips.keys(), "unexpected trip coverage")
    check(all(t["service_id"] in active and t["wheelchair_accessible"] == "1" for t in trips.values()), "trip service")
    check(all(r["route_short_name"] == "S5" and r["route_type"] == "109" for r in lines.values()), "rail mode")
    check({r["route_id"] for r in trips.values()} == lines.keys(), "line references")
    check(all(points[k]["wheelchair_boarding"] == "1" for k in (
        GATE, RAMP, PLATFORM, PARENT, DEST, DEST[:-1] + "1", points[DEST]["parent_station"],
    )), "expected affirmative access")
    check(points[GATE]["parent_station"] == points[PLATFORM]["parent_station"] == PARENT, "station references")
    check(len(pathways) == 64 and all(
        r["traversal_time"] and int(r["traversal_time"]) > 0 and r["stair_count"] == ""
        and r["is_bidirectional"] == "0" for r in pathways
    ), "station rows")
    stairs = [p for p in pathways if p["pathway_mode"] == "2"]
    check(len(stairs) == 6, "stair count coverage")
    rides = {}
    calls = 0
    for trip, stop_times in sequence.items():
        stop_times.sort(key=lambda r: int(r["stop_sequence"]))
        check(len(stop_times) == len({r["stop_sequence"] for r in stop_times}), "duplicate trip position")
        check(all(r["stop_id"] in points for r in stop_times), "missing platform")
        refs = {r["stop_id"]: r for r in stop_times if r["stop_id"] in (PLATFORM, DEST, DEST[:-1] + "1")}
        if PLATFORM in refs:
            calls += 1
        for u, v in ((PLATFORM, DEST), (DEST[:-1] + "1", PLATFORM)):
            if u not in refs or v not in refs:
                continue
            a, b = refs[u], refs[v]
            if int(a["stop_sequence"]) >= int(b["stop_sequence"]):
                continue
            if a["pickup_type"] != "0" or b["drop_off_type"] != "0":
                continue
            depart, arrive = seconds(a["departure_time"]), seconds(b["arrival_time"])
            check(depart <= arrive, "negative ride")
            check(trip not in rides, "repeated matched trip")
            rides[trip] = dict(origin=u, destination=v, departure=depart, arrival=arrive,
                               from_record=a["row"], to_record=b["row"])
    check(calls == 126, "Neuenhagen calls")
    report = {
        "trips": len(trips), "stop_time_rows": sum(map(len, sequence.values())),
        "Neuenhagen_calls": calls, "trips_with_wheelchair_accessible_1": len(trips),
        "usable_to_Fredersdorf": sum(x["origin"] == PLATFORM for x in rides.values()),
        "usable_from_Fredersdorf": sum(x["destination"] == PLATFORM for x in rides.values()),
        "stops_and_station_elements": len(points), "Neuenhagen_pathways": len(pathways),
        "stair_links_missing_count": len(stairs),
        "service_day": DAY,
    }
    return report, rides


def tpbi(source, affected):
    """Aggregate only. No unlicensed input records are emitted."""
    check(file_hash(source) == TPBI_SHA, "unexpected Bucharest source")
    with ZipFile(source) as z:
        check("frequencies.txt" not in z.namelist(), "unhandled scheduled frequencies")
        active = {
            day: services(z, day, weekday) for day, weekday in
            (("20270101", "friday"), ("20270104", "monday"))
        }
        lines = {r["route_id"] for r in rows(z, "routes") if r["route_type"] == "1"}
        check(len(lines) == 5, "metro lines")
        stop_count = 0
        for stop in rows(z, "stops"):
            check("wheelchair_boarding" not in stop, "stop flags present")
            stop_count += 1
        trip_count = 0
        metro = {}
        for trip in rows(z, "trips"):
            check(trip["wheelchair_accessible"] == "", "nonblank trip flag")
            trip_count += 1
            if trip["route_id"] in lines:
                metro[trip["trip_id"]] = trip["service_id"]
        calls = defaultdict(list)
        with z.open("stop_times.txt") as f, io.TextIOWrapper(f, encoding="utf-8-sig", newline="") as text:
            stream = csv.reader(text, strict=True)
            fields = next(stream)
            i = fields.index("trip_id")
            for row in stream:
                if row[i] in metro:
                    calls[row[i]].append(dict(zip(fields, row, strict=True)))
        check(calls.keys() == metro.keys(), "missing metro calls")
        pathways = list(rows(z, "pathways"))
        check(all("stair_count" not in p and "length" not in p and "traversal_time" not in p for p in pathways),
              "unexpected optional columns")
        report = {
            "stop_rows_without_wheelchair_column": stop_count,
            "trips_with_blank_wheelchair_flag": trip_count, "day": {},
            "pathways_by_mode": dict(Counter(p["pathway_mode"] for p in pathways)),
        }
        for day, running in active.items():
            usable = set()
            explicitly_timed = set()
            count = 0
            for trip, events in calls.items():
                if metro[trip] not in running:
                    continue
                count += 1
                events.sort(key=lambda x: int(x["stop_sequence"]))
                for i, event in enumerate(events):
                    if i < len(events) - 1 and event["pickup_type"] in ("", "0"):
                        usable.add((event["stop_id"], True))
                        if event["departure_time"]:
                            explicitly_timed.add((event["stop_id"], True))
                    if i > 0 and event["drop_off_type"] in ("", "0"):
                        usable.add((event["stop_id"], False))
                        if event["arrival_time"]:
                            explicitly_timed.add((event["stop_id"], False))
            report["day"][day] = {
                "active_metro_trips": count,
                "affected_directions_with_ordinary_call": sum(
                    (r["platform"], r["origin"] == r["gate"]) in usable for r in affected
                ),
                "affected_directions_with_explicit_time": sum(
                    (r["platform"], r["origin"] == r["gate"]) in explicitly_timed for r in affected
                ),
                "affirmative_accessible_trips": 0,
            }
    return report
