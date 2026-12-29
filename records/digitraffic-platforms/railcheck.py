#!/usr/bin/env python3
"""Check static and real-time GTFS stop IDs locally. No uploads, no writes."""
import argparse
import csv
from collections import Counter
from datetime import datetime, timezone
import io
import json
from pathlib import Path
import sys
from zipfile import BadZipFile, ZipFile

from google.protobuf.message import DecodeError
from google.transit import gtfs_realtime_pb2 as gtfs

HERE = Path(__file__).resolve().parent
WEEK = "monday tuesday wednesday thursday friday saturday sunday".split()
LIMIT = 64 * 1024 * 1024


def require(test, why):
    if not test:
        raise ValueError(why)


def table(z, name, keys):
    path = name + ".txt"
    require(z.namelist().count(path) == 1, "Need one " + path + " at the ZIP root")
    with io.TextIOWrapper(z.open(path), encoding="utf-8-sig", newline="") as source:
        reader = csv.DictReader(source, strict=True)
        fields = reader.fieldnames or []
        require(len(fields) == len(set(fields)) and set(keys.split()) <= set(fields),
                "Missing or duplicate header in " + path)
        for row in reader:
            require(None not in row and None not in row.values(),
                    f"Uneven row in {path}, line {reader.line_num}")
            yield row


def insert(store, key, val):
    require(key and key not in store, "Empty or duplicate key " + repr(key))
    store[key] = val


def parse(path):
    with path.open("rb") as f:
        packet = f.read(LIMIT + 1)
    require(len(packet) <= LIMIT, "Bulletin exceeds 64 MiB")
    feed = gtfs.FeedMessage.FromString(packet)
    require(feed.IsInitialized() and feed.header.gtfs_realtime_version,
            "Missing required Protocol Buffer fields")
    require(feed.header.incrementality == gtfs.FeedHeader.FULL_DATASET,
            "Differential updates require state from earlier bulletins")
    ids, records = set(), []
    for entity in feed.entity:
        require(entity.id and entity.id not in ids and not entity.is_deleted,
                "Empty, repeated or deleted entity")
        ids.add(entity.id)
        if not entity.HasField("trip_update"):
            continue
        trip = entity.trip_update.trip
        for s in entity.trip_update.stop_time_update:
            assignment = s.stop_time_properties
            records.append(dict(
                entity=entity.id, trip=trip.trip_id, date=trip.start_date, route=trip.route_id,
                direction=trip.direction_id if trip.HasField("direction_id") else None,
                trip_status=trip.ScheduleRelationship.Name(trip.schedule_relationship),
                sequence=s.stop_sequence if s.HasField("stop_sequence") else None,
                stop_status=s.ScheduleRelationship.Name(s.schedule_relationship),
                direct=s.stop_id if s.HasField("stop_id") else None,
                assigned=assignment.assigned_stop_id if assignment.HasField("assigned_stop_id") else None,
                arrival_delay=s.arrival.delay if s.arrival.HasField("delay") else None,
                departure_delay=s.departure.delay if s.departure.HasField("delay") else None))
    require(records, "No TripUpdate stop rows in this bulletin")
    ts = feed.header.timestamp
    return dict(file=path.name, timestamp=ts if feed.header.HasField("timestamp") else None,
                entities=len(ids), rows=records)


class Schedule:
    """Read all stops but keep times only for requested trips and sequences."""

    def __init__(self, path, packets):
        self.stops, self.trips, self.visits = {}, {}, {}
        self.calendar, self.exceptions = {}, {}
        sought = {(r["trip"], r["sequence"]) for p in packets for r in p["rows"]}
        needed = {t for t, _ in sought if t}
        dates = {r["date"] for p in packets for r in p["rows"]}
        with ZipFile(path) as z:
            names = set(z.namelist())
            require(not names.intersection({"frequencies.txt", "location_group_stops.txt",
                                            "locations.geojson", "location_groups.txt"}),
                    "Frequency, location-group and zone service are outside this check")
            for s in table(z, "stops", "stop_id"):
                insert(self.stops, s["stop_id"],
                       (s.get("parent_station", ""), s.get("location_type") or "0",
                        s.get("stop_name", ""), s.get("platform_code", "")))
            for t in table(z, "trips", "trip_id route_id service_id"):
                if t["trip_id"] in needed:
                    insert(self.trips, t["trip_id"], (t["route_id"], t["service_id"],
                                                      t.get("direction_id", "")))
            services = {v[1] for v in self.trips.values()}
            require("calendar.txt" in names or "calendar_dates.txt" in names,
                    "Schedule lacks a service calendar")
            if "calendar.txt" in names:
                for c in table(z, "calendar", "service_id start_date end_date " + " ".join(WEEK)):
                    if c["service_id"] in services:
                        insert(self.calendar, c["service_id"], c)
            if "calendar_dates.txt" in names:
                for e in table(z, "calendar_dates", "service_id date exception_type"):
                    if e["service_id"] in services and e["date"] in dates:
                        require(e["exception_type"] in ("1", "2"), "Unknown exception type")
                        insert(self.exceptions, (e["service_id"], e["date"]), e["exception_type"])
            self.stop_times = 0
            used = set()
            for v in table(z, "stop_times", "trip_id stop_sequence stop_id"):
                self.stop_times += 1
                sid = v["stop_id"]
                require(sid in self.stops and self.stops[sid][1] == "0",
                        "A timetable entry points to an absent or non-platform stop")
                used.add(sid)
                if v["trip_id"] in needed:
                    key = (v["trip_id"], int(v["stop_sequence"]))
                    if key in sought:
                        insert(self.visits, key, sid)
            self.unused = {k for k, s in self.stops.items() if s[1] == "0"} - used

    def active(self, service, day):
        if not day or len(day) != 8 or not day.isdecimal():
            return False
        idx = datetime.strptime(day, "%Y%m%d").weekday()
        ex = self.exceptions.get((service, day))
        if ex:
            return ex == "1"
        c = self.calendar.get(service)
        return bool(c and c["start_date"] <= day <= c["end_date"] and c[WEEK[idx]] == "1")

    def match(self, r):
        if r["trip_status"] != "SCHEDULED":
            return "other-trip-status"
        if r["stop_status"] != "SCHEDULED" and not (r["assigned"] and r["stop_status"] == "NO_DATA"):
            return "other-stop-status"
        if r["trip"] not in self.trips:
            return "unknown-trip"
        route, service, direction = self.trips[r["trip"]]
        if (r["route"] and r["route"] != route) or (
                r["direction"] is not None and direction and str(r["direction"]) != direction):
            return "metadata-conflict"
        if not self.active(service, r["date"]):
            return "unconfirmed-service"
        if r["sequence"] is None:
            return "no-sequence"
        if (r["trip"], r["sequence"]) not in self.visits:
            return "unknown-sequence"
        return "matched"

    def describe(self, r):
        match = self.match(r)
        original = self.visits.get((r["trip"], r["sequence"])) if match == "matched" else None
        direct, assigned = r["direct"], r["assigned"]
        refs = sorted({x for x in (direct, assigned) if x})
        missing = [sid for sid in refs if sid not in self.stops]
        target = assigned or direct
        parent = self.stops[original][0] if original else ""
        if direct and assigned and direct != assigned:
            outcome = "conflicting-ids"
        elif missing:
            outcome = "missing-id"
        elif "" in (direct, assigned):
            outcome = "blank-field"
        elif not target:
            outcome = "sequence-only" if r["sequence"] is not None else "no-stop-key"
        elif self.stops[target][1] != "0":
            outcome = "not-a-platform"
        elif not original:
            outcome = "uncompared"
        elif original == target:
            outcome = "same-stop"
        elif not parent or not self.stops[target][0]:
            outcome = "unknown-parent"
        elif parent != self.stops[target][0]:
            outcome = "different-parent"
        elif parent not in self.stops or self.stops[parent][1] != "1":
            outcome = "unknown-parent"
        else:
            outcome = "same-station"
        return dict(r, scheduled=original, parent=parent or None,
                    scheduled_name=self.stops[original][2] if original else None,
                    match=match, outcome=outcome, missing=missing,
                    unscheduled_references=sorted(set(refs) & self.unused))


def count(items):
    return dict(sorted(Counter(items).items()))


def analyze(schedule, updates):
    packets = [parse(Path(f)) for f in updates]
    db = Schedule(schedule, packets)
    results, missing, visits = [], set(), set()
    for p in packets:
        records = [db.describe(r) for r in p["rows"]]
        ids = sorted({sid for r in records for sid in r["missing"]})
        missing.update(ids)
        for r in records:
            if r["match"] == "matched":
                visits.update((r["trip"], r["date"], r["sequence"], sid) for sid in r["missing"])
        results.append(dict(file=p["file"], timestamp=p["timestamp"], entities=p["entities"],
                            updates=len(records), matches=count(r["match"] for r in records),
                            outcomes=count(r["outcome"] for r in records),
                            assignments=sum(bool(r["assigned"]) for r in records),
                            missing_ids=ids, rows=records))
    return dict(stops=len(db.stops), stop_times=db.stop_times, unused_platforms=len(db.unused),
                bulletins=results, missing_ids=sorted(missing), distinct_missing_visits=len(visits))


def report(result):
    print(f'Schedule   {result["stops"]:,} stops and stations   {result["stop_times"]:,} visits')
    for b in result["bulletins"]:
        time = datetime.fromtimestamp(b["timestamp"], timezone.utc).isoformat() if b["timestamp"] else "undated"
        print(b["file"], time, b["updates"], "updates,", b["assignments"], "explicit assignments")
        print("  Static join", b["matches"])
        print("  Outcomes", b["outcomes"])
        for r in b["rows"]:
            if r["missing"] or r["outcome"] in ("blank-field", "conflicting-ids"):
                print("  ", r["trip"], r["date"], "sequence", r["sequence"], r["scheduled"] or "?",
                      "->", repr(r["direct"]), "assigned", repr(r["assigned"]), r["outcome"])
    print("Distinct missing IDs", len(result["missing_ids"]), ", ".join(result["missing_ids"]))
    print("Distinct matched trip/date/sequence/missing ID tuples", result["distinct_missing_visits"])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("schedule", type=Path, nargs="?", help="Fixed GTFS Schedule ZIP")
    ap.add_argument("updates", type=Path, nargs="*", help="GTFS Realtime TripUpdates (.pb) files")
    ap.add_argument("--json", action="store_true", help="Emit all records, including unmatched and normal rows")
    ap.add_argument("--fail-on-missing", action="store_true", help="Return 1 for any nonempty ID absent from stops.txt")
    a = ap.parse_args()
    if bool(a.schedule) != bool(a.updates):
        ap.error("Supply a schedule ZIP and at least one .pb file, or no inputs for the demo")
    ev = HERE / "evidence"
    try:
        result = analyze(a.schedule or ev/"schedule.zip", a.updates or sorted(ev.glob("*.pb")))
        if not result["bulletins"]:
            raise ValueError("No input bulletins")
        if a.json:
            print(json.dumps(result, sort_keys=True, ensure_ascii=False, indent=2))
        else:
            report(result)
        return 1 if a.fail_on_missing and result["missing_ids"] else 0
    except (OSError, BadZipFile, UnicodeError, ValueError, csv.Error, DecodeError, OverflowError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    sys.exit(main())
