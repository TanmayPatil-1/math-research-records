"""Independent check of the frozen December bulletin via Protocol Buffers and SQLite."""
from collections import Counter
import csv
from pathlib import Path
from hashlib import sha256
from io import TextIOWrapper
import argparse
import gzip
import json
import sqlite3
from zipfile import ZipFile

from google.transit import gtfs_realtime_pb2 as rt

HERE = Path(__file__).resolve().parent / "evidence"


def ensure(ok, detail):
    if not ok:
        raise ValueError(detail)


def packet(meta, name):
    with gzip.open(HERE / name) as f:
        raw = f.read()
    ensure(sha256(raw).hexdigest() == meta["bulletins"][name]["sha256"], "Changed " + name)
    return raw


def from_wire(feed):
    for e in feed.entity:
        ensure(e.HasField("trip_update") and not e.is_deleted, "Unexpected entity")
        trip = e.trip_update.trip
        for s in e.trip_update.stop_time_update:
            ensure(s.HasField("stop_sequence") and s.HasField("stop_id"), "Missing stop key")
            yield (e.id, trip.trip_id, trip.route_id, trip.direction_id, trip.start_date, trip.start_time,
                   rt.TripDescriptor.ScheduleRelationship.Name(trip.schedule_relationship),
                   s.stop_sequence, s.stop_id, s.stop_time_properties.assigned_stop_id,
                   rt.TripUpdate.StopTimeUpdate.ScheduleRelationship.Name(s.schedule_relationship),
                   s.arrival.time, s.departure.time)


def from_json(feed):
    for e in feed["entity"]:
        u = e["trip_update"]
        t = u["trip"]
        for s in u.get("stop_time_update", []):
            yield (e["id"], t["trip_id"], t["route_id"], t["direction_id"], t["start_date"],
                   t.get("start_time", ""), t.get("schedule_relationship", "SCHEDULED"),
                   s["stop_sequence"], s["stop_id"], s.get("stop_time_properties", {}).get("assigned_stop_id", ""),
                   s.get("schedule_relationship", "SCHEDULED"),
                   int(s.get("arrival", {}).get("time", 0)), int(s.get("departure", {}).get("time", 0)))


def project(z, name, columns):
    with TextIOWrapper(z.open(name + ".txt"), encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream)
        header = next(rows)
        indices = [header.index(k) for k in columns.split()]
        for r in rows:
            if r:
                yield tuple(r[i] for i in indices)


def main(path):
    meta = json.loads((HERE / "sources.json").read_bytes())
    ensure(sha256(path.read_bytes()).hexdigest() == meta["schedule"]["zip_sha256"], "Wrong static schedule")
    binary = rt.FeedMessage.FromString(packet(meta, "trips.pb.gz"))
    doc = json.loads(packet(meta, "trips.json.gz"))
    ensure(binary.IsInitialized() and binary.header.timestamp == doc["header"]["timestamp"] == 1798508396,
           "Header mismatch")
    ensure(len(binary.entity) == len(doc["entity"]) == 1690 and
           {e.id for e in binary.entity} == {e["id"] for e in doc["entity"]}, "Different entity IDs")
    events = list(from_wire(binary))
    ensure(len(events) == 22723 and Counter(events) == Counter(from_json(doc)),
           "The two encodings disagree on stop updates")
    ensure(not any(e[9] for e in events), "Expected no explicit assignments in this bulletin")
    print("PASS 1,690 entities and 22,723 stop updates agree on the projected fields")

    # This is an independent replay of one bulletin. All warning hits occur on
    # Monday 2026-12-28. Require that fact before using the Monday service flag.
    db = sqlite3.connect(":memory:")
    db.executescript("""
      CREATE TABLE live(eid, trip, route, direction, day, start, tripstatus,
                        seq, sid, assigned, stopstatus, arr, dep);
      CREATE TABLE station(sid TEXT PRIMARY KEY, parent, label, kind, mode);
      CREATE TABLE scheduled(sid TEXT PRIMARY KEY);
      CREATE TABLE times(trip, seq INTEGER, sid, dep, PRIMARY KEY(trip,seq));
      CREATE TABLE tripdef(trip TEXT PRIMARY KEY, route, service, direction INTEGER);
      CREATE TABLE weekly(service TEXT PRIMARY KEY, monday, fromdate, todate);
      CREATE TABLE special(service, day, code, PRIMARY KEY(service,day));
    """)
    db.executemany("INSERT INTO live VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)", events)
    wanted = {e[1] for e in events}
    with ZipFile(path) as z:
        ensure("location_group_stops.txt" not in z.namelist(), "Unexpected groups")
        db.executemany("INSERT INTO station VALUES(?,?,?,?,?)",
                       project(z, "stops", "stop_id parent_station platform_code location_type vehicle_type"))
        db.executemany("INSERT INTO weekly VALUES(?,?,?,?)",
                       project(z, "calendar", "service_id monday start_date end_date"))
        db.executemany("INSERT INTO special VALUES(?,?,?)",
                       project(z, "calendar_dates", "service_id date exception_type"))
        db.executemany("INSERT INTO tripdef VALUES(?,?,?,?)",
                       project(z, "trips", "trip_id route_id service_id direction_id"))
        used, total = set(), 0
        for t, n, s, departure in project(z, "stop_times", "trip_id stop_sequence stop_id departure_time"):
            total += 1
            used.add(s)
            if t in wanted:
                db.execute("INSERT INTO times VALUES(?,?,?,?)", (t, int(n), s, departure))
        ensure(total == 3251303, "Unexpected number of stop times")
        db.executemany("INSERT INTO scheduled VALUES(?)", ((s,) for s in used))

    db.executescript("""
      CREATE TEMP VIEW warnings AS
        SELECT sid FROM station WHERE kind IN ('0','')
        EXCEPT SELECT sid FROM scheduled;
      CREATE TEMP VIEW hits AS SELECT l.* FROM live l JOIN warnings w USING(sid);
    """)
    group, = json.loads((HERE / "warnings.json").read_bytes())["notices"]
    reconstructed = {s for s, in db.execute("SELECT sid FROM warnings")}
    ensure(len(reconstructed) == group["totalNotices"] == len(group["sampleNotices"]) == 142 and
           reconstructed == {r["stopId"] for r in group["sampleNotices"]}, "Wrong warnings")
    ensure(list(db.execute("SELECT DISTINCT day FROM hits")) == [("20261228",)], "Unexpected date")
    statuses = dict(db.execute("SELECT tripstatus,count(*) FROM hits GROUP BY tripstatus"))
    ensure(statuses == {"SCHEDULED": 4, "ADDED": 1, "CANCELED": 1}, "Wrong candidate set")
    result = list(db.execute("""
        SELECT h.trip, h.seq, s.sid, h.sid FROM hits h
        JOIN tripdef t ON t.trip=h.trip AND h.route=t.route AND h.direction=t.direction
        JOIN times s ON s.trip=t.trip AND s.seq=h.seq
        JOIN station platform ON h.sid=platform.sid
        JOIN station original ON s.sid=original.sid AND original.parent=platform.parent
        JOIN station parent ON parent.sid=original.parent AND parent.kind='1'
        LEFT JOIN weekly wk ON t.service=wk.service
        LEFT JOIN special x ON x.service=t.service AND x.day=h.day
        WHERE h.tripstatus='SCHEDULED' AND h.stopstatus='SCHEDULED'
          AND (h.arr>0 OR h.dep>0) AND h.assigned=''
          AND platform.label<>'' AND original.label='' AND platform.mode=original.mode
          AND original.kind='0' AND platform.kind='0'
          AND h.start=(SELECT q.dep FROM times q WHERE q.trip=h.trip ORDER BY q.seq LIMIT 1)
          AND (x.code='1' OR (x.code IS NULL AND wk.monday='1' AND h.day BETWEEN wk.fromdate AND wk.todate))
        ORDER BY h.trip
    """))
    db.close()
    expected = json.loads((HERE / "expected.json").read_bytes())
    reference = sorted((e["trip"], e["sequence"], e["scheduled"], e["direct"])
                       for e in expected["entries"] if e["outcome"] == "direct-reference")
    ensure(len(result) == 4 and result == reference, "Wrong trip/sequence transitions")
    print("PASS 142 warnings, 6 references, 1 added, 1 canceled, 4 exact transitions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    main(parser.parse_args().archive)
