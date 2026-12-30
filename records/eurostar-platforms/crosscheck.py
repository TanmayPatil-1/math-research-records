#!/usr/bin/env python3
"""Verify the Europe result via generated protobuf bindings and a fresh SQLite join.

This file deliberately does not import the main analysis, wire reader or result
counts. It compares the actual individual observations before counting changes.
"""
import csv
from hashlib import sha256
import io
import json
import lzma
from pathlib import Path
import sqlite3
from zipfile import ZipFile

from google.transit import gtfs_realtime_pb2 as gt

E = Path(__file__).resolve().parent / "evidence"


def must(ok, err):
    if not ok:
        raise ValueError(err)


def import_static(db, src):
    path = E / "eurostar.zip"
    must(sha256(path.read_bytes()).hexdigest() == src["static"]["sha256"], "wrong ZIP")
    tables = {
        "stops": "stop_id location_type parent_station platform_code",
        "stop_times": "trip_id stop_sequence stop_id",
        "trips": "trip_id route_id service_id",
        "calendar_dates": "service_id date exception_type",
        "routes": "route_id route_type",
    }
    with ZipFile(path) as z:
        must(not {"calendar.txt", "location_group_stops.txt", "frequencies.txt"} & set(z.namelist()),
             "unexpected static structure")
        for table, fields in tables.items():
            cols = fields.split()
            db.execute(f"CREATE TABLE {table}(line INTEGER, " + ", ".join(c+" TEXT" for c in cols) + ")")
            with z.open(table+".txt") as f, io.TextIOWrapper(f, encoding="utf-8-sig", newline="") as csvfile:
                db.executemany(f"INSERT INTO {table} VALUES (?"+",?"*len(cols)+")",
                               ((n, *(r[c] for c in cols)) for n, r in enumerate(csv.DictReader(csvfile), 2)))
    db.executescript("""
        CREATE UNIQUE INDEX st ON stops(stop_id);
        CREATE UNIQUE INDEX pos ON stop_times(trip_id,stop_sequence);
        CREATE UNIQUE INDEX trip ON trips(trip_id);
        CREATE UNIQUE INDEX dates ON calendar_dates(service_id,date);
        CREATE INDEX refs ON stop_times(stop_id);
        CREATE TABLE warned AS
            SELECT s.stop_id,s.line,s.parent_station,s.platform_code
            FROM stops s WHERE s.location_type IN ('','0')
                AND NOT EXISTS (SELECT 1 FROM stop_times t WHERE t.stop_id=s.stop_id);
    """)
    groups = json.loads((E/"validator.json").read_bytes())["eurostar"]["notices"]
    group, = [g for g in groups if g["code"] == "stop_without_stop_time"]
    original = sorted((r["stopId"], r["csvRowNumber"]) for r in group["sampleNotices"])
    must(len(original) == group["totalNotices"] == 113 and original ==
         list(db.execute("SELECT stop_id,line FROM warned ORDER BY stop_id")), "warning mismatch")
    db.execute("CREATE TABLE bad AS SELECT trip_id FROM stop_times WHERE 0")
    for g in groups:
        if g["severity"] == "ERROR":
            for row in g["sampleNotices"]:
                must(row["filename"] == "stop_times.txt", "unexpected error source")
                db.execute("INSERT INTO bad SELECT trip_id FROM stop_times WHERE line=?", (row["csvRowNumber"],))


def import_updates(db, src):
    db.execute("""CREATE TABLE live(slot INTEGER, trip TEXT, day TEXT, seq TEXT, route TEXT, sid TEXT,
                                   direct TEXT, ts INTEGER, ss INTEGER, has_event INTEGER, delay INTEGER)""")
    with lzma.open(E/"eurostar.pb.xz", "rb") as stream:
        for slot, meta in enumerate(src["snapshots"]):
            raw = stream.read(meta["size"])
            must(sha256(raw).hexdigest() == meta["sha256"] and slot == meta["slot"], "source drift")
            msg = gt.FeedMessage.FromString(raw)
            must(msg.IsInitialized() and msg.header.incrementality == gt.FeedHeader.FULL_DATASET, "protobuf")
            for e in msg.entity:
                if not e.HasField("trip_update") or e.is_deleted:
                    continue
                t = e.trip_update.trip
                for u in e.trip_update.stop_time_update:
                    a = u.stop_time_properties.assigned_stop_id
                    if a:
                        must(u.HasField("stop_sequence"), "missing sequence")
                        has_event = u.HasField("arrival") or u.HasField("departure")
                        delay = u.arrival.HasField("delay") or u.departure.HasField("delay")
                        db.execute("INSERT INTO live VALUES (?,?,?,?,?,?,?,?,?,?,?)", (
                            slot, t.trip_id, t.start_date, str(u.stop_sequence), t.route_id, a, u.stop_id,
                            t.schedule_relationship, u.schedule_relationship, has_event, delay))
        must(stream.read(1) == b"", "unread input")


def main():
    db = sqlite3.connect(":memory:")
    src = json.loads((E/"sources.json").read_bytes())["eurostar"]
    import_static(db, src)
    import_updates(db, src)
    db.executescript("""
        CREATE TABLE hits AS
        SELECT l.slot,l.trip,l.day,l.seq,l.sid,tt.stop_id AS base,tt.line AS base_line,w.line AS flag_line,
               CASE WHEN l.ss=2 THEN 'N' ELSE 'D' END AS kind
          FROM live l JOIN warned w ON l.sid=w.stop_id
          JOIN trips t ON l.trip=t.trip_id
          JOIN routes r ON r.route_id=t.route_id
          JOIN calendar_dates d ON d.service_id=t.service_id AND d.date=l.day
          JOIN stop_times tt ON tt.trip_id=l.trip AND tt.stop_sequence=l.seq
          JOIN stops b ON b.stop_id=tt.stop_id AND b.parent_station=w.parent_station
          JOIN stops p ON p.stop_id=b.parent_station AND p.location_type='1'
         WHERE l.ts=0 AND r.route_type='2' AND d.exception_type='1'
           AND (l.direct='' OR l.direct=l.sid) AND (l.route='' OR l.route=t.route_id)
           AND b.platform_code='' AND w.platform_code<>'' AND b.location_type IN ('','0')
           AND ((l.ss=2 AND l.has_event=0) OR (l.ss=0 AND l.delay=1))
           AND l.trip NOT IN (SELECT trip_id FROM bad);
        CREATE UNIQUE INDEX unique_visit ON hits(trip,day,seq,slot);
        CREATE TABLE visits AS
        SELECT trip,day,seq,COUNT(DISTINCT sid) AS targets,MAX(kind='D') AS delayed
          FROM hits GROUP BY trip,day,seq;
    """)
    actual = sorted(db.execute("SELECT trip,day,seq,sid,base,base_line,flag_line,slot,kind FROM hits"))
    expected = []
    with (E/"assignments.csv").open(newline="") as f:
        for r in csv.DictReader(f):
            for slot, kind in enumerate(r["samples"]):
                if kind != ".":
                    expected.append((r["trip_id"], r["start_date"], r["sequence"], r["assigned_stop_id"],
                                     r["scheduled_stop"], int(r["stop_times_row"]), int(r["stops_row"]), slot, kind))
    must(actual == sorted(expected), "row-level replay differs")
    tally = db.execute("""SELECT COUNT(*), SUM(delayed=0), SUM(targets), SUM(targets>1),
                          SUM(targets>1 AND delayed=0) FROM visits""").fetchone()
    must(tally == (63, 50, 70, 7, 5), "visit counts")
    must(db.execute("SELECT COUNT(*) FROM live").fetchone()[0] == 3267, "all assignments")
    must(db.execute("SELECT COUNT(DISTINCT sid) FROM hits").fetchone()[0] == 7, "platform IDs")
    print(f"PASS. 113 warning IDs and rows, {len(actual):,} individual observations.")
    print("Positions / NO_DATA only / target keys / switches / switches only NO_DATA:", *tally)


if __name__ == "__main__":
    main()
