"""Replay the December 29 report and check it by a separate SQLite join."""
from collections import Counter
from datetime import datetime, timedelta, timezone
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import csv
import io
import json
import sqlite3
import sys

from google.transit import gtfs_realtime_pb2 as rt

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import railcheck

EV = ROOT / "evidence"
STATS = [(40, 393, 37, 9, 2), (42, 398, 37, 8, 2), (48, 434, 42, 6, 3)]
WARNED = {"KEA_3", "KEA_4", "KIL_3", "KIL_4", "KVH_3", "KVH_4"}


def ensure(condition, why):
    if not condition:
        raise ValueError(why)


def rows(z, name, columns):
    with io.TextIOWrapper(z.open(name + ".txt"), encoding="utf-8-sig", newline="") as f:
        data = csv.reader(f, strict=True)
        head = next(data)
        indices = [head.index(c) for c in columns.split()]
        for r in data:
            ensure(len(r) == len(head), name + " row width")
            yield tuple(r[i] for i in indices)


def load_static(db, path, expected):
    defs = {
        "stops": ("id TEXT PRIMARY KEY,parent,kind,name", "stop_id parent_station location_type stop_name"),
        "trips": ("id TEXT PRIMARY KEY,route,service", "trip_id route_id service_id"),
        "calendar": ("service TEXT PRIMARY KEY,first,last,mon,tue",
                     "service_id start_date end_date monday tuesday"),
        "calendar_dates": ("service,day,kind,PRIMARY KEY(service,day)", "service_id date exception_type"),
        "stop_times": ("trip,seq INTEGER,sid,dep,PRIMARY KEY(trip,seq)",
                       "trip_id stop_sequence stop_id departure_time")
    }
    with ZipFile(path) as z:
        for name, row in expected.items():
            ensure(sha256(z.read(name)).hexdigest() == row["sha256"], "changed table " + name)
        for name, (definition, fields) in defs.items():
            db.execute(f"CREATE TABLE {name}({definition})")
            params = ",".join("?" for _ in fields.split())
            db.executemany(f"INSERT INTO {name} VALUES({params})", rows(z, name, fields))
    ensure(db.execute("SELECT count(*) FROM stop_times").fetchone()[0] == 161936, "schedule size")
    ensure(db.execute("SELECT count(*) FROM stops").fetchone()[0] == 758, "stop count")
    ensure(not db.execute("SELECT id FROM stops WHERE kind IN ('','0') EXCEPT SELECT sid FROM stop_times").fetchall(),
           "unexpected unscheduled stop")


def sql_rows(db, path, checksum):
    packet = path.read_bytes()
    ensure(sha256(packet).hexdigest() == checksum, "changed bulletin")
    doc = rt.FeedMessage.FromString(packet)
    ensure(doc.IsInitialized() and not doc.header.incrementality, "invalid bulletin")
    ensure(datetime.fromtimestamp(doc.header.timestamp, timezone.utc).strftime("%Y%m%dT%H%M%SZ.pb") == path.name,
           "timestamp differs")
    db.execute("DROP TABLE IF EXISTS live")
    db.execute("CREATE TABLE live(eid,trip,day,route,seq INTEGER,sid,aid,arr,dep,PRIMARY KEY(trip,day,seq))")
    for entity in doc.entity:
        update = entity.trip_update
        t = update.trip
        ensure(t.schedule_relationship == 0 and t.start_date in {"20261228","20261229"}, "unexpected service")
        for stop in update.stop_time_update:
            ensure(stop.schedule_relationship == 0 and stop.HasField("stop_sequence"), "unexpected stop status")
            props = stop.stop_time_properties
            ensure(stop.HasField("stop_id") != props.HasField("assigned_stop_id"), "expected just one ID field")
            a = props.assigned_stop_id if props.HasField("assigned_stop_id") else None
            s = stop.stop_id if stop.HasField("stop_id") else None
            ensure(a != "", "unexpected blank assignment")
            db.execute("INSERT INTO live VALUES(?,?,?,?,?,?,?,?,?)",
                       (entity.id,t.trip_id,t.start_date,t.route_id,stop.stop_sequence,s,a,
                        stop.arrival.delay if stop.arrival.HasField("delay") else None,
                        stop.departure.delay if stop.departure.HasField("delay") else None))
    # The only two service dates in these feeds are Monday and Tuesday.
    result = db.execute("""
        SELECT l.*, v.sid AS scheduled, v.dep AS planned, s.parent, s.name,
          CASE WHEN l.sid='' THEN 'blank-field'
               WHEN u.id IS NULL THEN 'missing-id'
               WHEN v.sid=u.id THEN 'same-stop'
               WHEN s.parent=u.parent AND p.kind='1' THEN 'same-station'
               ELSE 'other' END AS result
        FROM live AS l
        JOIN trips t ON t.id=l.trip AND t.route=l.route
        JOIN stop_times v ON l.trip=v.trip AND l.seq=v.seq
        JOIN stops s ON s.id=v.sid
        JOIN stops p ON p.id=s.parent
        LEFT JOIN stops u ON u.id=coalesce(l.aid,l.sid)
        LEFT JOIN calendar c ON c.service=t.service
        LEFT JOIN calendar_dates x ON x.service=t.service AND x.day=l.day
        WHERE x.kind='1' OR (x.kind IS NULL AND l.day BETWEEN c.first AND c.last
          AND CASE WHEN l.day='20261228' THEN c.mon ELSE c.tue END='1')
        ORDER BY l.eid, l.seq
    """).fetchall()
    ensure(len(result) == db.execute("SELECT count(*) FROM live").fetchone()[0], "unmatched SQL row")
    return len(doc.entity), result


def compare_history(row, history):
    item = history[row["eid"]]
    ensure(f'{item["train"]}_update_{item["version"]}' == row["eid"], "history version")
    ensure(item["date"].replace("-","") == row["day"], "date mismatch")
    # Fixed UTC+02 applies in Helsinki on these specific December dates.
    midnight = datetime.fromisoformat(item["date"]).replace(tzinfo=timezone(timedelta(hours=2)))
    h, m, s = map(int, row["planned"].split(":"))
    scheduled = midnight + timedelta(hours=h,minutes=m,seconds=s)
    dep, = [q for q in item["rows"] if q["type"] == "DEPARTURE" and q["stationShortCode"] == row["parent"]
            and datetime.fromisoformat(q["scheduledTime"]) == scheduled]
    ensure(not dep["cancelled"] and dep["commercialStop"], "non-commercial or cancelled")
    station_track = dep["stationShortCode"] + "_" + dep["commercialTrack"]
    if row["result"] == "missing-id":
        ensure(row["sid"] == station_track and row["aid"] is None, "track mismatch")
    else:
        ensure(row["seq"] == 1 and row["sid"] == "" and row["aid"] is None, "not an empty origin")
        delta = datetime.fromisoformat(dep["actualTime"]) - scheduled
        ensure(delta == timedelta(seconds=row["dep"]) and row["arr"] == row["dep"] < 0, "early time mismatch")
        ensure(row["scheduled"] == station_track, "origin track mismatch")
    return station_track


def verify():
    meta = json.loads((EV/"sources.json").read_bytes())
    history = json.loads((EV/"history.json").read_bytes())
    z = EV/"schedule.zip"
    files = [EV/name for name in sorted(meta["updates"])]
    ensure(len(files)==3, "unexpected number of feeds")
    run = railcheck.analyze(z, files)
    ensure(set(run["missing_ids"]) == WARNED and run["distinct_missing_visits"] == 11, "ID set differs")
    db = sqlite3.connect(":memory:")
    db.row_factory = sqlite3.Row
    load_static(db, z, meta["tables"])
    cases, visits, blanks, versions = [], set(), set(), set()
    for expected, file, stats in zip(STATS, files, run["bulletins"], strict=True):
        count, result = sql_rows(db, file, meta["updates"][file.name]["sha256"])
        outcomes = Counter(r["result"] for r in result)
        actual = (count,len(result),sum(r["aid"] is not None for r in result),
                  outcomes["missing-id"],outcomes["blank-field"])
        ensure(actual == expected and not outcomes["other"], "unexpected bulletin summary")
        keys = {(r["entity"],r["sequence"]): r for r in stats["rows"]}
        ensure(len(keys)==len(result)==len(stats["rows"]), "different key counts")
        for r in result:
            py = keys[r["eid"],r["seq"]]
            pairs = [("trip","trip"), ("date","day"), ("route","route"), ("direct","sid"),
                     ("assigned","aid"), ("scheduled","scheduled"), ("parent","parent"),
                     ("scheduled_name","name"), ("outcome","result"), ("arrival_delay","arr"),
                     ("departure_delay","dep")]
            ensure(py["match"]=="matched" and all(py[a]==r[b] for a,b in pairs), "SQL / Python disagreement")
            if r["result"] in ("blank-field","missing-id"):
                track = compare_history(r, history)
                cases.append(dict(bulletin=file.name,history_stop=track,**dict(r)))
                versions.add(r["eid"])
                if r["result"] == "missing-id":
                    visits.add((r["trip"],r["day"],r["seq"],r["sid"]))
                else:
                    blanks.add((r["trip"],r["day"],r["seq"],r["dep"]))
        print("PASS", file.name, len(result), "updates,", actual[3], "unknown stop references,", actual[4], "blank")
    db.close()
    ensure(versions==set(history) and len(versions)==9, "train versions")
    ensure(len(visits)==11 and len({r[0] for r in visits})==4, "distinct visits")
    ensure(len(blanks)==3 and sorted(r[-1] for r in blanks)==[-11,-8,-5], "blank origins")
    ensure(len(cases)==30, "observed case count")
    ensure(cases==json.loads((EV/"observations.json").read_bytes()), "case list differs")
    print("PASS 1,225 updates. All 30 flagged observations match the selected archived train data.")
    print("PASS 6 absent IDs at 3 stations, 11 distinct visits on 4 trips, 3 separate blank origins.")


if __name__ == "__main__":
    verify()
