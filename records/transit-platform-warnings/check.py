"""Trace GTFS stop_without_stop_time notices into a fixed-schedule TripUpdates feed.

Python 3.11+. No dependencies for the JSON path. All network access is opt-in
through a separate fetch command. This is a scoped audit, not a GTFS validator.
"""
import argparse
import csv
from datetime import datetime
import gzip
from hashlib import sha256
from io import TextIOWrapper
import json
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"


def require(test, msg):
    if not test:
        raise ValueError(msg)


def unique(items):
    result = {}
    for k, v in items:
        require(k not in result, f"Duplicate field: {k}")
        result[k] = v
    return result


def json_file(p):
    raw = Path(p).read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    return json.loads(raw, object_pairs_hook=unique)


def warnings(report):
    if any(n.get("severity") == "ERROR" for n in report["notices"]):
        raise ValueError("Resolve GTFS errors before comparing the schedule")
    groups = [n for n in report["notices"] if n["code"] == "stop_without_stop_time"]
    require(len(groups) == 1, "Need one complete stop_without_stop_time group")
    group = groups[0]
    ids = [n["stopId"] for n in group["sampleNotices"]]
    require(len(set(ids)) == len(ids) == group["totalNotices"], "Incomplete or repeated warning IDs")
    require(all(isinstance(i, str) and i for i in ids), "Invalid stop ID")
    return set(ids)


def scan(snapshot, flagged):
    header = snapshot["header"]
    require(header.get("incrementality", "FULL_DATASET") == "FULL_DATASET",
            "A differential bulletin is not a complete snapshot")
    ids, rows, total, assignments = set(), [], 0, 0
    for entity in snapshot["entity"]:
        eid = entity["id"]
        require(eid and eid not in ids and not entity.get("is_deleted"), "Duplicate, empty or deleted entity")
        ids.add(eid)
        if "trip_update" not in entity:
            continue
        u = entity["trip_update"]
        t = u["trip"]
        for stop in u.get("stop_time_update", []):
            total += 1
            explicit = stop.get("stop_time_properties", {}).get("assigned_stop_id", "")
            named = stop.get("stop_id", "")
            if explicit:
                assignments += 1
            if not any(target in flagged for target in (explicit, named)):
                continue
            seq = stop.get("stop_sequence")
            require(seq is None or type(seq) is int and seq >= 0, "Invalid stop sequence")
            time = stop.get("departure", {}).get("time") or stop.get("arrival", {}).get("time")
            rows.append(dict(trip=t.get("trip_id", ""), date=t.get("start_date", ""),
                             start=t.get("start_time", ""), route=t.get("route_id", ""),
                             direction=t.get("direction_id"), sequence=seq, direct=named,
                             assigned=explicit, trip_status=t.get("schedule_relationship", "SCHEDULED"),
                             stop_status=stop.get("schedule_relationship", "SCHEDULED"),
                             event_time=int(time) if time is not None else None))
    return dict(timestamp=int(header["timestamp"]), entities=len(ids), stop_updates=total,
                explicit_assignments=assignments, warning_ids=len(flagged)), rows


def table(z, name):
    fn = name + ".txt"
    require(z.namelist().count(fn) == 1, "Missing or repeated " + fn)
    with TextIOWrapper(z.open(fn), encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f, strict=True)
        require(len(reader.fieldnames) == len(set(reader.fieldnames)), "Repeated header in " + fn)
        for row in reader:
            require(None not in row and None not in row.values(), "Invalid CSV row in " + fn)
            yield row


def extract(path, flagged, rows):
    """Collect the exact static records needed by the candidate rows.

    The full stop_times table is always scanned to reconstruct the warning set.
    """
    wanted = {r["trip"] for r in rows if r["trip"]}
    sequences = {(r["trip"], r["sequence"]) for r in rows}
    dates = {r["date"] for r in rows}
    with ZipFile(path) as z:
        require(not {"frequencies.txt", "location_group_stops.txt", "locations.geojson"}.intersection(z.namelist()),
                "Frequency service and location groups/zones need different rules")
        stops = {}
        for s in table(z, "stops"):
            key = s["stop_id"]
            require(key and key not in stops, "Missing or duplicate static stop ID")
            stops[key] = dict(kind=s.get("location_type") or "0", parent=s.get("parent_station", ""),
                              code=s.get("platform_code", ""), mode=s.get("vehicle_type", ""))
        trips = {}
        for t in table(z, "trips"):
            key = t["trip_id"]
            if key in wanted:
                require(key not in trips, "Repeated static trip")
                trips[key] = dict(route=t["route_id"], service=t["service_id"],
                                  direction=t.get("direction_id", ""), stops={})
        used, n = set(), 0
        require(z.namelist().count("stop_times.txt") == 1, "Missing or repeated stop_times.txt")
        with TextIOWrapper(z.open("stop_times.txt"), encoding="utf-8-sig", newline="") as f:
            data = csv.reader(f, strict=True)
            names = next(data)
            require(len(names) == len(set(names)), "Duplicate stop_times field")
            ti, si, qi, di = map(names.index, ["trip_id", "stop_id", "stop_sequence", "departure_time"])
            for v in data:
                if not v:
                    continue
                n += 1
                require(len(v) == len(names), "Uneven stop_times row")
                key, sid = v[ti], v[si]
                require(sid in stops and stops[sid]["kind"] == "0", "Unknown or non-platform stop time")
                used.add(sid)
                if key not in wanted:
                    continue
                require(key in trips, "Missing static trip")
                trip = trips[key]
                seq = int(v[qi])
                if seq < trip.get("first_sequence", 2**63):
                    trip.update(first_sequence=seq, start=v[di])
                if (key, seq) in sequences:
                    require(str(seq) not in trip["stops"], "Ambiguous trip and sequence")
                    trip["stops"][str(seq)] = sid
        derived = {k for k, s in stops.items() if s["kind"] == "0"} - used
        require(derived == flagged, "Static schedule and warning set differ")
        services = {t["service"] for t in trips.values()}
        calendar, exceptions = {}, {}
        require("calendar.txt" in z.namelist() or "calendar_dates.txt" in z.namelist(), "No service calendar")
        if "calendar.txt" in z.namelist():
            for c in table(z, "calendar"):
                key = c["service_id"]
                if key in services:
                    require(key not in calendar, "Duplicate service ID")
                    calendar[key] = {k: c[k] for k in ("start_date", "end_date", *DAYS)}
        if "calendar_dates.txt" in z.namelist():
            for c in table(z, "calendar_dates"):
                if c["service_id"] not in services or c["date"] not in dates:
                    continue
                by_date = exceptions.setdefault(c["service_id"], {})
                require(c["date"] not in by_date and c["exception_type"] in ("1", "2"), "Ambiguous exception")
                by_date[c["date"]] = c["exception_type"]
        relevant = {sid for row in rows for sid in (row["direct"], row["assigned"]) if sid}
        relevant.update(sid for t in trips.values() for sid in t["stops"].values())
        relevant.update(stops[k]["parent"] for k in list(relevant) if k in stops and stops[k]["parent"])
        return dict(calendar=calendar, exceptions=exceptions, trips=trips, stop_time_rows=n,
                    stops={k: stops[k] for k in sorted(relevant) if k in stops})


DAYS = ("monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday")


def active(data, service, date):
    if not date or len(date) != 8:
        return False
    dt = datetime.strptime(date, "%Y%m%d")
    override = data["exceptions"].get(service, {}).get(date)
    if override is not None:
        return override == "1"
    c = data["calendar"].get(service)
    return bool(c and c["start_date"] <= date <= c["end_date"] and c[DAYS[dt.weekday()]] == "1")


def classify(row, data):
    if row["trip_status"] != "SCHEDULED":
        return "excluded-trip-" + row["trip_status"]
    if row["stop_status"] != "SCHEDULED" and not (row["assigned"] and row["stop_status"] == "NO_DATA"):
        return "excluded-stop-" + row["stop_status"]
    if row["direct"] and row["assigned"] and row["direct"] != row["assigned"]:
        return "inconsistent-stop-ids"
    if not row["assigned"] and (row["event_time"] is None or row["event_time"] <= 0):
        return "no-timed-prediction"
    t = data["trips"].get(row["trip"])
    if not t or row["sequence"] is None:
        return "unknown-trip-or-sequence"
    if not active(data, t["service"], row["date"]):
        return "unconfirmed-service"
    if row["route"] and row["route"] != t["route"]:
        return "wrong-route"
    if row["direction"] is not None and t["direction"] and str(row["direction"]) != t["direction"]:
        return "wrong-direction"
    if row["start"] and row["start"] != t.get("start"):
        return "different-start-time"
    original = t["stops"].get(str(row["sequence"]))
    target = row["assigned"] or row["direct"]
    if not original or target not in data["stops"]:
        return "unknown-static-stop"
    source, dest = data["stops"][original], data["stops"][target]
    parent = dest["parent"]
    if (not parent or source["parent"] != parent or original == target
            or data["stops"].get(parent, {}).get("kind") != "1"):
        return "no-common-station"
    if source["kind"] != "0" or dest["kind"] != "0" or not dest["code"] or source["code"]:
        return "not-uncoded-to-coded"
    if dest["mode"] and source["mode"] and dest["mode"] != source["mode"]:
        return "mode-conflict"
    return "explicit-assignment" if row["assigned"] else "direct-reference"


def summarize(stats, rows, data):
    entries, keys = [], set()
    for row in rows:
        outcome = classify(row, data)
        scheduled = data["trips"].get(row["trip"], {}).get("stops", {}).get(str(row["sequence"]))
        key = row["trip"], row["date"], row["start"], row["sequence"]
        if outcome in ("explicit-assignment", "direct-reference"):
            require(key not in keys, "Repeated qualifying trip and stop sequence")
            keys.add(key)
        entries.append(dict(row, outcome=outcome, scheduled=scheduled))
    return dict(stats, warning_references=len(entries), matched=len(keys),
                entries=sorted(entries, key=lambda r: (r["date"], r["trip"], str(r["sequence"]))))


def trace(snapshot, report, archive=None, projection=None):
    require((archive is None) != (projection is None), "Supply exactly one static input")
    flagged = warnings(report)
    stats, rows = scan(snapshot, flagged)
    data = extract(archive, flagged, rows) if archive is not None else projection
    return summarize(stats, rows, data), data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--schedule", type=Path, help="Complete fixed-schedule GTFS ZIP")
    ap.add_argument("--warnings", type=Path, help="Complete official validator report.json")
    ap.add_argument("--updates", type=Path, help="MBTA-style JSON TripUpdates, optionally gzip-compressed")
    ap.add_argument("--json", action="store_true", help="Print every matching and excluded row as JSON")
    a = ap.parse_args()
    custom = bool(a.updates or a.warnings)
    if custom and not all([a.schedule, a.warnings, a.updates]):
        ap.error("Custom input requires --schedule, --warnings and --updates")
    if not custom:
        src = json_file(EVIDENCE / "sources.json")
        if a.schedule:
            from hashlib import file_digest
            with a.schedule.open('rb') as f:
                require(file_digest(f, 'sha256').hexdigest() == src["schedule"]["zip_sha256"],
                        "Wrong archive for the pinned replay")
        raw = gzip.decompress((EVIDENCE / "trips.json.gz").read_bytes())
        require(sha256(raw).hexdigest() == src["bulletins"]["trips.json.gz"]["sha256"], "Changed JSON")
    result, projection = trace(json_file(a.updates or EVIDENCE / "trips.json.gz"),
                               json_file(a.warnings or EVIDENCE / "warnings.json"), a.schedule,
                               None if a.schedule else json_file(EVIDENCE / "schedule-extract.json"))
    if not custom:
        require(projection == json_file(EVIDENCE / "schedule-extract.json"), "Schedule extract differs")
        require(result == json_file(EVIDENCE / "expected.json"), "Replay differs")
    if a.json:
        print(json.dumps(result, indent=2, sort_keys=True))
        return
    if custom:
        print("Checked supplied warning set and timetable against the supplied bulletin")
    else:
        print("Full schedule verified" if a.schedule else "Offline replay using saved schedule rows")
    print(f"{result['warning_ids']} warnings | {result['stop_updates']} stop updates | "
          f"{result['warning_references']} references | {result['matched']} matched")
    for row in result["entries"]:
        print(row["trip"], row["scheduled"] or "-", "->", row["assigned"] or row["direct"], row["outcome"])


if __name__ == "__main__":
    main()
