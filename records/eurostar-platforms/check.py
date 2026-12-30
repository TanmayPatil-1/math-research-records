#!/usr/bin/env python3
"""Replay all 94 frozen bulletins using only the Python 3.11+ standard library."""
import argparse
from collections import Counter, defaultdict
import csv
from datetime import datetime, timedelta, timezone
from hashlib import sha256
import io
import json
import lzma
from pathlib import Path
import sys
from zipfile import ZipFile

HOME = Path(__file__).resolve().parent
E = HOME / "evidence"
sys.path.insert(0, str(HOME))
from project_mbta import build, encode, require, rows
from wire import parse

CODE = "stop_without_stop_time"


def read(name):
    return json.loads((E / name).read_bytes())


def warning_rows(report):
    require(report["validatorVersion"] == "9.0.1", "wrong validator")
    groups = [g for g in report["notices"] if g["code"] == CODE]
    require(len(groups) == 1 and groups[0]["severity"] == "WARNING", "wrong notice")
    g = groups[0]
    mapping = {x["stopId"]: x["csvRowNumber"] for x in g["sampleNotices"]}
    require(len(mapping) == g["totalNotices"] == len(g["sampleNotices"]), "incomplete IDs")
    return mapping


def policies(stops, used, official):
    # Values are (file row, location type, parent, platform code).
    unused = {i: s[0] for i, s in stops.items() if s[1] == "0" and i not in used}
    require(unused == official, "warning IDs or CSV rows disagree")
    siblings = defaultdict(set)
    for i in used:
        _, kind, parent, _ = stops[i]
        if parent and kind == "0":
            siblings[parent].add(i)
    broad, narrow = {}, {}
    for i in sorted(unused):
        _, _, parent, code = stops[i]
        if not code or not parent:
            continue
        require(stops[parent][1] == "1", "expected parent station")
        if siblings[parent]:
            broad[i] = siblings[parent]
            general = {j for j in siblings[parent] if not stops[j][3]}
            if general:
                narrow[i] = general
    return broad, narrow


def schedule(path, digest, report):
    require(sha256(path.read_bytes()).hexdigest() == digest, "schedule hash")
    errors = [g for g in report["notices"] if g["severity"] == "ERROR"]
    err_rows = set()
    for g in errors:
        require(g["code"] == "start_and_end_range_out_of_order" and
                len(g["sampleNotices"]) == g["totalNotices"], "unexpected error category")
        for s in g["sampleNotices"]:
            require(s["filename"] == "stop_times.txt", "error outside stop times")
            err_rows.add(s["csvRowNumber"])
    with ZipFile(path) as z:
        require(not set(z.namelist()) & {"frequencies.txt", "location_group_stops.txt"},
                "expected direct references and no frequencies")
        stops = {}
        for n, r in enumerate(rows(z, "stops"), 2):
            i = r["stop_id"]
            require(i and i not in stops, "invalid stop key")
            stops[i] = (n, r.get("location_type") or "0", r["parent_station"], r["platform_code"])
        trips = {}
        for t in rows(z, "trips"):
            require(t["trip_id"] not in trips, "duplicate trip")
            trips[t["trip_id"]] = (t["route_id"], t["service_id"])
        types = {r["route_id"]: r["route_type"] for r in rows(z, "routes")}
        calls, bad = {}, set()
        for n, r in enumerate(rows(z, "stop_times"), 2):
            key = (r["trip_id"], int(r["stop_sequence"]))
            require(key not in calls and r["stop_id"] in stops, "invalid scheduled position")
            calls[key] = (r["stop_id"], n)
            if n in err_rows:
                bad.add(key[0])
        require(len(bad) == len(err_rows), "error row did not identify a distinct trip")
        active = set()
        if "calendar_dates.txt" in z.namelist():
            require("calendar.txt" not in z.namelist(), "unexpected calendar")
            for d in rows(z, "calendar_dates"):
                if d["exception_type"] == "1":
                    active.add((d["service_id"], d["date"]))
        official = warning_rows(report)
        broad, narrow = policies(stops, {x[0] for x in calls.values()}, official)
    return dict(stops=stops, trips=trips, types=types, active=active, calls=calls,
                bad=bad, warned=official, broad=broad, narrow=narrow)


def bulletins(src, agency):
    packets = src[agency]["snapshots"]
    require(len(packets) == 47, "wrong number of bulletins")
    origin = datetime.fromisoformat(src["grid_start"])
    last = -1
    seen = set()
    with lzma.open(E / (agency + ".pb.xz"), "rb") as f:
        for slot, r in enumerate(packets):
            grid = origin + timedelta(seconds=300 * slot)
            require(r["slot"] == slot and datetime.fromisoformat(r["slot_utc"]) == grid,
                    "capture grid mismatch")
            late = (datetime.fromisoformat(r["requested_utc"]) - grid).total_seconds()
            require(0 <= late < 60, "request outside slot")
            packet = f.read(r["size"])
            digest = sha256(packet).hexdigest()
            require(len(packet) == r["size"] and digest == r["sha256"] and digest not in seen,
                    "duplicate, truncated or changed packet")
            seen.add(digest)
            header, updates = parse(packet)
            require(header > last and datetime.fromtimestamp(header, timezone.utc) ==
                    datetime.fromisoformat(r["header"]), "header mismatch")
            last = header
            yield slot, updates
        require(not f.read(1), "unaccounted bytes")


def checked_base(u, s):
    require(u.sequence is not None, "missing stop sequence")
    require(not u.direct or u.direct == u.assigned, "conflicting direct and assigned IDs")
    rid, sid = s["trips"][u.trip]
    require((sid, u.day) in s["active"], "service not active")
    require((not u.route or u.route == rid) and s["types"][rid] == "2", "route mismatch")
    base, _ = s["calls"][u.trip, u.sequence]
    a, b = s["stops"][base], s["stops"][u.assigned]
    require(a[2] and a[2] == b[2] and a[1] == b[1] == "0", "different station")
    return base


def timing(u):
    # In this capture, every SCHEDULED assignment has a delay, never an absolute
    # event time. Every NO_DATA assignment has neither arrival nor departure.
    if u.stop_status == 2:
        require(not (u.arrival or u.departure), "event on NO_DATA in this sample")
        return "N"
    require(u.stop_status == 0 and (u.arrival or u.departure) and u.has_delay and
            not u.has_time, "unexpected event encoding")
    return "D"


def eurostar(src, report):
    s = schedule(E / "eurostar.zip", src["eurostar"]["static"]["sha256"], report)
    counts = Counter()
    observations = defaultdict(dict)
    assigned = set()
    for slot, updates in bulletins(src, "eurostar"):
        for trip in updates:
            counts["trip_updates"] += 1
            for u in trip:
                counts["stop_updates"] += 1
                if not u.assigned:
                    if u.direct in s["warned"]:
                        counts["direct_warning_references"] += 1
                    continue
                counts["all_assignment_rows"] += 1
                assigned.add(u.assigned)
                require(u.trip not in s["bad"], "assigned trip with a time error")
                if u.assigned not in s["warned"]:
                    continue
                counts["warning_assignment_rows"] += 1
                require(u.trip_status in (0, 3), "unexpected trip relationship")
                if u.trip_status == 3:
                    counts["canceled_rows"] += 1
                    continue
                base = checked_base(u, s)
                require(base in s["narrow"][u.assigned], "assignment base is not an uncoded sibling")
                key = (u.trip, u.day, u.sequence)
                require(slot not in observations[key], "two assignments at a position in one bulletin")
                label = timing(u)
                observations[key][slot] = (u.assigned, label)
                counts["accepted_rows"] += 1
                counts["no_data_rows" if label == "N" else "delay_rows"] += 1

    events, changed = [], []
    targets, delayed = set(), set()
    for key, timeline in sorted(observations.items()):
        trip, day, seq = key
        base, row = s["calls"][trip, seq]
        ids = {value[0] for value in timeline.values()}
        targets.update(ids)
        if any(label == "D" for _, label in timeline.values()):
            counts["positions_with_delay"] += 1
        else:
            counts["positions_only_no_data"] += 1
        for i in sorted(ids):
            slots = {k: label for k, (target, label) in timeline.items() if target == i}
            n = Counter(slots.values())
            if n["D"]:
                delayed.add(i)
            else:
                counts["keys_only_no_data"] += 1
            events.append([trip, day, seq, base, row, i, s["warned"][i], n["N"], n["D"],
                           "".join(slots.get(j, ".") for j in range(47))])
        if len(ids) > 1:
            counts["changed_positions"] += 1
            require(set(timeline) == set(range(47)), "gap at a changed position")
            changes = [j for j in range(1, 47) if timeline[j][0] != timeline[j-1][0]]
            require(len(changes) == 1, "expected a single observed switch")
            j = changes[0]
            first, second = timeline[j-1], timeline[j]
            require(first[1] == "N", "expected NO_DATA on the earlier side")
            if all(label == "N" for _, label in timeline.values()):
                counts["changes_only_no_data"] += 1
            times = src["eurostar"]["snapshots"]
            changed.append([trip, day, seq, first[0], second[0], first[1], second[1],
                            times[j-1]["header"], times[j]["header"]])
    counts.update(warnings=len(s["warned"]), broad=len(s["broad"]), narrow=len(s["narrow"]),
                  all_assignment_ids=len(assigned), positions=len(observations),
                  distinct_trips=len({key[0] for key in observations}), assignment_keys=len(events),
                  static_trips_with_time_errors=len(s["bad"]))
    return dict(totals=dict(counts), platform_ids=sorted(targets),
                only_no_data_platform_ids=sorted(targets-delayed)), events, changed


def mbta(src, report, path=None):
    data = lzma.decompress((E/"mbta-index.json.xz").read_bytes())
    if path:
        fresh = build(path, src["mbta"]["static"]["sha256"])
        require(encode(fresh) == data, "MBTA projection differs from the archive")
    index = json.loads(data)
    st, routes = index["stops"], index["routes"]
    warned = warning_rows(report)
    broad, narrow = policies({i: s[:4] for i, s in st.items()},
                             {i for i, s in st.items() if s[6]}, warned)
    output = {}
    for name, rule in [("broad", broad), ("narrow", narrow)]:
        fare, vehicle, only_replacement, filtered_cross = [], [], [], []
        left = 0
        for i, peers in rule.items():
            rids = {r for j in peers for r in st[j][6]}
            modes = {routes[r][0] for r in rids}
            if st[i][5] == ["2"] and "2" not in modes:
                fare.append(i)
            if st[i][4] == "2" and "2" not in modes:
                vehicle.append(i)
            if all(routes[r][1] for r in rids):
                only_replacement.append(i)
            everyday = {routes[r][0] for j in peers for r, (_, active) in st[j][6].items()
                        if active and not routes[r][1]}
            left += bool(everyday)
            if everyday and st[i][5] == ["2"] and "2" not in everyday:
                filtered_cross.append(i)
        require(fare == vehicle, "rail diagnostics disagree")
        output[name] = dict(suppressed=len(rule), inferred_rail_other_modes=fare,
                            only_replacement=only_replacement, filtered_count=left,
                            filtered_inferred_rail_other_modes=filtered_cross)
    for i in ("ER-0115-01", "ER-0115-02"):
        require(broad[i] == narrow[i] == {"14748"}, "Lynn support differs")
    bus = st["14748"][6]
    require({routes[r][0] for r in bus} == {"3"}, "expected bus-only support")
    output["lynn_active_ordinary_bus_routes"] = sum(
        1 for r, (_, active) in bus.items() if active and not routes[r][1])
    counts = Counter()
    direct = Counter()
    for _, updates in bulletins(src, "mbta"):
        for trip in updates:
            counts["trip_updates"] += 1
            for u in trip:
                counts["stop_updates"] += 1
                counts["all_assignment_rows"] += int(bool(u.assigned))
                if not u.assigned and u.direct in warned:
                    direct[u.direct] += 1
    output.update(warnings=len(warned), direct_raw_rows=dict(direct), **counts)
    return output


def csv_text(header, data):
    stream = io.StringIO(newline="")
    w = csv.writer(stream, lineterminator="\n")
    w.writerow(header.split())
    w.writerows(data)
    return stream.getvalue()


def calculate(mbta_zip=None):
    src, v = read("sources.json"), read("validator.json")
    eu, events, changes = eurostar(src, v["eurostar"])
    ma = mbta(src, v["mbta"], mbta_zip)
    fixture = schedule(E/"fixture_cross_mode_2262.zip", src["fixture_sha256"], v["fixture"])
    expect = {f"RAIL_TRK_{n}": {"BUS_UNCODED"} for n in (1, 2)}
    require(fixture["broad"] == fixture["narrow"] == expect, "fixture suppression")
    require(fixture["types"] == {"R_BUS": "3"}, "fixture route type")
    result = dict(eurostar=eu, mbta=ma, fixture=sorted(fixture["warned"]))
    calls = csv_text("trip_id start_date sequence scheduled_stop stop_times_row assigned_stop_id "
                     "stops_row no_data_rows delay_rows samples", events)
    switches = csv_text("trip_id start_date sequence earlier later earlier_kind later_kind "
                        "last_earlier_header_utc first_later_header_utc", changes)
    return result, calls, switches


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--mbta-zip", type=Path, help="also rebuild the index from the pinned MassDOT archive")
    opts = args.parse_args()
    result, calls, switches = calculate(opts.mbta_zip)
    require(result == read("expected.json"), "count mismatch")
    require(calls.encode() == (E/"assignments.csv").read_bytes(), "assignment ledger mismatch")
    require(switches.encode() == (E/"changes.csv").read_bytes(), "change ledger mismatch")
    t = result["eurostar"]["totals"]
    print(f'Eurostar: {t["positions"]} scheduled positions, {t["positions_only_no_data"]} only NO_DATA')
    print(f'{t["changed_positions"]} positions changed platform ID, {t["changes_only_no_data"]} only NO_DATA')
    print("MBTA explicit assignment rows:", result["mbta"]["all_assignment_rows"])
    print("PASS. Matched both ledgers, 94 bulletins, three warning sets and both sibling rules.")


if __name__ == "__main__":
    main()
