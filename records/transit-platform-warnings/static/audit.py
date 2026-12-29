"""Compare two proposed filters for GTFS stop_without_stop_time.

Read-only, offline analysis of complete static MBTA schedule ZIPs. Python 3.11+.
The result describes which notices would change. It cannot measure real-time use.
"""
import argparse
import csv
from collections import defaultdict
from contextlib import contextmanager
import hashlib
from io import TextIOWrapper
import json
from pathlib import Path
from zipfile import ZipFile


def check(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


@contextmanager
def rows(archive, name, required):
    """Stream named members without extracting files or rewriting identifiers."""
    matches = [x for x in archive.infolist() if x.filename == name + ".txt"]
    check(len(matches) == 1, f"Expected one {name}.txt")
    check(matches[0].file_size <= 512 * 1024**2, f"{name}.txt too large for this study")
    with archive.open(matches[0]) as f, TextIOWrapper(f, encoding="utf-8-sig", newline="") as t:
        table = csv.reader(t, strict=True)
        fields = next(table)
        check(len(fields) == len(set(fields)) and set(required) <= set(fields),
              f"Check {name}.txt headers")
        yield fields, table


def table_by(archive, name, index, required):
    out = {}
    with rows(archive, name, [index, *required]) as (fields, data):
        for row in data:
            if not row:
                continue
            item = dict(zip(fields, row, strict=True))
            key = item[index]
            check(key and key not in out, f"Invalid {index}")
            out[key] = item
    return out


def index_feed(path):
    """Read the four tables and handle the validator's location-group exemption."""
    with ZipFile(path) as z:
        stops = table_by(z, "stops", "stop_id", ["stop_name", "parent_station",
                                               "platform_code", "vehicle_type"])
        route_types = {k: v["route_type"] for k, v in
                       table_by(z, "routes", "route_id", ["route_type"]).items()}
        modes = {}
        with rows(z, "trips", ["route_id", "trip_id"]) as (fields, data):
            ri, ti = fields.index("route_id"), fields.index("trip_id")
            mi = fields.index("trip_route_type") if "trip_route_type" in fields else None
            for row in data:
                if not row:
                    continue
                check(len(row) == len(fields), "Truncated trips row")
                route_mode = route_types[row[ri]]
                check(row[ti] and row[ti] not in modes and route_mode, "Invalid trip")
                modes[row[ti]] = (route_mode, (row[mi] if mi is not None else "") or route_mode)
        direct, groups = defaultdict(set), set()
        count = 0
        with rows(z, "stop_times", ["stop_id", "trip_id"]) as (fields, data):
            si, ti = fields.index("stop_id"), fields.index("trip_id")
            gi = fields.index("location_group_id") if "location_group_id" in fields else None
            for row in data:
                if not row:
                    continue
                check(len(row) == len(fields), "Truncated stop_times row")
                count += 1
                if row[si]:
                    check(row[si] in stops, "Missing scheduled stop")
                    direct[row[si]].add(modes[row[ti]])
                if gi is not None and row[gi]:
                    groups.add(row[gi])
        indirect = set()
        if groups:
            with rows(z, "location_group_stops", ["location_group_id", "stop_id"]) as (fields, data):
                for row in data:
                    if not row:
                        continue
                    item = dict(zip(fields, row, strict=True))
                    if item["location_group_id"] in groups:
                        indirect.add(item["stop_id"])
        with rows(z, "feed_info", ["feed_version"]) as (fields, data):
            info = dict(zip(fields, next(data), strict=True))
    return stops, dict(direct), indirect, count, info


def compare(stops, direct, indirect):
    """Only direct stop_times links can serve as a scheduled sibling here."""
    eligible = {key for key, row in stops.items() if row.get("location_type", "") in ("", "0")}
    baseline = eligible.difference(direct, indirect)
    scheduled = defaultdict(list)
    for key in sorted(eligible.intersection(direct)):
        parent = stops[key].get("parent_station")
        if parent:
            scheduled[parent].append(key)
    changed = []
    for key in sorted(baseline):
        row = stops[key]
        parent = row.get("parent_station")
        if not parent or not row.get("platform_code") or not scheduled.get(parent):
            continue
        check(stops[parent].get("location_type") == "1", "Expected a station parent")
        broad = scheduled[parent]
        narrow = [s for s in broad if not stops[s].get("platform_code")]
        nominal = sorted({m for s in narrow for m, _ in direct[s]})
        actual = sorted({m for s in narrow for _, m in direct[s]})
        vehicles = sorted({stops[s].get("vehicle_type", "") for s in narrow})
        mode = row.get("vehicle_type", "")
        mismatch = bool(narrow and mode and mode not in actual)
        changed.append(dict(stop=key, parent=parent, platform_code=row["platform_code"],
                            platform_mode=mode, all_scheduled=sorted(broad),
                            uncoded_scheduled=sorted(narrow), uncoded_stop_modes=vehicles,
                            uncoded_route_modes=nominal, uncoded_trip_modes=actual,
                            mode_mismatch=mismatch))
    return baseline, changed


def verify_official(folder, baseline, expected_date=None):
    system = json.loads((folder / "system_errors.json").read_text(encoding="utf-8"))
    check(system.get("notices") == [], "Validator reported system errors")
    report = json.loads((folder / "report.json").read_text(encoding="utf-8"))
    check(report["summary"]["validatorVersion"] == "9.0.1", "Unexpected validator version")
    if expected_date:
        check(report["summary"]["dateForValidation"] == expected_date, "Incorrect validation date")
    check(not any(n["severity"] == "ERROR" for n in report["notices"]), "Feed has validator errors")
    notices = [n for n in report["notices"] if n["code"] == "stop_without_stop_time"]
    check(len(notices) == 1, "Expected a single baseline warning group")
    group = notices[0]
    ids = [s["stopId"] for s in group["sampleNotices"]]
    check(len(ids) == len(set(ids)) == group["totalNotices"], "Incomplete or duplicated validator IDs")
    check(set(ids) == set(baseline), "Official and reconstructed stop IDs disagree")


def analyze(path, official=None, expected_date=None):
    stops, direct, indirect, count, info = index_feed(path)
    baseline, changed = compare(stops, direct, indirect)
    if official is not None:
        verify_official(official, baseline, expected_date)
    narrow = [item for item in changed if item["uncoded_scheduled"]]
    mismatch = [item for item in narrow if item["mode_mismatch"]]
    summary = dict(
        feed_version=info["feed_version"], start=info.get("feed_start_date"),
        end=info.get("feed_end_date"), zip_sha256=digest(path), stop_time_rows=count,
        warnings=len(baseline), official_ids_match=True if official is not None else None,
        warning_ids_sha256=hashlib.sha256("".join(s+"\n" for s in sorted(baseline)).encode()).hexdigest(),
        broad=len(changed), narrow=len(narrow), broad_only=len(changed)-len(narrow),
        broad_remaining=len(baseline)-len(changed), narrow_remaining=len(baseline)-len(narrow),
        mode_mismatch=len(mismatch), stations_with_mismatch=len({x["parent"] for x in mismatch}),
        rail_and_bus_only=sum(x["platform_mode"] == "2" and x["uncoded_trip_modes"] == ["3"]
                              for x in mismatch),
        mismatch_by_route=sum(bool(x["platform_mode"]) and x["platform_mode"] not in
                              x["uncoded_route_modes"] for x in narrow),
        mismatch_by_stop=sum(bool(x["platform_mode"]) and "" not in x["uncoded_stop_modes"]
                             and x["platform_mode"] not in x["uncoded_stop_modes"] for x in narrow))
    return dict(summary=summary, changes=changed)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("zip", type=Path)
    args.add_argument("--official", type=Path, help="Directory with v9.0.1 JSON reports")
    args.add_argument("--date", help="Require this validation date when comparing reports")
    args.add_argument("--details", action="store_true", help="Include the affected public stop IDs")
    opt = args.parse_args()
    report = analyze(opt.zip, opt.official, opt.date)
    print(json.dumps(report if opt.details else report["summary"], indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
