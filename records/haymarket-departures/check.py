"""Compare earliest scheduled Orange departures under two transfer-time rules."""

import argparse
from bisect import bisect_left
from collections import Counter
import csv
from datetime import datetime
from hashlib import sha256
from pathlib import Path
import runpy
import sqlite3
from statistics import median

ROOT = Path(__file__).resolve().parent
extract = runpy.run_path(str(ROOT / "extract.py"))
notice = runpy.run_path(str(ROOT / "notice.py"))
check = extract["require"]
table = extract["csv_bytes"]
SOURCE = ROOT / "evidence"
HEAD = "window buffer_s arrival_record arrival_trip route from_stop arrives listed_gap_s detour_gap_s listed_record listed_trip listed_departs detour_record detour_trip detour_departs shift_s result"
SUMMARY = "window buffer_s incoming_calls with_listed_option unchanged later no_replacement displaced_departures median_shift_s count_240s count_300s count_360s count_420s"
PINS = {
    "calls.csv": "dafe5a2f07d5d83dabefa660f1f5a86193d4a0ed054c59f0a75611a779067b20",
    "transfers.csv": "9a03fdc56497a9560454847de9a432679dc94af4278d849ac6edf1a24ce43daa",
    "elevator-matrix.csv": "7eeee948c5da7f00ad5a36622af53d4f4f04dd8eb5b2eba078703677156fd032",
}


def files():
    data = []
    for name, pin in PINS.items():
        f = SOURCE / name
        check(sha256(f.read_bytes()).hexdigest() == pin, "digest differs " + name)
        with f.open(encoding="utf-8", newline="") as fp:
            data.append(list(csv.DictReader(fp, strict=True)))
    return data


def clock(t):
    h, m, s = map(int, t.split(":"))
    check(
        0 <= h < 48 and 0 <= m < 60 and 0 <= s < 60 and t == f"{h:02}:{m:02}:{s:02}",
        "GTFS clock",
    )
    return 3600 * h + 60 * m + s


def first(departures, arrive, threshold, last):
    """The train exactly on either boundary is eligible."""
    i = bisect_left(departures, arrive + threshold)
    if i == len(departures) or departures[i] > min(last, arrive + 1800):
        return None
    return departures[i]


def choose(calls, transfers, lifts, cutoff):
    check(
        len(calls)
        == len({r["record"] for r in calls})
        == len({r["trip_id"] for r in calls})
        == 812,
        "calls",
    )
    check(
        all(
            r["pickup_type"] == r["drop_off_type"] == r["timepoint"] == "0"
            for r in calls
        ),
        "board/alight and estimated clocks",
    )
    check(
        len(transfers) == 4
        and all(
            int(r["min_walk_time"]) + int(r["suggested_buffer_time"])
            == int(r["min_transfer_time"])
            for r in transfers
        ),
        "general minimum",
    )
    rules = {r["from_stop_id"]: r for r in transfers if r["to_stop_id"] == "70024"}
    costs = {
        r["from_stop_id"]: int(r["elevator_seconds"])
        for r in lifts
        if r["to_stop_id"] == "70024" and r["closed_elevators"] == "905"
    }
    check(
        set(rules) == set(costs) == {"70203", "70204"} and set(costs.values()) == {230},
        "closure matrix",
    )
    for r in rules.values():
        check(
            (
                r["min_transfer_time"],
                r["min_wheelchair_time"],
                r["suggested_buffer_time"],
            )
            == ("134", "167", "90"),
            "transfer times",
        )
    incoming = [
        r
        for r in calls
        if r["route_id"] in notice["ROUTES"] - {"Orange"} and r["stop_id"] in rules
    ]
    leaving = [
        r for r in calls if r["route_id"] == "Orange" and r["stop_id"] == "70024"
    ]
    rows = {clock(r["departure_time"]): r for r in leaving}
    check(
        len(rows) == len(leaving) == 227 and len(incoming) == 581,
        "departure uniqueness or arrivals",
    )
    times = sorted(rows)
    results = {}
    for name, last in (("through-bulletin", cutoff), ("service-day", 172799)):
        for buffered in (False, True):
            for a in sorted(incoming, key=lambda r: (r["arrival_time"], r["trip_id"])):
                t = clock(a["arrival_time"])
                if t > last:
                    continue
                r = rules[a["stop_id"]]
                extra = int(r["suggested_buffer_time"]) if buffered else 0
                limits = [
                    max(int(r["min_transfer_time"]), floor + extra)
                    for floor in (int(r["min_wheelchair_time"]), costs[a["stop_id"]])
                ]
                before, after = [first(times, t, minimum, last) for minimum in limits]
                results[name, extra, a["record"]] = (before, after)
    return results, rows


def sql(calls, transfers, lifts):
    """SQLite enumerates the feasible pairs using the original clock strings."""
    db = sqlite3.connect(":memory:")
    try:
        for name, cols, data in [
            (
                "calls",
                "record trip_id route_id stop_id arrival_time departure_time drop_off_type pickup_type",
                calls,
            ),
            (
                "transfers",
                "from_stop_id to_stop_id min_transfer_time min_wheelchair_time",
                transfers,
            ),
            (
                "lifts",
                "from_stop_id to_stop_id closed_elevators elevator_seconds",
                lifts,
            ),
        ]:
            names = cols.split()
            db.execute(
                "CREATE TABLE "
                + name
                + " ("
                + ",".join(c + " TEXT" for c in names)
                + ")"
            )
            db.executemany(
                "INSERT INTO "
                + name
                + " VALUES ("
                + ",".join("?" for _ in names)
                + ")",
                ([r[c] for c in names] for r in data),
            )
        rows = list(db.execute((ROOT / "earliest.sql").read_text()))
        result = {(w, b, i): (p, q) for w, b, i, p, q in rows}
        check(len(result) == len(rows), "duplicate SQL row")
        return result
    finally:
        db.close()


def report(results, rows, calls):
    incoming = {r["record"]: r for r in calls}
    detail = []
    counts = {}
    old = {}
    histogram = {}
    for (window, extra, record), (before, after) in results.items():
        key = window, extra
        count = counts.setdefault(key, Counter())
        departures = old.setdefault(key, set())
        shifts = histogram.setdefault(key, [])
        a = incoming[record]

        def departure(s):
            if s is None:
                return ["", "", ""]
            r = rows[s]
            return [r["record"], r["trip_id"], r["departure_time"]]

        t = clock(a["arrival_time"])
        check(before is not None or after is None, "stricter rule added a train")
        if before is None:
            kind = "no_listed_option"
        elif before == after:
            kind = "unchanged"
        elif after is None:
            kind = "no_replacement"
        else:
            check(after > before, "stricter rule advanced the departure")
            kind = "later"
            shifts.append(after - before)
        if kind in {"later", "no_replacement"}:
            departures.add(before)
        count[kind] += 1
        detail.append(
            [
                window,
                extra,
                record,
                a["trip_id"],
                a["route_id"],
                a["stop_id"],
                a["arrival_time"],
                "" if before is None else before - t,
                "" if after is None else after - t,
                *departure(before),
                *departure(after),
                "" if after is None else after - before,
                kind,
            ]
        )
    summary = []
    for key, c in counts.items():
        shifts = histogram[key]
        n = sum(c.values())
        check(set(shifts) <= {240, 300, 360, 420}, "unexpected departure shift")
        summary.append(
            [
                *key,
                n,
                n - c["no_listed_option"],
                c["unchanged"],
                c["later"],
                c["no_replacement"],
                len(old[key]),
                int(median(shifts)),
                *[shifts.count(k) for k in (240, 300, 360, 420)],
            ]
        )
    return summary, detail


def compute():
    _, times = notice["read"]()
    cutoff = times[0] - int(datetime(2026, 12, 28, tzinfo=notice["EST"]).timestamp())
    calls, transfers, lifts = files()
    results, rows = choose(calls, transfers, lifts, cutoff)
    reference = sql(calls, transfers, lifts)
    check(results == reference, "SQL and binary search disagree")
    return report(results, rows, calls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="Rebuild the published CSVs"
    )
    parser.add_argument(
        "--export", type=Path, help="Save all comparison rows to a new file"
    )
    args = parser.parse_args()
    summary, detail = compute()
    changed = [r for r in detail if r[0] == "through-bulletin" and r[-1] == "later"]
    for filename, blob in [
        ("summary.csv", table(SUMMARY, summary)),
        ("changes.csv", table(HEAD, changed)),
    ]:
        f = ROOT / filename
        if args.write:
            f.write_bytes(blob)
        check(f.read_bytes() == blob, "saved result differs " + filename)
    if args.export:
        with args.export.open("xb") as f:
            f.write(table(HEAD, detail))
    print("Data provided by MassDOT. Schedule comparison only.")
    print("SQL and binary search agree on", len(detail), "arrival comparisons.")
    for w, b, _, base, _, later, lost, _, mid, *_ in summary:
        print(
            w,
            str(b) + "s buffer,",
            base,
            "eligible,",
            later,
            "later,",
            lost,
            "without replacement, median shift",
            mid,
            "seconds.",
        )


if __name__ == "__main__":
    main()
