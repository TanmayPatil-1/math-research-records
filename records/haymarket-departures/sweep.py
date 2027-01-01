"""Verify every integer buffer from zero to two minutes for the first window."""

import argparse
from collections import Counter
from itertools import groupby
from operator import itemgetter
from pathlib import Path
import runpy
import sqlite3

ROOT = Path(__file__).resolve().parent
c = runpy.run_path(str(ROOT / "check.py"))
check, clock, first = c["check"], c["clock"], c["first"]
CUTOFF = 86371
HEAD = "first_buffer_s last_buffer_s rejected_gap_minutes eligible later no_replacement unchanged"


def records():
    c["notice"]["read"]()
    calls, transfers, lifts = c["files"]()
    # Only rows before the first bulletin header are used in this comparison.
    arrivals = sorted(
        (
            clock(r["arrival_time"]),
            r["trip_id"],
            r["route_id"],
            r["stop_id"],
            int(r["record"]),
        )
        for r in calls
        if r["route_id"] in {"Green-D", "Green-E"}
        and r["stop_id"] in {"70203", "70204"}
        and r["drop_off_type"] in {"0", ""}
        and clock(r["arrival_time"]) <= CUTOFF
    )
    departures = sorted(
        (clock(r["departure_time"]), r["trip_id"], int(r["record"]))
        for r in calls
        if r["route_id"] == "Orange"
        and r["stop_id"] == "70024"
        and r["pickup_type"] in {"0", ""}
        and clock(r["departure_time"]) <= CUTOFF
    )
    check((len(arrivals), len(departures)) == (552, 219), "window")
    check(all(row[0] % 60 == 0 for row in arrivals + departures), "whole minutes")
    check(
        min(b[0] - a[0] for a, b in zip(departures, departures[1:])) == 240,
        "minimum headway",
    )
    check(
        {r["min_wheelchair_time"] for r in transfers if r["to_stop_id"] == "70024"}
        == {"167"},
        "listed time",
    )
    check(
        {
            r["elevator_seconds"]
            for r in lifts
            if r["to_stop_id"] == "70024" and r["closed_elevators"] == "905"
        }
        == {"230"},
        "detour time",
    )
    return arrivals, departures


def enumerate_sql(arrivals, times):
    # Form candidate pairs before considering the 121 thresholds. With the
    # first bulletin cutoff already applied, an absent match remains NULL.
    db = sqlite3.connect(":memory:")
    try:
        db.executescript("""
        CREATE TABLE incoming(id INT, t INT);
        CREATE TABLE outgoing(t INT);
        CREATE TABLE buffer(b INT);
        """)
        db.executemany(
            "INSERT INTO incoming VALUES (?,?)", [(r[-1], r[0]) for r in arrivals]
        )
        db.executemany("INSERT INTO outgoing VALUES (?)", [(d,) for d in times])
        db.executemany("INSERT INTO buffer VALUES (?)", [(b,) for b in range(121)])
        db.execute("""CREATE TEMP TABLE candidate AS
            SELECT i.id, d.t, d.t-i.t AS gap FROM incoming i LEFT JOIN outgoing d
            ON d.t BETWEEN i.t+134 AND i.t+1800""")
        rows = db.execute("""SELECT b,id,
            MIN(CASE WHEN gap>=167+b THEN t END),
            MIN(CASE WHEN gap>=230+b THEN t END)
            FROM buffer CROSS JOIN candidate GROUP BY b,id""")
        return {(b, idx): (p, q) for b, idx, p, q in rows}
    finally:
        db.close()


def grid(b):
    q, r = divmod(b, 60)
    return ([q + 3] if r <= 13 else []) + ([q + 4] if r >= 11 else [])


def evaluate():
    arrivals, departures = records()
    times = [d[0] for d in departures]
    reference = enumerate_sql(arrivals, times)
    check(len(reference) == 121 * len(arrivals), "SQL coverage")
    counts = []
    for b in range(121):
        cnt = Counter()
        rejected = grid(b)
        for t, _, _, _, i in arrivals:
            p, q = first(times, t, 167 + b, CUTOFF), first(times, t, 230 + b, CUTOFF)
            check((p, q) == reference[b, i], ("SQL disagreement", b, i))
            # Direct test of the minute-grid characterization.
            hit = any(t + 60 * m in times for m in rejected)
            check(hit == (p != q), ("minute test", b, i))
            if p is not None:
                cnt["eligible"] += 1
                cnt["same" if p == q else "none" if q is None else "later"] += 1
        counts.append(
            (
                " ".join(map(str, rejected)),
                cnt["eligible"],
                cnt["later"],
                cnt["none"],
                cnt["same"],
            )
        )
    bands = []
    for values, items in groupby(enumerate(counts), key=itemgetter(1)):
        group = list(items)
        bands.append((group[0][0], group[-1][0], *values))
    return bands


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    dest = ROOT / "bands.csv"
    b = c["table"](HEAD, evaluate())
    if parser.parse_args().write:
        dest.write_bytes(b)
    check(b == dest.read_bytes(), "bands differ")
    print(
        "All 66,792 choices match SQL, binary search and the minute-grid test for changes."
    )
    print(b.decode(), end="")
