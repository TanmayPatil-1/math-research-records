"""Haymarket fixture, exact elevator-floor oracle and router output comparator."""

import argparse
from collections import Counter, defaultdict
import csv
import heapq
from io import StringIO
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parent
model = runpy.run_path(str(ROOT / "project.py"))
check = model["check"]
DEVICES = tuple(str(i) for i in range(903, 909))
PAIRS = tuple(model["ENDS"])
FILE = ROOT / "expected.csv"
HEADERS = ["closed_elevators", "from_stop_id", "to_stop_id", "elevator_seconds"]
NO_PATH = "NO_PATH"


def closures():
    for n in range(64):
        yield frozenset(d for i, d in enumerate(DEVICES) if n & (1 << i))


def formula(off):
    if "906" in off:
        return None
    if "905" not in off:
        return 110
    if not off.isdisjoint({"903", "904", "907"}):
        return None
    return 230


def prices(data, off, excluded=None):
    """Each outgoing arc retains a distinct source ID and uses its own published time."""
    table = defaultdict(list)
    for e in data["pathways"]:
        u, v = e["from_stop_id"], e["to_stop_id"]
        k = e["facility_id"]
        if k in off or excluded in (u, v):
            continue
        cost = int(e["wheelchair_traversal_time"]) if e["pathway_mode"] == "5" else 0
        table[u].append((v, cost, e["pathway_id"], k))
    return table


def shortest(table, u, v):
    """Return the minimum and one attaining sequence of directed edges."""
    q = [(0, u, ())]
    visited = set()
    while q:
        t, here, walk = heapq.heappop(q)
        if here in visited:
            continue
        if here == v:
            return t, walk
        visited.add(here)
        for there, cost, key, dev in table[here]:
            if there not in visited:
                heapq.heappush(
                    q, (t + cost, there, walk + ((key, here, there, dev, cost),))
                )
    return None, ()


def floyd(data, off):
    """Second algorithm. Read general traversal times directly from the projected links."""
    nodes = {r["stop_id"]: i for i, r in enumerate(data["stops"])}
    n = len(nodes)
    inf = float("inf")
    dist = [[inf] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0
    for row in data["pathways"]:
        source = nodes[row["from_stop_id"]]
        dest = nodes[row["to_stop_id"]]
        fid = row["facility_id"]
        if fid and fid in off:
            continue
        seconds = int(row["traversal_time"]) if fid else 0
        dist[source][dest] = min(dist[source][dest], seconds)
    for k in range(n):
        dk = dist[k]
        for di in dist:
            before = di[k]
            if before == inf:
                continue
            for j, after in enumerate(dk):
                if before + after < di[j]:
                    di[j] = before + after
    ans = {}
    for u, v in PAIRS:
        value = dist[nodes[u]][nodes[v]]
        ans[u, v] = None if value == inf else value
    return ans


def check_schedule(d):
    check(d["archive"] == model["URL"] and d["sha256"] == model["PIN"], "schedule pin")
    check(
        d["service_date"] == "20261228" and not d["calendar_dates"],
        "service date and exceptions",
    )
    times = {r["trip_id"]: r for r in d["stop_times"]}
    trips = {r["trip_id"]: r for r in d["trips"]}
    cal = {r["service_id"]: r for r in d["calendar"]}
    check(
        len(times)
        == len(d["stop_times"])
        == len(trips)
        == len(d["trips"])
        == len(cal)
        == len(d["calendar"])
        == 2,
        "two scheduled calls",
    )
    check(
        {r["trip_id"]: r["stop_id"] for r in times.values()} == model["TRIPS"],
        "platform mismatch",
    )
    for key, r in trips.items():
        c = cal[r["service_id"]]
        check(
            c["monday"] == "1"
            and c["start_date"] <= d["service_date"] <= c["end_date"],
            "service calendar",
        )
        check(
            r["wheelchair_accessible"] == "1" and times[key]["timepoint"] == "0",
            "accessibility and timepoint",
        )
    a = times["80072030"]
    b = times["79951565"]
    check((a["drop_off_type"], b["pickup_type"]) == ("0", "0"), "pickup and drop-off")
    check(
        (a["arrival_time"], b["departure_time"]) == ("06:53:00", "06:56:00"),
        "example times",
    )

    def seconds(text):
        h, m, s = map(int, text.split(":"))
        return h * 3600 + m * 60 + s

    gap = seconds(b["departure_time"]) - seconds(a["arrival_time"])
    check((a["record"], b["record"], gap) == (139269, 84751, 180), "source rows or gap")
    check(len(d["transfers"]) == 4, "four transfers")
    seen = set()
    for r in d["transfers"]:
        pair = r["from_stop_id"], r["to_stop_id"]
        check(pair in PAIRS and pair not in seen, "transfer pair")
        seen.add(pair)
        check(
            (
                r["transfer_type"],
                r["wheelchair_transfer"],
                r["from_trip_id"],
                r["to_trip_id"],
            )
            == ("2", "1", "", ""),
            "transfer type",
        )
        check(
            r["record"] == [1100, 1101, 1611, 1614][PAIRS.index(pair)],
            "transfer record",
        )
        check(
            r["suggested_buffer_time"] == "90"
            and int(r["min_wheelchair_time"]) == (212 if pair[0] == "70024" else 167),
            "thresholds",
        )
    check(167 <= gap < 230, "threshold example")


def matrix(data):
    expected = {}
    grouped = Counter()
    for off in closures():
        edges = prices(data, off)
        reference = floyd(data, off)
        grouped[formula(off)] += 1
        banned = prices(data, off, "70025")
        for u, v in PAIRS:
            t, path = shortest(edges, u, v)
            check(
                t == reference[u, v] == formula(off),
                ("algorithm mismatch", sorted(off), u, v),
            )
            if t is not None:
                ids = [dev for _, _, _, dev, _ in path if dev]
                check(
                    sum(row[4] for row in path) == t and off.isdisjoint(ids),
                    "path witness",
                )
                if t == 230:
                    check(
                        "70025" in {row[2] for row in path},
                        "missing Oak Grove platform",
                    )
            if "905" in off:
                check(shortest(banned, u, v)[0] is None, "detour avoids 70025")
            expected[off, u, v] = t
    check(
        grouped == {110: 16, 230: 2, None: 46} and len(expected) == 256,
        "scenario coverage",
    )
    return expected


def serialize(results):
    out = StringIO(newline="")
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(HEADERS)
    for (off, u, v), t in results.items():
        writer.writerow([" ".join(sorted(off)), u, v, NO_PATH if t is None else t])
    return out.getvalue().encode()


def parse_csv(raw):
    reader = csv.reader(StringIO(raw.decode("utf-8-sig"), newline=""), strict=True)
    check(next(reader, None) == HEADERS, "wrong CSV columns")
    result = {}
    for i, r in enumerate(reader, 2):
        check(len(r) == 4, f"wrong column count on line {i}")
        devices, u, v, entry = r
        d = devices.split()
        check(
            len(set(d)) == len(d) and set(d) <= set(DEVICES),
            f"unknown or repeated elevator on line {i}",
        )
        key = frozenset(d), u, v
        check(
            (u, v) in PAIRS and key not in result,
            f"unknown or duplicate transfer case on line {i}",
        )
        check(
            entry == NO_PATH
            or (entry.isascii() and entry.isdigit() and len(entry) <= 10),
            f"invalid time on line {i}",
        )
        result[key] = None if entry == NO_PATH else int(entry)
    check(len(result) == 256, f"expected all 256 cases, received {len(result)}")
    return result


def compare(observed, expected):
    check(observed.keys() == expected.keys(), "incomplete matrix")
    return [
        (sorted(k[0]), k[1], k[2], t, observed[k])
        for k, t in expected.items()
        if t != observed[k]
    ]


def verify(data):
    snapshot = runpy.run_path(str(ROOT / "snapshot.py"))
    check(
        snapshot["render"](data) == (ROOT / "proof/Snapshot.lean").read_text(),
        "Lean graph projection",
    )
    check_schedule(data)
    return matrix(data)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    options = p.add_mutually_exclusive_group()
    options.add_argument("--write", action="store_true", help="Recompute expected.csv")
    options.add_argument(
        "--compare", type=Path, help="Compare a full table from another implementation"
    )
    options.add_argument(
        "--closed", nargs="*", choices=DEVICES, help="Show routes for a closure set"
    )
    a = p.parse_args()
    d = json.loads(model["FILE"].read_bytes())
    m = verify(d)
    if a.write:
        FILE.write_bytes(serialize(m))
    check(
        FILE.read_bytes() == serialize(m) and parse_csv(FILE.read_bytes()) == m,
        "stored expected.csv differs",
    )
    print(
        "Verified 64 closure sets × 4 ordered transfers. Each transfer has 16 short, 2 detour and 46 disconnected cases."
    )
    print(
        "Service example: 180 s scheduled gap, 167 s listed minimum, 230 s elevator floor with 905 closed."
    )
    if a.compare:
        diff = compare(parse_csv(a.compare.read_bytes()), m)
        if diff:
            print(len(diff), "mismatches. The first ten follow.")
            for devices, u, v, expected, got in diff[:10]:
                print(
                    "closed",
                    devices,
                    u,
                    "to",
                    v,
                    "expected",
                    NO_PATH if expected is None else expected,
                    "got",
                    NO_PATH if got is None else got,
                )
            return 1
        print("All 256 supplied cases match.")
    if a.closed is not None:
        graph = prices(d, set(a.closed))
        for u, v in PAIRS:
            t, path = shortest(graph, u, v)
            label = " → ".join(
                f"{dev} ({cost} s)" for key, x, y, dev, cost in path if dev
            )
            print(f"{u} → {v}   " + (f"{t} s   {label}" if t is not None else NO_PATH))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, csv.Error) as e:
        print("Input check failed:", e, file=sys.stderr)
        sys.exit(2)
