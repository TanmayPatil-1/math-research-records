"""Join saved OTP edges to GTFS and check the two interventions independently."""

import csv
import heapq
import io
import math
import re
import zipfile
from collections import Counter, defaultdict

from verify import EVIDENCE, FIX, check


def read_probe(raw, runtime):
    """Parse one dump. Each graph is freshly loaded with the selected traversal class."""
    parts = defaultdict(dict)
    rows = raw.decode().splitlines()
    check(len(rows) == (1548 if runtime == "release" else 1536), "probe inventory")
    for line in rows:
        kind, graph, *record = line.split("\t")
        check(kind in {"lift", "stair"}, "unexpected edge type")
        check(len(record) == (10 if kind == "lift" else 6), "probe columns")
        key_len = 3 if kind == "lift" else 2
        key = tuple(record[:key_len])
        bucket = parts[(kind, graph)]
        check(key not in bucket, "non-unique directed edge")
        bucket[key] = record[key_len:]
    return dict(parts)


def feeds():
    for scenario, filename in [
        ("choice", "elevator-levels.zip"),
        ("explicit", "elevator-explicit.zip"),
        ("boston", "orange.zip"),
    ]:
        with zipfile.ZipFile(FIX / filename) as z:

            def table(name):
                return csv.DictReader(io.StringIO(z.read(name + ".txt").decode(), newline=""))

            levels = {
                r["level_id"]: (float(r["level_index"]), r["level_name"])
                for r in table("levels")
            }
            stops = {r["stop_id"]: r for r in table("stops")}
            for row in table("pathways"):
                if row["pathway_mode"] != "5":
                    continue
                a, b = row["from_stop_id"], row["to_stop_id"]
                pairs = [(a, b), (b, a)] if row["is_bidirectional"] == "1" else [(a, b)]
                for start, end in pairs:
                    pair = (stops[start], stops[end])
                    types = tuple(s["location_type"] for s in pair)
                    bounds = tuple(levels[s["level_id"]] for s in pair)
                    key = row["pathway_id"], start, end
                    yield scenario, key, types, bounds, row["traversal_time"]


def check_lifts(release, signed):
    for build in ("release", "patched"):
        field = release["lift", "boston-" + build]
        for dump in (release, signed):
            for case in ("boston", "trace"):
                check(
                    field == dump["lift", case + "-" + build],
                    "lifts changed under sign labels or stair predicate",
                )

    seen = defaultdict(set)
    types_found = Counter()
    changed_levels = 0
    results = {}
    for case, key, types, (lo, hi), seconds in feeds():
        old = release["lift", case + "-release"][key]
        new = release["lift", case + "-patched"][key]
        check(old[:5] == ["1.0", "", "", "", ""], "unexpected baseline " + str(key))
        delta = abs(lo[0] - hi[0]) or 1
        check(
            new[:5] == [str(delta), str(lo[0]), lo[1], str(hi[0]), hi[1]],
            "level mismatch " + str(key),
        )
        for values in (old, new):
            ride = int(seconds) if seconds else int(20 * float(values[0]))
            check(values[5] == seconds, "changed explicit time")
            check(int(values[6]) == 1000 * (90 + ride), "board, hop and alight duration")
        check(key not in seen[case], "duplicate pathway")
        seen[case].add(key)
        results[case, key[0], key[1]] = (int(old[6]), int(new[6]))
        if case == "boston":
            check(int(seconds) > 0 and old[6] == new[6], "Boston lift time")
            types_found[types] += 1
            if old[0] != new[0]:
                check(new[0] == "0.5", "unexpected fractional gap")
                changed_levels += 1
    for case, keys in seen.items():
        for build in ("release", "patched"):
            check(keys == set(release["lift", case + "-" + build]), "lift inventory")
    check(
        {k: len(v) for k, v in seen.items()} == {"boston": 128, "explicit": 2, "choice": 4},
        "directed lift counts",
    )
    check(types_found == {("3", "3"): 112, ("2", "3"): 8, ("3", "2"): 8}, "lift endpoints")
    check(changed_levels == 8, "index gaps changed")
    for origin in ("G0", "G4"):
        check(results["choice", "local", origin] == (110000, 170000), "untimed local")
        check(results["choice", "express", origin] == (135000, 135000), "express")
        check(results["explicit", "local", origin] == (163000, 163000), "timed local")
    print("PASS 128 Boston lift movements gained 256 endpoint labels, all times unchanged")
    print(
        "PASS synthetic lift totals in seconds · local 110 → 170, express 135, timed local 163"
    )


def check_stairs(release, signed, t):
    paths = {
        (r["from_stop_id"], r["to_stop_id"]): r
        for r in t["pathways"].values()
        if r["pathway_mode"] == "2"
    }
    old, new = (dump["stair", "boston-release"] for dump in (release, signed))
    check(len(paths) == 256 and set(paths) == set(old) == set(new), "stair inventory")
    for dump, target in ((release, old), (signed, new)):
        for graph in ("boston-patched", "trace-release", "trace-patched"):
            check(dump["stair", graph] == target, "stair changed on rebuild")
    down = Counter()
    for pair, source in paths.items():
        n = int(source["stair_count"])
        a, b = old[pair], new[pair]
        check(not source["length"] and not source["traversal_time"], "supplied stair time")
        check(n != 0 and a[:2] == b[:2] and int(a[0]) == n, "step count and distance")
        meters = float(a[1])
        for values, detected in [(a, n > 0), (b, True)]:
            # The release consults distance first, then detected stairs with zero distance.
            if meters > 0:
                elapsed = int(1000.0 * meters / 1.35)
            else:
                elapsed = int(400.0 * abs(n) / 1.35) if detected else 0
            check(elapsed == int(values[2]), "edge elapsed time " + source["pathway_id"])
            factor = 2 * 25 * (100 if detected else 1)
            expected = elapsed / 1000 * factor if elapsed else 1
            check(math.isclose(float(values[3]), expected, rel_tol=1e-12), "routing weight")
        if n < 0:
            down[meters == 0] += 1
            check(int(b[2]) > 0 and float(b[3]) > float(a[3]), "descending cost")
        else:
            check(a == b, "positive stair changed")
        if source["pathway_id"] in {"haecl-020", "haecl-030"}:
            check((n, meters, int(a[2]), int(b[2])) == (-19, 0, 0, 5629), "example stairs")
    check(down == {True: 48, False: 80}, "descending stair populations")
    print(
        "PASS 256 stairs · 48 descending links gained elapsed time, 80 changed weight alone"
    )


def lower_bound(t):
    """Minimize link count and descending steps independently with nonnegative costs."""
    start, target = "door-haecl-congress", "70024"
    members = {
        k
        for k, s in t["stops"].items()
        if s["parent_station"] == "place-haecl" or k == "place-haecl"
    }
    links = defaultdict(list)
    incident = 0
    for r in t["pathways"].values():
        a, b = r["from_stop_id"], r["to_stop_id"]
        if not {a, b} & members:
            continue
        check({a, b} <= members and r["is_bidirectional"] == "0", "station closure")
        incident += 1
        if r["pathway_mode"] == "5":
            continue
        steps = max(0, -int(r["stair_count"] or 0)) if r["pathway_mode"] == "2" else 0
        links[a].append((b, int(steps > 0), steps))
    check((len(members), incident) == (47, 179), "Haymarket station projection")

    def minimum(axis):
        queue, settled = [(0, start)], set()
        while queue:
            cost, node = heapq.heappop(queue)
            if node == target:
                return cost
            if node in settled:
                continue
            settled.add(node)
            for edge in links[node]:
                if edge[0] not in settled:
                    heapq.heappush(queue, (cost + edge[axis], edge[0]))
        raise ValueError("platform unreachable")

    check((minimum(1), minimum(2)) == (2, 36), "elevator-free lower bounds")
    node, costs = start, []
    for num in (0, 2, 4, 14, 36, 28, 84):
        row = t["pathways"][f"haecl-{num:03d}"]
        check(row["from_stop_id"] == node and row["pathway_mode"] != "5", "witness link")
        node = row["to_stop_id"]
        if row["pathway_mode"] == "2" and int(row["stair_count"]) < 0:
            costs.append(-int(row["stair_count"]))
    check(node == target and costs == [17, 19], "attaining witness")
    print(
        "PASS entrance to 70024 without elevators · minimum 2 descending links and 36 steps"
    )


def verify_graphs(dumps, t):
    settings = dict(line.split("=") for line in dumps["defaults.txt"].decode().splitlines())
    check(
        settings
        == {
            "subway_board_slack_s": "0",
            "subway_alight_slack_s": "0",
            "transfer_slack_s": "120",
            "elevator_board_slack_s": "90",
            "elevator_hop_s": "20",
            "walk_speed_mps": "1.35",
            "wheelchair_stairs_reluctance": "100.0",
            "probe_walk_speed_mps": "1.35",
            "probe_walk_reluctance": "2.0",
            "probe_inaccessible_reluctance": "25.0",
            "probe_stairs_reluctance": "100.0",
            "probe_elevator_board_slack_s": "90",
            "probe_elevator_hop_s": "20",
        },
        "OTP request defaults",
    )
    release, signed = (read_probe(dumps[tag + ".tsv"], tag) for tag in ("release", "signed"))
    check_lifts(release, signed)
    check_stairs(release, signed, t)
    lower_bound(t)
    check(
        example_edges(release, signed, t) == (EVIDENCE / "edges.csv").read_bytes(),
        "sample edges",
    )


def example_edges(release, signed, t):
    """Compact cross-check across actual lifts, synthetic lifts, and both stair cases."""
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(
        [
            "case",
            "pathway",
            "comparison",
            "stair_count",
            "distance_m",
            "lift_time_s",
            "old_gap",
            "new_gap",
            "new_from",
            "new_to",
            "old_ms",
            "new_ms",
            "old_weight",
            "new_weight",
        ]
    )
    for path_id in ("haecl-020", "haecl-030", "jaksn-008"):
        row = t["pathways"][path_id]
        key = row["from_stop_id"], row["to_stop_id"]
        a, b = (dump["stair", "boston-release"][key] for dump in (release, signed))
        writer.writerow(
            [
                "boston",
                path_id,
                "signed",
                a[0],
                a[1],
                "",
                "",
                "",
                "",
                "",
                a[2],
                b[2],
                f"{float(a[3]):.3f}",
                f"{float(b[3]):.3f}",
            ]
        )
    for case, key, _, _, _ in feeds():
        if case == "boston":
            if key[0] not in {"haecl-016", "jaksn-011", "haecl-024"}:
                continue
        elif key[1] != "G0":
            continue
        a, b = (release["lift", case + "-" + tag][key] for tag in ("release", "patched"))
        writer.writerow(
            [
                case,
                key[0],
                "patched",
                "",
                "",
                a[5],
                a[0],
                b[0],
                b[2],
                b[4],
                a[6],
                b[6],
                "",
                "",
            ]
        )
    return stream.getvalue().encode()


def build_summary(run):
    """Keep structural counts and issue totals without machine-specific log lines."""
    fields = ["V", "E", "Stops", "Patterns", "ConstrainedTransfers"]
    issues = [
        "GraphConnectivity",
        "GraphIslandBICYCLE",
        "GraphIslandCAR",
        "GraphIslandWALK",
        "IsolatedStop",
        "StopNotLinkedForTransfers",
        "NoFutureDates",
    ]
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["graph", *fields, *issues])
    logs = sorted(run.glob("*-build.log"))
    check(len(logs) == 8, "missing graph logs")
    for log in logs:
        text = log.read_text(encoding="utf-8")
        counts = {
            k: int(n.replace(",", "")) for k, n in re.findall(r"\|(\w+)\|=([\d,]+)", text)
        }
        warnings = dict(
            re.findall(r"DataImportIssueSummary\.java:\d+\)\s+-\s+(\w+)\s+(\d+)", text)
        )
        check(set(warnings) <= set(issues), "unexpected graph issue")
        writer.writerow(
            [
                log.name.removesuffix("-build.log"),
                *[counts[k] for k in fields],
                *[warnings.get(k, "0") for k in issues],
            ]
        )
    return stream.getvalue().encode()


def verify_builds(raw, live=False):
    def read(blob):
        rows = list(csv.DictReader(io.StringIO(blob.decode())))
        return {r.pop("graph"): r for r in rows}

    expected = read((EVIDENCE / "builds.csv").read_bytes())
    actual = read(raw)
    check(len(expected) == 8 and set(expected) == set(actual), "graph summary inventory")
    if live:
        for row in (*expected.values(), *actual.values()):
            row.pop("NoFutureDates")  # Varies with the machine date.
    check(expected == actual, "graph counts or connectivity warnings changed")
    for case in ("boston", "trace", "explicit", "choice"):
        check(actual[case + "-release"] == actual[case + "-patched"], "graph counts differ")
    field = actual["boston-release"]
    check(
        field["IsolatedStop"] == "94" and field["StopNotLinkedForTransfers"] == "90",
        "clipped map limitations",
    )
