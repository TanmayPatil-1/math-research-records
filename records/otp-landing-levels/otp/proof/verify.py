"""Cross-check route traces and level handling directly against the CSV source records."""

from math import atan2, cos, hypot, radians, sin
from collections import defaultdict
from fractions import Fraction as Q
from heapq import heappop, heappush
from zipfile import ZipFile

from prepare import check, dump, read


def indexed(rows, fields):
    table = {}
    for r in rows:
        key = tuple(r[k] for k in fields)
        check(key not in table, "duplicate key " + str(key))
        table[key] = r
    return table


def semantics(row, stops, levels, phase):
    def level(key):
        s = stops[key,]
        return Q(levels[s["level_id"],]["level_index"]) if s["level_id"] else None

    def regular(u):
        return stops[u,]["location_type"] in ("0", "")

    def visible(u):
        return level(u) if phase != "before" or regular(u) else None

    u, v = row["origin"], row["destination"]
    a, b = visible(u), visible(v)
    known = a is not None and b is not None and a != b
    priced = phase == "experimental" or (regular(u) and regular(v))
    height = abs(a - b) if priced and known else Q(1)
    direction = ("UP" if a < b else "DOWN") if known else "UNKNOWN"
    check(row["vertical_direction"] == direction, "step direction " + row["pathway_id"])
    seconds = int(row["explicit_seconds"]) or int(height * 20)
    check(int(row["observed_ms"]) == 1000 * (90 + seconds), "per-hop traversal")
    for endpoint, column in ((u, "from_name"), (v, "to_name")):
        index = visible(endpoint)
        expected = ""
        if index is not None:
            level_id = stops[endpoint,]["level_id"]
            expected = levels[level_id,]["level_name"] or str(float(index))
        check(
            row[column] == expected,
            "instruction name "
            + row["pathway_id"]
            + " "
            + str((row[column], expected)),
        )
    for f, n in (
        ("input_from", level(u)),
        ("input_to", level(v)),
        ("board", a),
        ("alight", b),
        ("levels", height),
    ):
        check(
            (Q(row[f]) if row[f] else None) == n,
            "level mismatch " + f + " " + row["pathway_id"],
        )


def network(path):
    with ZipFile(path) as z:
        stops = indexed(read(z.read("stops.txt")), ("stop_id",))
        levels = indexed(read(z.read("levels.txt")), ("level_id",))
        links = {}
        lift = set()
        for r in read(z.read("pathways.txt")):
            u, v = r["from_stop_id"], r["to_stop_id"]
            check(
                r["is_bidirectional"] in ("0", "1") and (u,) in stops and (v,) in stops,
                "endpoints",
            )
            if r["pathway_mode"] == "7":
                check(r["is_bidirectional"] == "0", "exit direction")
            for a, b in [(u, v), (v, u)] if r["is_bidirectional"] == "1" else [(u, v)]:
                key = r["pathway_id"], a, b
                check(key not in links, "duplicate directed row")
                links[key] = r
                if r["pathway_mode"] == "5":
                    lift.add(key)
    return stops, levels, links, lift


def coordinates(stops, key):
    row = stops[key,]
    if not row["stop_lat"] and not row["stop_lon"]:
        row = stops[row["parent_station"],]
    return radians(float(row["stop_lat"])), radians(float(row["stop_lon"]))


def metres(stops, a, b):
    p, x = coordinates(stops, a)
    q, y = coordinates(stops, b)
    angle = y - x
    east = cos(q) * sin(angle)
    north = cos(p) * sin(q) - sin(p) * cos(q) * cos(angle)
    radial = sin(p) * sin(q) + cos(p) * cos(q) * cos(angle)
    return 6371010 * atan2(hypot(east, north), radial)


def graph(stops, links, hops, policy, speed=1.33):
    """Rebuild directed costs from GTFS input for these station-only wheelchair searches."""
    edges = {}
    out = defaultdict(list)
    check(policy in ("stepFree", "outage905", "none"), "query filter")
    for key, row in links.items():
        pathway, u, v = key
        mode = row["pathway_mode"]
        if mode == "4" or (policy != "none" and mode == "2"):
            continue
        if policy == "outage905" and row.get("facility_id") == "905":
            continue
        seconds = int(row["traversal_time"] or 0)
        if mode == "5":
            duration = seconds or int(Q(hops[key]["levels"]) * 20)
            elapsed = 1000 * (90 + duration)
            cost = 2 * elapsed + 16000
        else:
            check(
                mode in ("1", "2", "6", "7")
                and abs(Q(row.get("max_slope") or 0)) <= Q("0.083"),
                "unsupported walking cost " + pathway,
            )
            stairs = abs(int(row.get("stair_count") or 0))
            if seconds:
                elapsed = 1000 * seconds
            else:
                length = float(row.get("length") or 0) or metres(stops, u, v)
                elapsed = int(1000 * (length or 0.4 * stairs) / speed)
            reluctance = 2 * (25 if mode == "2" else 1) * (100 if stairs else 1)
            cost = reluctance * elapsed if elapsed else 1000
        edges[key] = elapsed, cost
        out[u].append((v, cost))
    return edges, out


def minimum_cost(source, target, adjacency):
    costs = {source: 0}
    pending = [(0, source)]
    while pending:
        cost, vertex = heappop(pending)
        if cost != costs[vertex]:
            continue
        if vertex == target:
            return cost
        for neighbor, weight in adjacency[vertex]:
            candidate = cost + weight
            if neighbor not in costs or candidate < costs[neighbor]:
                costs[neighbor] = candidate
                heappush(pending, (candidate, neighbor))
    return None


def check_route(row, metrics, edges, adjacency, lifts):
    start, end = row["origin"], row["destination"]
    best = minimum_cost(start, end, adjacency)
    if row["routes"] == "0":
        check(
            best is None
            and not any(row[k] for k in ("elapsed_ms", "links", "vertices"))
            and not metrics["weight"]
            and not metrics["elevators"],
            "false disconnection",
        )
        return
    vertices = row["vertices"].split("|")
    paths = row["links"].split("|")
    check(
        row["routes"] == "1"
        and len(vertices) == len(paths) + 1
        and (vertices[0], vertices[-1]) == (start, end),
        "route shape",
    )
    elapsed = cost = 0
    directions = []
    for key in zip(paths, vertices[:-1], vertices[1:], strict=True):
        check(key in edges, "missing or reversed link " + str(key))
        duration, weight = edges[key]
        elapsed += duration
        cost += weight
        if key in lifts:
            directions.append(lifts[key]["vertical_direction"])
    check(
        elapsed == int(row["elapsed_ms"])
        and best == cost == Q(metrics["weight"]) * 1000
        and metrics["elevators"] == "|".join(directions),
        "route time, cost or instructions "
        + str((start, end, elapsed, best, cost, metrics)),
    )



def check_api(path, hops, routes):
    """Rebuild the exact nullable ElevatorUse fields for direct and routed walk steps."""
    expected = {}

    def add(key, movement):
        check(key not in expected, "duplicate instruction " + str(key))
        expected[key] = (
            "ElevatorUse",
            movement["vertical_direction"],
            movement["board"],
            movement["from_name"],
            movement["alight"],
            movement["to_name"],
        )

    for (case, link, a, b), row in hops.items():
        add((case, "hop", a, b, link, "", "0"), row)
    for (case, a, b, tag), row in routes.items():
        if row["routes"] == "0":
            continue
        steps = row["links"].split("|")
        points = row["vertices"].split("|")
        n = 0
        for link, u, v in zip(steps, points[:-1], points[1:], strict=True):
            movement = hops.get((case, link, u, v))
            if movement is not None:
                add((case, "route", a, b, "", tag, str(n)), movement)
                n += 1
    keys = ("case_id", "source", "origin", "destination", "pathway_id", "filter", "position")
    values = ("feature", "vertical_direction", "from_level", "from_name", "to_level", "to_name")
    actual = indexed(read(path.read_bytes()), keys)
    check(set(actual) == set(expected), "GraphQL coverage")
    for key, row in actual.items():
        check(tuple(row[k] for k in values) == expected[key], "GraphQL mismatch " + str(key))


def traces(inputs, folder, speed=1.33):
    cases = (inputs / "cases.txt").read_text().splitlines()
    stages = ("before", "after", "experimental")
    hops = {}
    routes = {}
    metrics = {}
    for phase in stages:
        hops[phase] = indexed(
            read((folder / (phase + "_hops.csv")).read_bytes()),
            ("case_id", "pathway_id", "origin", "destination"),
        )
        routes[phase] = indexed(
            read((folder / (phase + "_routes.csv")).read_bytes()),
            ("case_id", "origin", "destination", "filter"),
        )
        metrics[phase] = indexed(
            read((folder / (phase + "_costs.csv")).read_bytes()),
            ("case_id", "origin", "destination", "filter"),
        )
        check(set(routes[phase]) == set(metrics[phase]), "weight and route keys")
        check_api(folder / (phase + "_api.csv"), hops[phase], routes[phase])
        check(
            {k[0] for k in hops[phase]} == set(cases) == {k[0] for k in routes[phase]},
            "dataset identity",
        )
    summaries = []
    query_summary = []
    changes = []
    for case in cases:
        stops, levels, links, lifts = network(inputs / (case + ".zip"))
        queries = {
            tuple(line.split(","))
            for line in (inputs / (case + ".txt")).read_text().splitlines()
        }
        policies = sorted({p[2] for p in queries})
        by_stage = {}
        for phase in stages:
            records = {k[1:]: r for k, r in hops[phase].items() if k[0] == case}
            check(
                set(records) == lifts
                and queries == {k[1:] for k in routes[phase] if k[0] == case},
                "coverage " + case,
            )
            by_stage[phase] = records
            for k, row in records.items():
                semantics(row, stops, levels, phase)
                check(
                    int(row["explicit_seconds"]) == int(links[k]["traversal_time"] or 0),
                    "time override",
                )
            for policy in policies:
                edges, adjacency = graph(stops, links, records, policy, speed)
                for a, b, tag in sorted(queries):
                    if tag == policy:
                        key = case, a, b, tag
                        check_route(
                            routes[phase][key], metrics[phase][key], edges, adjacency, records
                        )
        before, after, experimental = [by_stage[p] for p in stages]

        def labels(rows):
            return sum(bool(row[k]) for row in rows.values() for k in ("board", "alight"))

        def known(rows):
            return sum(r["vertical_direction"] != "UNKNOWN" for r in rows.values())

        def changed(rows, field):
            return sum(before[k][field] != rows[k][field] for k in lifts)

        for key in lifts:
            original = before[key]
            for name in original:
                unchanged = (
                    original if name in ("levels", "observed_ms") else experimental[key]
                )
                check(after[key][name] == unchanged[name], "inconsistent change " + str(key))
        summaries.append(
            dict(
                case_id=case,
                directions=len(lifts),
                without_time=sum(not links[k]["traversal_time"] for k in lifts),
                labels_before=labels(before),
                labels_after=labels(after),
                known_before=known(before),
                known_after=known(after),
                up_after=sum(r["vertical_direction"] == "UP" for r in after.values()),
                down_after=sum(r["vertical_direction"] == "DOWN" for r in after.values()),
                changed_hop_counts=changed(after, "levels"),
                changed_hop_times=changed(after, "observed_ms"),
                experimental_changed_counts=changed(experimental, "levels"),
                experimental_changed_times=changed(experimental, "observed_ms"),
            )
        )
        for policy in policies:
            total = reachable = annotations = estimated = switches = changed_weight = 0
            times = paths = costs = 0
            for a, b, tag in sorted(queries):
                if tag != policy:
                    continue
                key = case, a, b, tag
                old, fixed, trial = [routes[p][key] for p in stages]
                old_cost, new_cost, trial_cost = [metrics[p][key] for p in stages]
                check(
                    old == fixed and old_cost["weight"] == new_cost["weight"],
                    "proposed patch changed a path, duration or cost " + str(key),
                )
                check(old["routes"] == trial["routes"], "experiment changed reachability")
                total += 1
                reachable += int(old["routes"])
                times += old["elapsed_ms"] != fixed["elapsed_ms"]
                paths += old["links"] != fixed["links"]
                costs += old_cost["weight"] != new_cost["weight"]
                annotations += old_cost["elevators"] != new_cost["elevators"]
                estimated += old["elapsed_ms"] != trial["elapsed_ms"]
                switches += old["links"] != trial["links"]
                changed_weight += old_cost["weight"] != trial_cost["weight"]
                if old != trial or old_cost["weight"] != trial_cost["weight"]:
                    parent = stops[a,]["parent_station"]
                    changes.append(
                        dict(
                            case_id=case,
                            filter=policy,
                            station=stops[parent,]["stop_name"] if (parent,) in stops else "",
                            origin=a,
                            destination=b,
                            before_ms=old["elapsed_ms"],
                            after_ms=fixed["elapsed_ms"],
                            experimental_ms=trial["elapsed_ms"],
                            experimental_delta_ms=int(trial["elapsed_ms"]) - int(old["elapsed_ms"]),
                            before_links=old["links"],
                            after_links=fixed["links"],
                            experimental_links=trial["links"],
                            before_cost=old_cost["weight"],
                            after_cost=new_cost["weight"],
                            experimental_cost=trial_cost["weight"],
                        )
                    )
            query_summary.append(
                dict(
                    case_id=case,
                    filter=policy,
                    queries=total,
                    reachable=reachable,
                    directions_updated=annotations,
                    changed_times=times,
                    changed_paths=paths,
                    changed_costs=costs,
                    experimental_changed_times=estimated,
                    experimental_changed_paths=switches,
                    experimental_changed_costs=changed_weight,
                )
            )
    return {
        "elevators.csv": dump(summaries),
        "queries.csv": dump(query_summary),
        "changes.csv": dump(changes),
    }


def field_summary(folder, tables):
    """Separate unmodified agency movements from sensitivity tests and counterfactuals."""
    cases = ("stationMBTA", "stationVBB", "stationEdmonton")
    lifts = indexed(read(tables["elevators.csv"]), ("case_id",))
    queries = list(read(tables["queries.csv"]))
    steps = {
        stage: [
            row for row in read((folder / (stage + "_api.csv")).read_bytes())
            if row["source"] == "route"
        ]
        for stage in ("before", "after")
    }
    rows = []
    for key in cases:
        movements = lifts[key,]
        searches = [r for r in queries if r["case_id"] == key]
        original, proposed = [
            [r for r in steps[stage] if r["case_id"] == key]
            for stage in ("before", "after")
        ]
        check(len(original) == len(proposed), "field route instruction count")

        def total(name):
            return sum(int(r[name]) for r in searches)

        rows.append(
            dict(
                case_id=key,
                movements=int(movements["directions"]),
                untimed=int(movements["without_time"]),
                available_labels_before=int(movements["labels_before"]),
                available_labels_after=int(movements["labels_after"]),
                known_directions_before=int(movements["known_before"]),
                known_directions_after=int(movements["known_after"]),
                up=int(movements["up_after"]),
                down=int(movements["down_after"]),
                unknown=int(movements["directions"]) - int(movements["known_after"]),
                changed_traversal_times=int(movements["changed_hop_times"]),
                requests=total("queries"),
                reached=total("reachable"),
                requests_with_updated_directions=total("directions_updated"),
                routed_elevator_uses=len(original),
                routed_known_before=sum(r["vertical_direction"] != "UNKNOWN" for r in original),
                routed_known_after=sum(r["vertical_direction"] != "UNKNOWN" for r in proposed),
                changed_paths=total("changed_paths"),
                changed_times=total("changed_times"),
                changed_costs=total("changed_costs"),
            )
        )
    totals = {k: sum(row[k] for row in rows) for k in rows[0] if k != "case_id"}
    rows.append(dict(case_id="total", **totals))
    return dump(rows)


def profile_summary(folder):
    """Hold the build and query fixed while switching the request constructor."""
    keys = ("case_id", "origin", "destination", "filter")
    summary = []
    for stage in ("before", "after", "experimental"):
        def load(path):
            rows = indexed(read((path / (stage + "_routes.csv")).read_bytes()), keys)
            costs = indexed(read((path / (stage + "_costs.csv")).read_bytes()), keys)
            check(rows.keys() == costs.keys(), "profile route coverage")
            return {k: row | costs[k] for k, row in rows.items()}

        direct = load(folder)
        mapped = load(folder / "mapped")
        check(direct.keys() == mapped.keys(), "request profiles cover different queries")
        groups = defaultdict(list)
        for key in direct:
            groups[key[0], key[3]].append(key)
        for (case, policy), queries in sorted(groups.items()):
            def changes(field):
                return sum(direct[k][field] != mapped[k][field] for k in queries)

            summary.append(
                dict(
                    build=stage,
                    case_id=case,
                    filter=policy,
                    requests=len(queries),
                    changed_reachability=changes("routes"),
                    changed_links=changes("links"),
                    changed_vertices=changes("vertices"),
                    changed_times=changes("elapsed_ms"),
                    changed_costs=changes("weight"),
                    changed_elevator_sequences=changes("elevators"),
                )
            )
    return dump(summary)
