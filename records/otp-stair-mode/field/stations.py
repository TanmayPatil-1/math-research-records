"""Independent directed station graph for the supplied snapshots and the signed-count probe."""

from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from decimal import Decimal
from heapq import heappop, heappush
from io import StringIO
from math import asin, cos, radians, sin, sqrt
from zipfile import ZipFile

from probe import requests
from project import check, rows


@dataclass(slots=True, frozen=True)
class Edge:
    key: str
    u: str
    v: str
    kind: int
    duration: int
    count: int
    length: float = 0.0


@dataclass(slots=True, frozen=True)
class Path:
    cost: int
    elapsed: int
    links: tuple
    vertices: tuple
    ties: int


def haversine(a, b):
    def coords(p):
        return (radians(round(float(p[k]), 7)) for k in ("stop_lat", "stop_lon"))
    x, y = coords(a)
    s, t = coords(b)
    h = sin((x-s)/2)**2 + cos(x)*cos(s)*sin((y-t)/2)**2
    return 2 * 6371010 * asin(sqrt(h))


class Graph:
    def __init__(self, source, mapped=False):
        self.mapped = mapped
        self.arcs = {}
        self.out = defaultdict(list)
        self.mode = {}

        def add(edge):
            ref = (edge.key, edge.u, edge.v)
            check(ref not in self.arcs, "duplicate directed edge")
            self.arcs[ref] = edge
            self.out[edge.u].append(edge)
            self.mode[edge.key] = edge.kind

        with ZipFile(source) as z:
            self.stops = {s["stop_id"]: s for s in rows(z, "stops")}
            levels = {r["level_id"]: r["level_index"] for r in rows(z, "levels")} if "levels.txt" in z.namelist() else {}
            for row in rows(z, "pathways"):
                pid = row["pathway_id"]
                u, v = row["from_stop_id"], row["to_stop_id"]
                check(pid not in self.mode and u != v and u in self.stops and v in self.stops, "pathway references")
                check(row["is_bidirectional"] in ("0", "1"), "pathway direction")
                check(abs(float(row.get("max_slope") or 0)) <= .083, "out-of-scope slope")
                mode = int(row["pathway_mode"])
                check(mode in (1, 2, 4, 5), "unsupported pathway mode")
                n = int(row.get("stair_count") or 0)
                ms = int(row.get("traversal_time") or 0) * 1000
                length = 0.0
                if mode == 5:
                    if not ms:
                        a, b = (float(levels[self.stops[k]["level_id"]]) for k in (u, v))
                        check(abs(a - b) == 1, "unexpected untimed elevator gap")
                        ms = 20000
                    ms += 90000
                elif mode != 4 and not ms:
                    length = float(row.get("length") or 0) or haversine(self.stops[u], self.stops[v])
                    ms = int(1000 * length / 1.33)
                add(Edge(pid, u, v, mode, ms, n, length))
                if row["is_bidirectional"] == "1":
                    add(Edge(pid, v, u, mode, ms, -n, length))
        for area, s in self.stops.items():
            if s["location_type"] == "4":
                parent = s["parent_station"]
                for u, v in [(area, parent), (parent, area)]:
                    add(Edge("parent:" + area, u, v, 0, 0, 0))

    def stair(self, path):
        return path is not None and any(self.mode[k] == 2 for k in path.links)


def cost(edge, scenario, policy, mapped=False):
    """Return micro-units of weight and milliseconds. Preserve path cost precision."""
    speed = (1.0 if policy != "walk" else 1.35) if mapped else 1.33
    ms = int(1000 * edge.length / speed) if edge.length else edge.duration
    if edge.kind == 4 or (edge.kind == 2 and policy == "omit"):
        return None
    if edge.kind == 5:
        check(policy in ("omit", "native"), "unexpected lift control")
        return 2000 * ms + 16_000_000, ms
    counted = edge.count > 0 if scenario == "positive" else edge.count != 0
    if not ms and counted:
        ms = int(1000 * 0.4 * abs(edge.count) / speed)
    if not ms:
        return 1_000_000, 0
    if policy == "walk":
        factor = 20 if counted else 10
    else:
        # OTP Units.reluctance rounds sub-three factors to one decimal with HALF_EVEN.
        reluctance = {"factor1": 10, "factor1.05": 10, "factor1.06": 11, "factor1.1": 11}.get(policy, 1000)
        stair = counted or (scenario == "mode" and edge.kind == 2)
        factor = (25 if edge.kind == 2 else 1) * (reluctance if stair else 10)
    return 200 * factor * ms, ms


class Searches:
    def __init__(self, graph, scenario, policy):
        self.graph, self.scenario, self.policy = graph, scenario, policy
        self.cache = {}

    def best(self, source, target):
        if source not in self.cache:
            best = {source: Path(0, 0, (), (source,), 1)}
            queue = [(0, source)]
            while queue:
                total, u = heappop(queue)
                p = best[u]
                if total != p.cost:
                    continue
                for edge in self.graph.out[u]:
                    result = cost(edge, self.scenario, self.policy, self.graph.mapped)
                    if result is None:
                        continue
                    add, ms = result
                    v = edge.v
                    if v in best and total + add > best[v].cost:
                        continue
                    trial = Path(total + add, p.elapsed + ms, p.links + (edge.key,), p.vertices + (v,), p.ties)
                    if v not in best or trial.cost < best[v].cost:
                        best[v] = trial
                        heappush(queue, (trial.cost, v))
                    else:
                        ties = trial.ties + best[v].ties
                        kept = min((trial, best[v]), key=lambda x: x.links)
                        best[v] = Path(kept.cost, kept.elapsed, kept.links, kept.vertices, ties)
            self.cache[source] = best
        return self.cache[source].get(target)

    def match(self, u, v, row):
        expected = self.best(u, v)
        if row is None:
            return expected
        check((row["origin"], row["destination"], row["policy"]) == (u, v, self.policy), "query order")
        if expected is None:
            check(not any(row[k] for k in ("ms", "weight", "ids", "vertices")), "unexpected route")
            return None
        verts = tuple(row["vertices"].split("|"))
        ids = tuple(row["ids"].split("|"))
        check(verts[0] == u and verts[-1] == v and len(verts) == len(ids)+1, "disconnected route")
        total = elapsed = 0
        for ref in zip(ids, verts[:-1], verts[1:], strict=True):
            check(ref in self.graph.arcs, f"unknown arc {ref}")
            values = cost(self.graph.arcs[ref], self.scenario, self.policy, self.graph.mapped)
            check(values is not None, "forbidden link")
            total += values[0]
            elapsed += values[1]
        check(total == Decimal(row["weight"]) * 1_000_000 and int(row["ms"]) == elapsed, f"sum differs {u} {v}")
        check(total == expected.cost, f"nonminimum Java path {u} {v}, {total} vs {expected.cost}")
        if expected.ties == 1:
            check(ids == expected.links, f"unique minimum differs {u} {v}")
        return Path(total, elapsed, ids, verts, expected.ties)


def parse(data):
    yield from csv.DictReader(StringIO(data.decode("utf-8"), newline=""), strict=True)


def comparisons(file, dataset, traces=None, mapped=False):
    """Compare all native rows to graph minima, accepting equivalent tied choices."""
    graph = Graph(file, mapped)
    scenarios = ("original", "mode") if dataset == "regional" else ("original", "mode", "positive")
    readers = {k: iter(parse(traces[k])) for k in scenarios} if traces is not None else None
    all_pairs = list(requests(file, dataset))
    count = Counter()
    stations = set()
    samples = []
    changed = []
    observed = Counter()
    graphs = {}
    by_group = {}
    current = None
    for u, v, policy in all_pairs:
        gate, stop = (u, v) if graph.stops[u]["location_type"] == "2" else (v, u)
        parent = graph.stops[gate]["parent_station"]
        if parent != current:
            current = parent
            by_group.clear()
            for searches in graphs.values():
                for search in searches.values():
                    search.cache.clear()
        if policy not in graphs:
            graphs[policy] = {s: Searches(graph, s, policy) for s in scenarios}
        results = {}
        for scenario, search in graphs[policy].items():
            row = next(readers[scenario]) if readers else None
            results[scenario] = search.match(u, v, row)
        by_group[u, v, policy] = results
        if dataset != "fixture" and "positive" in results:
            check(results["original"] == results["positive"], "old predicate affected zero counts")
        if policy == "omit" and dataset != "fixture":
            check(results["original"] == results["mode"], "omitted route changed")
        if policy == "walk":
            check(results["original"] == results["mode"], "ordinary walking changed")
        if policy != "omit":
            continue
        stations.add(parent)
        baseline = by_group[u, v, "native"]["original"]
        trial = by_group[u, v, "native"]["mode"]
        alternative = results["original"]
        count["directions"] += 1
        count["reachable"] += bool(baseline)
        count["without_mode_2_or_4"] += bool(alternative)
        observed["native_stairs"] += graph.stair(baseline)
        observed["mode_stairs"] += graph.stair(trial)
        count["no_alternative"] += bool(baseline and not alternative)
        count["ties_with_and_without_stairs"] += bool(baseline and alternative and
            baseline.cost == alternative.cost and baseline.ties > alternative.ties)
        count["mode_prefer_stairs"] += bool(trial and alternative and trial.cost < alternative.cost)
        check(bool(baseline) == bool(trial), "reachability changed")
        if baseline and baseline.links != trial.links:
            changed.append((u, v))
        if baseline and alternative and baseline.cost < alternative.cost:
            check(graph.stair(baseline), "sub-filter minimum without a stair")
            count["affected"] += 1
            count["affected_with_tie"] += baseline.ties > 1
            count["mode_strictly_lower_than_filtered"] += trial.cost < alternative.cost
            count["equal_cost_alternatives"] += alternative.ties > 1
            count["mode_matches_filtered_cost"] += trial.cost == alternative.cost
            flags = [graph.stops[k].get("wheelchair_boarding", "") for k in (parent, gate, stop)]
            count["affirmative_station_gate_platform"] += flags == ["1"] * 3
            samples.append(dict(station=parent, gate=gate, platform=stop, origin=u, destination=v,
                                flags="|".join(flags), native_ms=baseline.elapsed if baseline.ties == 1 else "",
                                other_ms=alternative.elapsed if alternative.ties == 1 else "",
                                native_cost=baseline.cost / 1e6, other_cost=alternative.cost / 1e6,
                                ties=baseline.ties, other_ties=alternative.ties,
                                native_links="|".join(baseline.links) if baseline.ties == 1 else "",
                                other_links="|".join(alternative.links) if alternative.ties == 1 else ""))
    if readers:
        check(all(next(r, None) is None for r in readers.values()), "extra Java row")
    observed["changed_link_sequences"] = len(changed)
    count.update(station_groups=len(stations),
                 affected_stations=len({x["station"] for x in samples}),
                 queries_per_scenario=len(all_pairs))
    return dict(count), samples, dict(observed)
