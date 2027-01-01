"""Independent station-layer model for the two pinned schedules."""

from collections import defaultdict
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import product
from math import asin, cos, radians, sin, sqrt

from service import DAYS, check, read

# "after" is the proposed annotation fix. Only "experimental" changes hop costs.
PHASES = ("before", "after", "experimental")


def indexed(archive, table, key):
    result = {}
    for n, r in enumerate(read(archive, table + ".txt"), 2):
        check(r[key] and r[key] not in result, f"{table} record {n}, missing or duplicate key")
        result[r[key]] = dict(r, record=n)
    return result


class Site:
    def __init__(self, archive):
        self.stops = indexed(archive, "stops", "stop_id")
        self.levels = indexed(archive, "levels", "level_id")
        self.paths = indexed(archive, "pathways", "pathway_id")
        self.directed = {}
        self.linked = set()
        for pid, row in self.paths.items():
            a, b = row["from_stop_id"], row["to_stop_id"]
            check(a in self.stops and b in self.stops and a != b, f"bad endpoints on {pid}")
            check(row["is_bidirectional"] in ("0", "1"), f"bad direction on {pid}")
            self.linked.update((a, b))
            self.directed[pid, a, b] = row
            if row["is_bidirectional"] == "1":
                self.directed[pid, b, a] = row

        # OTP connects boarding areas with their parent platform even when GTFS
        # pathways address only the individual boarding locations.
        self.areas = {s: self.stops[s]["parent_station"] for s in self.linked if self.kind(s) == "4"}
        self.linked.update(self.areas.values())

    def kind(self, stop):
        return self.stops[stop]["location_type"] or "0"

    def level(self, stop):
        return self.levels[self.stops[stop]["level_id"]]

    def parent(self, stop):
        ref = self.stops[stop]["parent_station"]
        if self.kind(stop) == "4":
            check(self.kind(ref) == "0", "boarding area lacks a platform")
            ref = self.stops[ref]["parent_station"]
        check(self.kind(ref) == "1", f"missing station for {stop}")
        return ref

    def label(self, stop):
        r = self.level(stop)
        return r["level_name"].strip() or str(float(r["level_index"]))

    def lift(self, pid, u, v):
        """Compare regular-stop lookup with lookup on both mapped station elements."""
        row = self.directed[pid, u, v]
        check(row["pathway_mode"] == "5" and self.parent(u) == self.parent(v), "invalid lift")
        start, end = self.level(u), self.level(v)
        a, b = float(start["level_index"]), float(end["level_index"])
        old_visible = self.kind(u) == self.kind(v) == "0"
        delta = abs(a - b) if a != b else 1.0
        old_delta = delta if old_visible else 1.0
        explicit = int(row["traversal_time"] or 0)
        check(explicit > 0 or row["traversal_time"] == "", "unexpected zero or negative time")
        direction = "UP" if a < b else "DOWN" if a > b else "UNKNOWN"
        return {
            "station": self.parent(u), "pathway_id": pid, "origin": u, "destination": v,
            "pathway_record": row["record"],
            "origin_record": self.stops[u]["record"], "destination_record": self.stops[v]["record"],
            "origin_level_record": start["record"], "destination_level_record": end["record"],
            "origin_type": self.kind(u), "destination_type": self.kind(v),
            "origin_index": a, "destination_index": b, "traversal_time": row["traversal_time"],
            "before_from": self.label(u) if self.kind(u) == "0" else "",
            "before_to": self.label(v) if self.kind(v) == "0" else "",
            "after_from": self.label(u), "after_to": self.label(v),
            "before_direction": direction if old_visible else "UNKNOWN",
            "after_direction": direction,
            "before_levels": old_delta, "after_levels": old_delta, "experimental_levels": delta,
            "before_ms": 1000 * (90 + (explicit or int(20 * old_delta))),
            "after_ms": 1000 * (90 + (explicit or int(20 * old_delta))),
            "experimental_ms": 1000 * (90 + (explicit or int(20 * delta))),
        }

    def inventory(self):
        return [
            self.lift(*key) for key, row in sorted(self.directed.items()) if row["pathway_mode"] == "5"
        ]

    def pairs(self):
        groups = defaultdict(lambda: defaultdict(list))
        for s in sorted(self.linked):
            groups[self.parent(s)][self.kind(s)].append(s)
        for parent, group in sorted(groups.items()):
            for gate, stop in product(group["2"], group["0"]):
                yield parent, gate, stop, stop, "pickup"
                yield parent, stop, gate, stop, "dropoff"


def distance(source, target):
    """Haversine in meters for pathways without positive lengths."""
    def lat_lon(stop):
        return (radians(round(float(stop[k]), 7)) for k in ("stop_lat", "stop_lon"))

    lat1, lon1 = lat_lon(source)
    lat2, lon2 = lat_lon(target)
    a = sin((lat2 - lat1) / 2) ** 2 + cos(lat1) * cos(lat2) * sin((lon2 - lon1) / 2) ** 2
    return 2 * 6371010 * asin(sqrt(a))


def walking(site, key, *, speed=1.33, mode_stair_penalty=False):
    """Elapsed milliseconds and weight in thousandths of the Java weight unit."""
    p = site.directed[key]
    check(p["pathway_mode"] in ("1", "2", "3", "6", "7"), "unexpected nonwalking edge")
    check(abs(float(p.get("max_slope") or 0)) <= 0.083, "steep slope outside this test")
    length = float(p["length"] or 0)
    if length <= 0:
        length = distance(site.stops[p["from_stop_id"]], site.stops[p["to_stop_id"]])
    if length == 0 and int(p["stair_count"] or 0):
        length = 0.4 * abs(int(p["stair_count"]))
    ms = int(p["traversal_time"] or 0) * 1000 or int(1000 * length / speed)
    factor = 25 if p["pathway_mode"] == "2" else 1
    if int(p["stair_count"] or 0) != 0 or (mode_stair_penalty and p["pathway_mode"] == "2"):
        factor *= 100
    return ms, ms * 2 * factor if ms else 1000


@dataclass(frozen=True)
class Path:
    weight: int
    elapsed: int
    links: tuple
    ties: int


class Search:
    """Dijkstra on directed pathway records. Parallel links retain separate identities."""

    def __init__(self, site, phase, mask, *, speed=1.33, excluded=(), mode_stair_penalty=False):
        self.edges = {}
        self.outgoing = defaultdict(list)
        self.cache = {}
        check(phase in PHASES and mask in ("stepFree", "none"), "bad model")
        for key, row in sorted(site.directed.items()):
            if key[0] in excluded:
                continue
            mode = row["pathway_mode"]
            # The native wheelchair request blocks escalators even in the unfiltered run.
            if mode == "4" or (mask == "stepFree" and mode == "2"):
                continue
            if mode == "5":
                ms = site.lift(*key)[phase + "_ms"]
                weight = 2 * ms + 16000
            else:
                ms, weight = walking(site, key, speed=speed, mode_stair_penalty=mode_stair_penalty)
            check(weight > 0, "positive weights required")
            self.edges[key] = (ms, weight)
            self.outgoing[key[1]].append(key)

        for area, platform in site.areas.items():
            for u, v in ((area, platform), (platform, area)):
                key = ("@" + area, u, v)
                self.edges[key] = (0, 1000)
                self.outgoing[u].append(key)

    def best(self, source, target):
        if source not in self.cache:
            best = {source: Path(0, 0, (), 1)}
            queue = [(0, source)]
            while queue:
                cost, u = heappop(queue)
                path = best[u]
                if path.weight != cost:
                    continue
                for key in self.outgoing[u]:
                    pid, _, v = key
                    ms, weight = self.edges[key]
                    trial = Path(cost + weight, path.elapsed + ms, path.links + (pid,), path.ties)
                    if v not in best or trial.weight < best[v].weight:
                        best[v] = trial
                        heappush(queue, (trial.weight, v))
                    elif trial.weight == best[v].weight:
                        kept = min((trial, best[v]), key=lambda x: x.links)
                        best[v] = Path(kept.weight, kept.elapsed, kept.links, trial.ties + best[v].ties)
            self.cache[source] = best
        return self.cache[source].get(target)


def comparisons(site, service, *, speed=1.33):
    by_stop = {(r["service_day"], r["platform"]): r for r in service}
    for mask in ("stepFree", "none"):
        graphs = {phase: Search(site, phase, mask, speed=speed) for phase in PHASES}
        for parent, u, v, stop, role in site.pairs():
            paths = {phase: graph.best(u, v) for phase, graph in graphs.items()}
            old, trial = paths["before"], paths["experimental"]
            check(paths["after"] == old, "instruction fix changed a path")
            check(bool(old) == bool(trial), "experiment changed reachability")
            row = {
                "filter": mask, "station": parent, "origin": u, "destination": v, "platform": stop,
                "role": role, **{f"calls_{d}": by_stop[d, stop][role] for d in DAYS},
                "reachable": int(old is not None),
                "used_stairs": int(any(
                    not p.startswith("@") and site.paths[p]["pathway_mode"] == "2" for p in old.links
                )) if old else "",
                "experimental_delta_ms": trial.elapsed - old.elapsed if old else "",
                "experimental_changed_path": int(old.links != trial.links) if old else "",
            }
            for phase, path in paths.items():
                row.update({
                    phase + "_ms": path.elapsed if path else "",
                    phase + "_weight_x1000": path.weight if path else "",
                    phase + "_ties": path.ties if path else "",
                    phase + "_links": "|".join(path.links) if path else "",
                })
            yield row
