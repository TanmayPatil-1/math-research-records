"""Compute checkable counts and isolate the lift versus stairs decision."""

from collections import Counter
from itertools import permutations

from model import Search
from service import DAYS, check


def lift_counts(movements):
    return {
        "directions": len(movements),
        "explicit": sum(bool(r["traversal_time"]) for r in movements),
        "untimed": sum(not r["traversal_time"] for r in movements),
        "experimental_gap_changed": sum(r["before_levels"] != r["experimental_levels"] for r in movements),
        "proposed_time_changes": sum(r["before_ms"] != r["after_ms"] for r in movements),
        "experimental_delta_ms": Counter(str(r["experimental_ms"] - r["before_ms"]) for r in movements),
        **{
            phase: {
                "instructions": Counter(r[phase + "_direction"] for r in movements),
                "labels": sum(bool(r[phase + label]) for r in movements for label in ("_from", "_to")),
            }
            for phase in ("before", "after")
        },
    }


def supported(row):
    return all(row["calls_" + d] > 0 for d in DAYS)


def query_counts(rows):
    linked = [r for r in rows if r["reachable"]]
    with_service = [r for r in linked if supported(r)]
    return {
        "queries": len(rows),
        "reachable": len(linked),
        "unreachable": len(rows) - len(linked),
        "served_direction": sum(supported(r) for r in rows),
        "reachable_and_served_direction": len(with_service),
        "before_stairs": sum(r["used_stairs"] for r in linked),
        "ties_before": sum(r["before_ties"] > 1 for r in linked),
        "ties_after": sum(r["after_ties"] > 1 for r in linked),
        "proposed_path_changes": sum(r["after_links"] != r["before_links"] for r in linked),
        "proposed_time_changes": sum(r["after_ms"] != r["before_ms"] for r in linked),
        "experimental_path_changes": sum(r["experimental_changed_path"] for r in linked),
        "experimental_delta_ms": Counter(str(r["experimental_delta_ms"]) for r in linked),
        "experimental_delta_ms_served_direction": Counter(str(r["experimental_delta_ms"]) for r in with_service),
    }


def edmonton_stations(site, routes):
    for station in sorted({r["station"] for r in routes}):
        rows = [r for r in routes if r["station"] == station]
        masked = [r for r in rows if r["filter"] == "stepFree"]
        native = [r for r in rows if r["filter"] == "none"]
        yield {
            "station": station,
            "name": site.stops[station]["stop_name"],
            "queries_per_filter": len(masked),
            "stepFree_reachable": sum(r["reachable"] for r in masked),
            "stepFree_reachable_served": sum(r["reachable"] and supported(r) for r in masked),
            "experimental_stepFree_plus20": sum(r["experimental_delta_ms"] == 20000 for r in masked),
            "experimental_stepFree_plus40": sum(r["experimental_delta_ms"] == 40000 for r in masked),
            "experimental_stepFree_changed_served": sum(bool(r["experimental_delta_ms"]) and supported(r) for r in masked),
            "native_reachable": sum(r["reachable"] for r in native),
            "native_using_stairs": sum(bool(r["used_stairs"]) for r in native),
        }


def edmonton_structure(site, lifts):
    """Explain the absence of route switches, even beyond the 432 selected pairs."""
    changed = {r["pathway_id"] for r in lifts if r["before_ms"] != r["experimental_ms"]}
    mask = "stepFree"
    before = Search(site, "before", mask)
    trial = Search(site, "experimental", mask)
    check(all((pid, v, u) in before.edges for pid, u, v in before.edges), "expected bidirectional graph")
    bridges = []
    for pid in sorted(changed):
        p = site.paths[pid]
        without = Search(site, "before", mask, excluded={pid})
        if without.best(p["from_stop_id"], p["to_stop_id"]) is None:
            bridges.append(pid)
    cut = changed.difference(bridges)
    check(cut == {"Mac-02", "Mac-03"}, "unexpected non-bridge lifts")
    without_cut = Search(site, "before", mask, excluded=cut)
    a, b = "11171", "11172"
    walk = without_cut.best(a, b)
    check(walk and not without_cut.best("E155", a), "MacEwan cut")
    via = [("Mac-02", a, "E155"), ("Mac-03", "E155", b)]
    extra = [trial.edges[e][1] - before.edges[e][1] for e in via]
    check(extra[0] == extra[1] > 0, "asymmetric cost changes on cut")
    original = sum(before.edges[e][1] for e in via)
    check(walk.weight < original, "MacEwan lifts might provide an alternative")
    pairs = connected = changed_ms = changed_path = 0
    for u, v in permutations(sorted(site.linked), 2):
        pairs += 1
        old, new = before.best(u, v), trial.best(u, v)
        check(bool(old) == bool(new), "changed reachability")
        if old:
            connected += 1
            changed_ms += int(old.elapsed != new.elapsed)
            changed_path += int(old.links != new.links)
    return {
        "bridges": bridges,
        "other_changed_links": sorted(cut),
        "cut_edge_increment_x1000": extra[0],
        "two_lifts_weight_before_x1000": original,
        "walk_instead": list(walk.links),
        "walk_weight_x1000": walk.weight,
        "all_ordered_distinct_pairs": pairs,
        "connected": connected,
        "time_changed": changed_ms,
        "selected_path_changed": changed_path,
    }


def sofia(site, service, *, speed=1.33):
    """Return model outputs only. This function requires a user-supplied Sofia ZIP."""
    lifts = site.inventory()
    links = site.paths

    def modes(path):
        return [links[i]["pathway_mode"] for i in path.links if not i.startswith("@")]

    result = {
        "lift_model": lift_counts(lifts),
        "stairs": stairs(site, speed=speed),
        "linked_entrances": sum(site.kind(s) == "2" for s in site.linked),
        "linked_platforms": sum(site.kind(s) == "0" for s in site.linked),
        "service": {},
        "queries": {},
    }
    for day in DAYS:
        calls = [r for r in service if r["service_day"] == day]
        result["service"][day] = {
            "platforms_with_pickup_and_dropoff": sum(bool(r["pickup"] and r["dropoff"]) for r in calls),
            "platforms_with_pickup_on_trip_marked_accessible": sum(bool(r["pickup_trip_accessible"]) for r in calls),
            "M8_calls": next(r["calls"] for r in calls if r["platform"] == "M8"),
        }
    for mask in ("none", "stepFree"):
        before = Search(site, "before", mask, speed=speed)
        trial = Search(site, "experimental", mask, speed=speed)
        proposed = Search(site, "after", mask, speed=speed)
        check(before.edges == proposed.edges, "proposed fix changed station traversal")
        totals = {
            "all": 0, "connected": 0, "before_with_stairs": 0, "experimental_with_stairs": 0,
            "changed_elapsed": 0, "changed_links": 0, "replace_one_lift_with_stairs": 0,
            "first_stair_on_path": 0,
        }
        for _, u, v, _, _ in site.pairs():
            totals["all"] += 1
            old, new = before.best(u, v), trial.best(u, v)
            check(old == proposed.best(u, v), "Sofia proposed search differs")
            check(bool(old) == bool(new), "Sofia reachability differs")
            if old is None:
                continue
            old_modes, new_modes = modes(old), modes(new)
            totals["connected"] += 1
            totals["before_with_stairs"] += int("2" in old_modes)
            totals["experimental_with_stairs"] += int("2" in new_modes)
            totals["changed_elapsed"] += int(old.elapsed != new.elapsed)
            if old.links != new.links:
                totals["changed_links"] += 1
                delta = [(i, j) for i, j in zip(old.links, new.links, strict=True) if i != j]
                if len(delta) == 1 and links[delta[0][0]]["pathway_mode"] == "5" and links[delta[0][1]]["pathway_mode"] == "2":
                    totals["replace_one_lift_with_stairs"] += 1
                if "2" not in old_modes and "2" in new_modes:
                    totals["first_stair_on_path"] += 1
                    check({u, v} == {"SU_E1", "M8"}, "unexpected new stair path")

        examples = {}
        for a, b in (("SU_E1", "M8"), ("SU_N8", "SU_N9"), ("OM_E1", "M308")):
            for u, v in ((a, b), (b, a)):
                orientations = {}
                for phase, graph in (("before", before), ("after", proposed), ("experimental", trial)):
                    path = graph.best(u, v)
                    check(path and path.ties == 1, "ambiguous example")
                    orientations[phase] = {
                        "ms": path.elapsed,
                        "weight_x1000": path.weight,
                        "stairs": modes(path).count("2"),
                        "lifts": modes(path).count("5"),
                    }
                examples[f"{u} to {v}"] = orientations
        result["queries"][mask] = {
            "proposed_path_or_time_changes": 0,
            "experimental_entrance_platform": totals,
            "selected_directions": examples,
        }
    return result


def stairs(site, *, speed=1.33):
    """Separate sensitivity test. Hold the original elevator timing fixed."""
    native = Search(site, "before", "none", speed=speed)
    timing = Search(site, "experimental", "none", speed=speed)
    strict = Search(site, "before", "stepFree", speed=speed)
    sensitivity = Search(site, "before", "none", speed=speed, mode_stair_penalty=True)

    def uses_stairs(path):
        return bool(path) and any(
            not p.startswith("@") and site.paths[p]["pathway_mode"] == "2" for p in path.links
        )

    out = {
        "hard_filter_reachable": 0,
        "baseline_uses_stairs_despite_alternative": 0,
        "experimental_timing_uses_stairs_despite_alternative": 0,
        "python_mode_penalty_changed_links": 0,
        "python_mode_penalty_uses_stairs_despite_alternative": 0,
    }
    for _, u, v, _, _ in site.pairs():
        old = native.best(u, v)
        counterfactual = sensitivity.best(u, v)
        check(bool(old) == bool(counterfactual), "a penalty alone changed reachability")
        if old and old.links != counterfactual.links:
            out["python_mode_penalty_changed_links"] += 1
        if strict.best(u, v):
            out["hard_filter_reachable"] += 1
            out["baseline_uses_stairs_despite_alternative"] += int(uses_stairs(old))
            out["experimental_timing_uses_stairs_despite_alternative"] += int(uses_stairs(timing.best(u, v)))
            out["python_mode_penalty_uses_stairs_despite_alternative"] += int(uses_stairs(counterfactual))
    return out
