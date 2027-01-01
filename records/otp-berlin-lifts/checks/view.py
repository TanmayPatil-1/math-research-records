"""Reconstruct every data field embedded in the offline viewer."""

from pathlib import Path
import csv
import json
from collections import defaultdict
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model  # noqa: E402
import journeys  # noqa: E402


def data():
    ts = {arm: model.templates(arm) for arm in ("before", "after")}
    cases = {}
    for p, a, b in model.KEYS:
        old = ts["before"][p, a, b]
        routes = ts["after"][p, a, b]
        model.check(routes[: len(old)] == old, (p, a, b))
        cases[f"{p}/{a}/{b}"] = [len(old), [list(row[:5]) for row in routes]]

    def path(x):
        return [int(x["latE7"]), int(x["lonE7"])]

    traces = defaultdict(list)
    hops = defaultdict(list)
    with (model.EVIDENCE / "after" / "crossing.tsv").open(
        encoding="utf-8", newline=""
    ) as f:
        for x in csv.DictReader(f, delimiter="\t"):
            key = x["profile"] + "/" + x["rank"]
            trace = traces[key]
            if not trace:
                trace.append(path(x))
            xy = [int(x["endLatE7"]), int(x["endLonE7"])]
            if trace[-1] != xy:
                trace.append(xy)
            if x["id"] and (not hops[key] or hops[key][-1] != x["id"]):
                hops[key].append(x["id"])
            if x["edge"] == "EscalatorEdge":
                hops[key].append("Escalator")
    coords = {ref: k for k, ref in journeys.mapdata().items()}
    osm = json.loads((model.ROOT / "fixture/berlin.json").read_bytes())
    nodes = {i: [lat, lon] for i, lat, lon, _ in osm["nodes"]}
    platforms = {}
    for _, ids, t in osm["ways"]:
        if t.get("railway") == "platform_edge" and t.get("ref:IFOPT"):
            platforms[int(t["ref"])] = [nodes[i] for i in ids]
    model.check(set(platforms) == set(model.PLATFORMS), "platform edges")
    timeline = sorted(
        {sum(1 << (int(i) - 1) for i in state) for state in journeys.outages.STATES}
    )
    return dict(
        names=model.IDS,
        platforms=model.PLATFORMS,
        cases=cases,
        tracks=platforms,
        traces=traces,
        hops=hops,
        coords=coords,
        observed=timeline,
    )


def payload():
    return json.dumps(
        data(), sort_keys=True, ensure_ascii=False, separators=(",", ":")
    ).replace("<", r"\u003c")


def verify():
    content = (model.ROOT / "Viewer.html").read_text(encoding="utf-8")
    tag = '<script type="application/json" id="data">'
    model.check(
        content.count(tag) == 1
        and content.split(tag)[1].split("</script>")[0] == payload(),
        "embedded view data",
    )
    print(
        "Viewer data match all profile/pair templates, map coordinates and the recorded timeline."
    )


if __name__ == "__main__":
    verify()
