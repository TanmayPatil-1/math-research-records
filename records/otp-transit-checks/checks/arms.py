"""Use the two public landing traces and minimal row changes to re-create 64 station outputs."""

import argparse
from collections import Counter, defaultdict
import csv
from decimal import Decimal
from io import StringIO, TextIOWrapper
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sources import ARMS, ROOT, check, digest, signature, variants  # noqa: E402

EVIDENCE = ROOT / "evidence"
PHASES = ("direct", "mapped")
FILES = ("hops", "routes", "costs", "api")
AGENCIES = {"stationMBTA", "stationVBB", "stationEdmonton"}


def read(data):
    return list(csv.DictReader(StringIO(data.decode("utf8"), newline="")))


def keyed(data):
    rows = read(data)
    items = {
        (r["case_id"], r["origin"], r["destination"], r["filter"]): r for r in rows
    }
    check(len(items) == len(rows) == 1012, "unique route keys")
    return items


def recorded():
    receipts = json.loads((EVIDENCE / "arms.json").read_bytes())
    versions, _ = variants()
    check(set(receipts) == set(ARMS), "eight builds")
    for arm in ARMS:
        item = receipts[arm]
        check(item["sources"] == signature(versions[arm]), arm)
        check(set(item["files"]) == {f"{p}/{k}" for p in PHASES for k in FILES}, arm)
        for key, meta in item["files"].items():
            check(len(meta["sha256"]) == 64 and meta["rows"] > 0, key)
        peer = arm.replace("C", "") or "base"
        check(
            item["files"] == receipts[peer]["files"],
            "closure change in station-only probe",
        )
    check(len({x["sources"] for x in receipts.values()}) == 8, "source combinations")
    print("Eight sets of source files agree with the build receipts.")
    return receipts


def splice(raw, rows):
    """Replace line intervals [i,j) in the original CSV. All remaining bytes must match."""
    original = raw.decode("utf8").splitlines(keepends=True)
    out = []
    start = 0
    for i, j, replacement in rows:
        check(start <= i <= j <= len(original), "overlapping row interval")
        out.extend(original[start:i])
        out.extend(replacement)
        start = j
    out.extend(original[start:])
    return "".join(out).encode("utf8")


def reconstruct(root, fresh=None):
    receipts = recorded()
    changes = json.loads((EVIDENCE / "changes.json").read_bytes())
    check(set(changes) == {"S", "LS"}, "delta groups")
    traces = {}
    for arm, item in receipts.items():
        control = arm.replace("C", "")
        reference = "after" if "L" in arm else "before"
        for key, meta in item["files"].items():
            p, k = key.split("/")
            folder = root / "otp/evidence" / ("mapped" if p == "mapped" else "")
            raw = (folder / f"{reference}_{k}.csv").read_bytes()
            delta = changes.get(control, {}).get(key, [])
            data = splice(raw, delta) if delta else raw
            check(
                meta
                == {
                    "rows": len(read(data)),
                    "sha256": digest(data),
                    "matches_standalone": data
                    == (folder / f"after_{k}.csv").read_bytes(),
                },
                (arm, key),
            )
            if fresh:
                check(
                    data == (fresh / arm / (key + ".csv")).read_bytes(),
                    f"new trace {arm}/{key}",
                )
            traces[arm, p, k] = data
    check(len(traces) == 64, "inventory")
    print(
        "Reconstructed all 64 CSV files across two profiles."
        if not fresh
        else "Matched all 64 fresh CSVs."
    )
    return traces


def network(landing):
    feed = landing / "otp/data/edmonton.zip"
    with ZipFile(feed) as z, z.open("pathways.txt") as f:
        links = {
            row["pathway_id"]: row
            for row in csv.DictReader(
                TextIOWrapper(f, encoding="utf-8-sig", newline="")
            )
        }
    check(len(links) == 295, "Edmonton source count")
    adj = defaultdict(set)
    uncounted = set()
    for name, r in links.items():
        if r["pathway_mode"] == "2" and not int(r["stair_count"] or "0"):
            uncounted.add(name)
        if r["pathway_mode"] in ("2", "4"):
            continue
        u, v = r["from_stop_id"], r["to_stop_id"]
        adj[u].add(v)
        if r["is_bidirectional"] == "1":
            adj[v].add(u)
    check(len(uncounted) == 6, "six stair records")
    return adj, uncounted


def reachable(adj, start):
    seen = {start}
    stack = [start]
    while stack:
        for next_stop in adj[stack.pop()] - seen:
            seen.add(next_stop)
            stack.append(next_stop)
    return seen


def study(landing, traces):
    adj, stairs = network(landing)
    table = StringIO(newline="")
    writer = csv.writer(table, lineterminator="\n")
    writer.writerow(
        (
            "profile",
            "from",
            "to",
            "stair",
            "pathways",
            "elapsed_ms",
            "landing_only_weight",
            "combined_weight",
            "no_stair_or_escalator_path",
        )
    )
    pooled = None
    for p in PHASES:
        routes = {arm: keyed(traces[arm, p, "routes"]) for arm in ARMS}
        costs = {arm: keyed(traces[arm, p, "costs"]) for arm in ARMS}
        base = routes["base"]
        real = {key for key in base if key[0] in AGENCIES}
        check(
            len(real) == 874 and sum(base[key]["routes"] == "1" for key in real) == 682,
            p + " station outcomes",
        )
        for arm in ARMS:
            check(routes[arm].keys() == costs[arm].keys() == base.keys(), arm)
            check(
                all(routes[arm][key] == base[key] for key in real),
                arm + " agency routes",
            )
            check(
                traces[arm, p, "hops"]
                == traces["L" if "L" in arm else "base", p, "hops"],
                arm + " elevator trace",
            )
            ref = "S" if "S" in arm else "base"
            check(routes[arm] == routes[ref], arm + " route dependence")
            check(
                all(
                    costs[arm][key]["weight"] == costs[ref][key]["weight"]
                    for key in base
                ),
                arm + " weight dependence",
            )
        changed = [
            key
            for key in base
            if costs["base"][key]["weight"] != costs["S"][key]["weight"]
        ]
        expected = Counter(stationEdmonton=20)
        if p == "direct":
            expected["shortStairs"] = 4
        check(Counter(key[0] for key in changed) == expected, "weight differences")
        selections = [key for key in base if base[key] != routes["S"][key]]
        check(
            all(k[0] == "shortStairs" for k in selections)
            and len(selections) == (4 if p == "direct" else 0),
            "path changes",
        )
        focus = ("shortStairs", "G0", "G8", "none")
        check(
            base[focus]["links"] == ("stairs" if p == "direct" else "local")
            and routes["S"][focus]["links"] == "local",
            p,
        )
        check(
            routes["S"][focus]["elapsed_ms"] == "110000"
            and base[focus]["elapsed_ms"] == ("3759" if p == "direct" else "110000"),
            "synthetic times",
        )
        found = real.intersection(changed)
        if pooled is None:
            pooled = found
        check(pooled == found and len(found) == 20, "same weight changes")
        hits = set()
        for key in sorted(found):
            name, u, v, policy = key
            path = base[key]
            observed = set(path["links"].split("|")) & stairs
            check(
                name == "stationEdmonton" and policy == "none" and len(observed) == 1,
                key,
            )
            check(base[name, u, v, "stepFree"]["routes"] == "0", key)
            check(v not in reachable(adj, u), key)
            old = costs["L"][key]["weight"]
            new = costs["LCS"][key]["weight"]
            check(Decimal(new) > Decimal(old), key)
            stair = observed.pop()
            hits.add(stair)
            writer.writerow(
                (p, u, v, stair, path["links"], path["elapsed_ms"], old, new, 1)
            )
        check(hits == stairs, p + " all six stairs")
        print(
            p,
            "874 agency station requests, 682 reached. Same paths and times. 20 weights increased.",
        )
    return table.getvalue().encode("utf8")


def verify(landing, fresh=None):
    table = study(landing, reconstruct(landing, fresh))
    check(table == (EVIDENCE / "edmonton.csv").read_bytes(), "Edmonton trace table")
    print(
        "Each affected pair is disconnected in the pathway table after excluding stairs and escalators."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--landing", type=Path, required=True, help="extracted LandingLevels directory"
    )
    parser.add_argument(
        "--fresh", type=Path, help="parent of the eight station run directories"
    )
    args = parser.parse_args()
    verify(args.landing, args.fresh)
