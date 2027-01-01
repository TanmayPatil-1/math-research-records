"""Match scanner findings with two independently packaged OpenTripPlanner studies."""

import argparse
from collections import Counter
import csv
from decimal import Decimal
from hashlib import sha256
from io import TextIOWrapper
import json
from pathlib import Path
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from detour import Network  # noqa: E402
from station_review import review  # noqa: E402

FILES = {
    "VBB": "vbb-tables.zip",
    "MBTA": "mbta-stations.zip",
    "Edmonton": "edmonton.zip",
}
REFERENCE = ROOT / "checks/field-results.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        yield from csv.DictReader(stream)


def members(feed, table):
    with ZipFile(feed) as z, z.open(table + ".txt") as data:
        with TextIOWrapper(data, encoding="utf-8-sig", newline="") as f:
            yield from enumerate(csv.DictReader(f), 2)


def payload(report):
    return (json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode("utf8")


def totals(feed, report, export=None):
    require(
        report["format"] == "station-review/1" and not report["unavailable"],
        "tables missing",
    )
    if export:
        require(
            export.read_bytes() == payload(report),
            "browser export differs at " + export.name,
        )
    flags = Counter(f["rule"] for f in report["findings"])
    return {
        "feed_sha256": sha256(feed.read_bytes()).hexdigest(),
        "report_sha256": sha256(payload(report)).hexdigest(),
        "tables": report["counts"],
        "flags": {r: flags[r] for r in ("STAIR_COUNT", "LANDING", "GAP")},
        "pathways_with_findings": len({r["record"] for r in report["findings"]}),
    }


def match(labels, feed, name, report):
    """Check exact record, endpoints, orientation, level indices, labels and graph effects."""
    known = {
        (r["pathway_id"], r["from_stop_id"], r["to_stop_id"]): r
        for r in report["findings"]
        if r["rule"] == "LANDING"
    }
    gaps = {r["pathway_id"] for r in report["findings"] if r["rule"] == "GAP"}
    movements = {}
    references = {r["record"]: r for r in report["findings"]}
    for record, row in members(feed, "pathways"):
        a, b = row["from_stop_id"], row["to_stop_id"]
        pid = row["pathway_id"]
        key = (pid, a, b)
        if record in references:
            found = references.pop(record)
            require(
                key
                == (found["pathway_id"], found["from_stop_id"], found["to_stop_id"]),
                "source row",
            )
            if found["rule"] == "STAIR_COUNT":
                require(
                    row["pathway_mode"] == "2"
                    and not int(row.get("stair_count") or "0"),
                    key,
                )
        if key not in known:
            continue
        hit = known.pop(key)
        require(record == hit["record"] and row["pathway_mode"] == "5", key)
        pair = tuple(Decimal(hit[f"{side}_level"]) for side in ("from", "to"))
        require(key not in movements, key)
        movements[key] = pair
        if row["is_bidirectional"] == "1":
            rev = (pid, b, a)
            require(rev not in movements, rev)
            movements[rev] = pair[::-1]
    require(not known and not references, "unmatched source rows")

    def load(filename):
        api = filename.endswith("_api")
        data = {}
        for item in rows(labels / (filename + ".csv")):
            if item["case_id"] != "station" + name or (api and item["source"] != "hop"):
                continue
            k = (item["pathway_id"], item["origin"], item["destination"])
            require(k not in data, k)
            data[k] = item
        require(
            data.keys() == movements.keys(), (name, filename, len(data), len(movements))
        )
        return data

    before, after, trial, oldapi, api = map(
        load,
        ("before_hops", "after_hops", "experimental_hops", "before_api", "after_api"),
    )
    stats = Counter(
        movements=len(movements),
        new_labels=0,
        new_directions=0,
        unknown=0,
        changed_times=0,
        trial_time_changes=0,
    )
    for key, (a, b) in movements.items():
        old = before[key]
        new = after[key]
        require(
            old["vertical_direction"] == oldapi[key]["vertical_direction"] == "UNKNOWN",
            key,
        )
        direction = "UP" if b > a else "DOWN" if b < a else "UNKNOWN"
        require(
            new["vertical_direction"] == api[key]["vertical_direction"] == direction,
            key,
        )
        stats["new_directions" if direction != "UNKNOWN" else "unknown"] += 1
        count = 0
        for side, field, level in (("from", "board", a), ("to", "alight", b)):
            require(
                Decimal(new[field]) == Decimal(api[key][side + "_level"]) == level, key
            )
            require(new[side + "_name"] == api[key][side + "_name"], key)
            require(old[field] == oldapi[key][side + "_level"], key)
            count += int(not old[field])
        require(count > 0, ("no added level", key))
        stats["new_labels"] += count
        require(
            old["observed_ms"] == new["observed_ms"], ("labels changed duration", key)
        )
        changed = trial[key]["observed_ms"] != old["observed_ms"]
        require(changed == (key[0] in gaps), ("experimental duration", key))
        stats["trial_time_changes"] += int(changed)
    return dict(stats)


def s5(stairs, feed, report, vbb_stairs):
    found = {f["pathway_id"]: f for f in report["findings"]}
    require(
        len(found) == 6 and set(found) <= vbb_stairs, "S5 rows must be present in VBB"
    )
    gate = found["139053"]
    require(gate["record"] == 19 and gate["from_stop_id"] == "000300817002", "S5 gate")
    cases = {
        r["scenario"]: r
        for r in rows(stairs / "field/evidence/cases.csv")
        if r["case"] == "gate-chair"
    }
    original = cases["original"]
    mode = cases["mode"]
    require(original["trace_ids"].split("|")[0] == "139053", "first link")
    trip = Network(feed).detour(gate["record"], target=mode["from"])
    require(trip["status"] == "found", "no platform detour")
    links = trip["links"]
    require(
        len(links) == 3 and all(e["pathway_mode"] == "1" for e in links),
        "three walkways",
    )
    require(
        "|".join(e["pathway_id"] for e in links) == mode["trace_ids"],
        "pathway sequence",
    )
    times = {
        r["pathway_id"]: int(r.get("traversal_time") or 0)
        for _, r in members(feed, "pathways")
    }
    for r in (original, mode):
        require(
            sum(times[k] for k in r["trace_ids"].split("|")) == int(r["walk_seconds"]),
            "S5 access duration",
        )
    return {
        "matching_vbb_stairs": len(found),
        "gate_record": 19,
        "walkway_links": len(links),
        "original_seconds": int(original["walk_seconds"]),
        "alternative_seconds": int(mode["walk_seconds"]),
    }


def sweep(feed):
    """Count directed endpoint pairs and hash the ordered sequence of complete chains."""
    network = Network(feed)
    checksum = sha256()
    counts = Counter(found=0, none=0, unavailable=0)
    longest = 0
    for record in network.stairs:
        for reverse in (False, True) if record in network.reversible else (False,):
            answer = network.detour(record, reverse=reverse)
            counts[answer["status"]] += 1
            longest = max(longest, len(answer["links"]))
            data = json.dumps(answer, ensure_ascii=False, separators=(",", ":")) + "\n"
            checksum.update(data.encode("utf8"))
    return {
        "total": sum(counts.values()),
        "counts": dict(counts),
        "longest": longest,
        "digest": checksum.hexdigest(),
    }


def collect(landing, stairs, vbb=None, exports=None):
    labels = landing / "otp/evidence/mapped"
    summary = {}
    for name, filename in FILES.items():
        path = landing / "otp/data" / filename
        report = review(path)
        if name == "VBB":
            stair_ids = {
                f["pathway_id"]
                for f in report["findings"]
                if f["rule"] == "STAIR_COUNT"
            }
            if vbb:
                require(
                    payload(review(vbb)) == payload(report),
                    "full VBB and table extract disagree",
                )
                print("Full VBB report matches the station tables.", flush=True)
        entry = totals(path, report, exports / (name + ".json") if exports else None)
        entry["lift_check"] = match(labels, path, name, report)
        entry["detours"] = sweep(path)
        summary[name] = entry
        print(name, entry["flags"], entry["lift_check"], flush=True)
    path = stairs / "field/inputs/s5.zip"
    report = review(path)
    entry = totals(path, report, exports / "S5.json" if exports else None)
    entry["path_check"] = s5(stairs, path, report, stair_ids)
    print("S5", entry["flags"], entry["path_check"], flush=True)
    entry["detours"] = sweep(path)
    summary["S5"] = entry
    return summary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--landing", type=Path, required=True, help="extracted LandingLevels directory"
    )
    p.add_argument(
        "--stairs", type=Path, required=True, help="extracted StairMode directory"
    )
    p.add_argument("--vbb", type=Path, help="optional original full VBB ZIP")
    p.add_argument(
        "--exports",
        type=Path,
        help="directory of browser exports named VBB.json, MBTA.json, Edmonton.json and S5.json",
    )
    p.add_argument("--save", type=Path, help="also write the summary to a new file")
    args = p.parse_args()
    result = collect(args.landing, args.stairs, args.vbb, args.exports)
    if args.save:
        with args.save.open("x", encoding="utf8") as out:
            out.write(json.dumps(result, sort_keys=True, indent=2) + "\n")
    require(result == json.loads(REFERENCE.read_bytes()), "field results changed")
    print("All reports and their matches to the recorded OTP cases agree.")
