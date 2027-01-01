"""Offline entry point for the directions-only change and independent field checks."""

import argparse
from collections import Counter
from csv import DictReader
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CASES = {"stationMBTA": "MBTA", "stationVBB": "VBB", "stationEdmonton": "Edmonton"}
TAG = '<script type="application/json" id="readings">'


def check(value, why):
    if not value:
        raise ValueError(why)


def manifest():
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    entries = {name: digest for digest, name in (line.split("  ", 1) for line in lines)}
    check(len(entries) == len(lines), "duplicate manifest entries")
    for n, h in entries.items():
        p = ROOT / n
        check(
            p.resolve().is_relative_to(ROOT)
            and not p.is_symlink()
            and sha256(p.read_bytes()).hexdigest() == h,
            n,
        )
    print(f"Matched {len(entries)} packet checksums.", flush=True)


def rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        yield from DictReader(f)


def read(path, api):
    result = {}
    for row in rows(path):
        case = row["case_id"]
        if case not in CASES or api and row["source"] != "hop":
            continue
        key = (CASES[case], row["pathway_id"], row["origin"], row["destination"])
        check(key not in result, key)
        if api:
            check(row["feature"] == "ElevatorUse", key)
        result[key] = row
    return result


def view_data():
    out = []
    for profile in ("mapped", ""):
        base = ROOT / "otp" / "evidence" / profile
        api = [read(base / (v + "_api.csv"), True) for v in ("before", "after")]
        hops = [
            read(base / (v + "_hops.csv"), False)
            for v in ("before", "after", "experimental")
        ]
        check(
            all(len(d) == 2162 and d.keys() == api[0].keys() for d in api + hops),
            "movement join",
        )
        current = []
        pairs = 0
        for k in sorted(api[0]):
            prev, nxt = (d[k] for d in api)
            a, b, c = (d[k] for d in hops)
            check(
                prev["vertical_direction"] == "UNKNOWN"
                and a["observed_ms"] == b["observed_ms"],
                k,
            )
            fields = []
            for row, h in ((prev, a), (nxt, b)):
                for col in ("from_name", "to_name", "vertical_direction"):
                    check(row[col] == h[col], (k, col))
                    fields.append(row[col])
            diff = float(b["input_to"]) - float(b["input_from"])
            check(
                nxt["vertical_direction"]
                == ("UP" if diff > 0 else "DOWN" if diff < 0 else "UNKNOWN"),
                k,
            )
            check(nxt["from_name"] and nxt["to_name"], k)
            pairs += bool(prev["from_name"]) + bool(prev["to_name"])
            current.append(
                [
                    *k,
                    *fields,
                    b["input_from"],
                    b["input_to"],
                    int(b["observed_ms"]),
                    int(c["observed_ms"]),
                    int(b["explicit_seconds"]),
                ]
            )
        check(
            pairs == 62
            and Counter(t[9] for t in current)
            == {"UP": 1074, "DOWN": 1074, "UNKNOWN": 14},
            "field totals",
        )
        totals = Counter()
        for row in rows(base / "field.csv"):
            if row["case_id"] == "total":
                check(
                    totals == {k: int(v) for k, v in row.items() if k != "case_id"},
                    "total row",
                )
                continue
            check(row["case_id"] in CASES, "unexpected field dataset")
            totals.update({k: int(v) for k, v in row.items() if k != "case_id"})
        check(
            [
                totals[k]
                for k in (
                    "requests",
                    "reached",
                    "requests_with_updated_directions",
                    "routed_elevator_uses",
                    "routed_known_after",
                    "changed_times",
                    "changed_paths",
                    "changed_costs",
                )
            ]
            == [874, 682, 350, 584, 540, 0, 0, 0],
            "route totals",
        )
        if out:
            check(current == out, "profile sensitivity in a direct lift measurement")
        out = current
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--export",
        type=Path,
        help="write the exact embedded movement index to a new JSON file",
    )
    args = parser.parse_args()
    manifest()
    for name, flags in [("otp", []), ("field", ["--upstream", str(ROOT / "otp")])]:
        subprocess.run(
            [sys.executable, "-IB", str(ROOT / name / "replay.py"), *flags],
            cwd=ROOT / name,
            check=True,
        )
    data = view_data()
    html = (ROOT / "Viewer.html").read_text(encoding="utf8")
    check(
        html.count(TAG) == 1
        and json.loads(html.split(TAG)[1].split("</script>")[0]) == data,
        "viewer data",
    )
    if args.export:
        with args.export.open("x", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)
    print(
        "Both profiles agree on the 2,162 direct field movements. All viewer rows match."
    )
    print(
        "The patch recovered 2,148 directions and 4,262 endpoint labels, with no change to times."
    )


if __name__ == "__main__":
    main()
