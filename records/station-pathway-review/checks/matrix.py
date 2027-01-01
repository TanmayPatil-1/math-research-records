"""Compare endpoint types, explicit levels, travel times and reading direction."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
sys.path[:0] = [str(HERE), str(PACKET / "fixtures"), str(PACKET)]

from build import json_bytes  # noqa: E402
from demo_source import archive, csv_table  # noqa: E402
from examples import compare, load, require  # noqa: E402
from station_review import review  # noqa: E402


# Every variant has the same stops and pathways. Only the levels member varies.
UPPER_INDEX = {
    "unit": "+.5",
    "above": "+.5" + ("0" * 44) + "1",
    "unavailable": None,
}
ROLES = ("Platform", "Parent", "Entrance", "Generic node", "Boarding area")
LEVEL_KEYS = ("", "L", "H")
TIMES = ("", "000", "1")
OTHER_MODES = (1, 2, 3, 4, 6, 7)
COUNTS = ("", "0", "-19", "+19")

# Index the row positions by hand, separately from the table constructor.
LOW = {1, 4, 7, 10, 13}
HIGH = {2, 5, 8, 11, 14}
QUALIFYING_ENDPOINTS = {7, 8, 10, 11, 13, 14}
TOTALS = {
    "unit": {"LANDING": 432, "STAIR_COUNT": 2},
    "above": {"LANDING": 432, "GAP": 84, "STAIR_COUNT": 2},
    "unavailable": {"STAIR_COUNT": 2},
}
ARCHIVE_HASHES = {
    "unit": "a22307930d16823b039953a8de758bee34ecd8db1b0a7e53de44d1d72ac55b86",
    "above": "8b4896d2d32b70c6070871ca78d8d441abf762e4bf6c43305aeace64a5481171",
    "unavailable": "c39cd4ca1bed675a08b2504fbd7a6e6a1756dfdcaeb33b5a9a85d9760e8cedd6",
}
EXPECTED_HASHES = {
    "unit": "0427f553da917522baba3c09d11f1b06a7213369a6d2d10bbcc2684d664b1b73",
    "above": "584e79757f5c821d383be6cc77c262167afaa43381666cdf71b05c387bb87942",
    "unavailable": "2a19ec5236f37aed22217eda393172ebd29e1665556c62c9d0e44cf628cb3f27",
}


def make_tables(variant):
    high = UPPER_INDEX[variant]
    stops = []
    for side, kind, level in product(("A", "B"), range(5), range(3)):
        pos = 3 * kind + level
        label = f"Fictional {side}, {ROLES[kind]} {level}"
        stops.append((f"{side}{pos:02d}", label, kind, LEVEL_KEYS[level]))

    pathways = []
    for i, j, t in product(range(15), range(15), range(3)):
        pathways.append((f"L{i:02d}-{j:02d}-{t}", f"A{i:02d}", f"B{j:02d}", 5, t % 2, TIMES[t], ""))
    for mode, k in product(OTHER_MODES, range(4)):
        pathways.append((f"M{mode}-{k}", "A07", "B08", mode, k % 2, "11", COUNTS[k]))

    columns = "pathway_id from_stop_id to_stop_id pathway_mode is_bidirectional traversal_time stair_count"
    members = [
        ("stops.txt", csv_table("stop_id stop_name location_type level_id", stops)),
        ("pathways.txt", csv_table(columns, pathways)),
    ]
    if high is not None:
        members.append(("levels.txt", csv_table("level_id level_index", [("L", "-0.5"), ("H", high)])))
    return archive(members)


def reference(variant):
    """Enumerate expected logical records independently of the reviewer or CSV parser."""
    def level(n):
        if variant == "unavailable":
            return ""
        if n in LOW:
            return "-0.5"
        if n in HIGH:
            return UPPER_INDEX[variant]
        return ""

    def finding(rule, number, name, i, j):
        return {
            "rule": rule,
            "record": number,
            "pathway_id": name,
            "from_stop_id": f"A{i:02d}",
            "to_stop_id": f"B{j:02d}",
            "from_level": level(i),
            "to_level": level(j),
        }

    rows = []
    if variant != "unavailable":
        # Each pair has three consecutive source records. The first two are untimed.
        for number in range(2, 677):
            pair, t = divmod(number - 2, 3)
            i, j = divmod(pair, 15)
            if i not in QUALIFYING_ENDPOINTS and j not in QUALIFYING_ENDPOINTS:
                continue
            name = f"L{i:02d}-{j:02d}-{t}"
            rows.append(finding("LANDING", number, name, i, j))
            opposite = (i in LOW and j in HIGH) or (i in HIGH and j in LOW)
            if variant == "above" and t != 2 and opposite:
                rows.append(finding("GAP", number, name, i, j))

    rows.append(finding("STAIR_COUNT", 681, "M2-0", 7, 8))
    rows.append(finding("STAIR_COUNT", 682, "M2-1", 7, 8))
    require(Counter(r["rule"] for r in rows) == TOTALS[variant], "Unexpected hand-counted rule totals.")
    return {
        "format": "station-review/1",
        "counts": {
            "stops": 30,
            "pathways": 699,
            "levels": 0 if variant == "unavailable" else 2,
            "stairs": 4,
            "elevators": 675,
        },
        "unavailable": ["levels.txt"] if variant == "unavailable" else [],
        "findings": rows,
    }


def check(directory):
    require(Fraction(UPPER_INDEX["unit"]) - Fraction("-0.5") == 1, "Unit index calibration.")
    require(Fraction(UPPER_INDEX["above"]) - Fraction("-0.5") == 1 + Fraction(1, 10**46),
            "Above-unit index calibration.")
    for name in UPPER_INDEX:
        source = make_tables(name)
        expected = reference(name)
        report = json_bytes(expected)
        require(sha256(source).hexdigest() == ARCHIVE_HASHES[name], "Fixture differs for " + name)
        require(sha256(report).hexdigest() == EXPECTED_HASHES[name], "Reference differs for " + name)
        path = directory / (name + ".zip")
        with path.open("xb") as f:
            f.write(source)
        with (directory / (name + ".expected.json")).open("xb") as f:
            f.write(report)
        compare(review(path), expected, name)
        print(f"Matched {name} with 699 pathways and {len(expected['findings'])} findings.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="keep three test ZIPs and references in a new directory")
    parser.add_argument("--case", choices=list(UPPER_INDEX), help="name of a case exported from the browser")
    parser.add_argument("--export", type=Path, help="local JSON report to compare")
    args = parser.parse_args()
    if bool(args.case) != bool(args.export):
        parser.error("--case and --export must be used together")
    if args.output:
        args.output.mkdir()
        check(args.output)
    else:
        with TemporaryDirectory(prefix="station-examples-") as tmp:
            check(Path(tmp))
    if args.export:
        require(args.export.is_file() and args.export.stat().st_size <= 1_048_576, "Choose a small report file.")
        compare(load(args.export), reference(args.case), args.case)
        print("The supplied export matched the complete reference.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit("Matrix check failed. " + str(exc))
