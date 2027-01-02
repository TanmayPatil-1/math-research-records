"""Check isolated station directions from three pinned LandingLevels tables."""

import argparse
from collections import Counter
from contextlib import ExitStack
from decimal import Decimal, ROUND_HALF_UP
import csv
from hashlib import sha256
from io import TextIOWrapper
import json
import math
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from scope import SOURCES  # noqa: E402

JAVA = HERE / "IsolatedSteps.java"
SAVED = HERE / "isolated.json"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def table(z, name):
    with TextIOWrapper(z.open(name + ".txt"), encoding="utf-8-sig", newline="") as f:
        yield from csv.DictReader(f)


def point(stops, key):
    r = stops[key]
    if not r["stop_lat"] or not r["stop_lon"]:
        r = stops[r["parent_station"]]
    require(r["stop_lat"] and r["stop_lon"], key)
    return [key, r["stop_lat"], r["stop_lon"]]


def encode(fields):
    line = "\t".join(fields)
    require(
        line.count("\t") == len(fields) - 1 and "\n" not in line and "\r" not in line,
        fields[:3],
    )
    return (line + "\n").encode("utf8")


def directions(landing):
    for feed, (name, expected) in SOURCES.items():
        path = landing / name
        require(sha256(path.read_bytes()).hexdigest() == expected, name)
        with ZipFile(path) as z:
            stops = {r["stop_id"]: r for r in table(z, "stops")}
            for row in table(z, "pathways"):
                mode = row["pathway_mode"]
                if mode in ("4", "5"):
                    continue
                require(mode in ("1", "2", "6", "7"), mode)
                count = int(row["stair_count"] or 0)
                require(not count or mode == "2", row["pathway_id"])
                slope = float(row["max_slope"] or 0)
                a = point(stops, row["from_stop_id"])
                b = point(stops, row["to_stop_id"])
                for reverse in range(1 + int(row["is_bidirectional"])):
                    yield [
                        feed,
                        row["pathway_id"],
                        str(reverse),
                        mode,
                        *(b if reverse else a),
                        *(a if reverse else b),
                        row["length"] or "0",
                        row["traversal_time"] or "0",
                        str(-count if reverse else count),
                        str(-slope if reverse else slope),
                        row.get(
                            "reversed_signposted_as" if reverse else "signposted_as", ""
                        ),
                    ]


def classpath(file):
    entries = file.read_text(encoding="utf8").strip().split(os.pathsep)
    for entry in entries:
        path = Path(entry)
        require(
            path.is_absolute() and path.exists() and path.name != "test-classes", entry
        )
    return os.pathsep.join(entries)


def execute(jdk, cp, source, result):
    subprocess.run(
        [
            jdk / "bin/java",
            "-Xmx240m",
            "-XX:ActiveProcessorCount=1",
            "-cp",
            classpath(cp),
            "--source",
            "25",
            JAVA,
            source,
            result,
        ],
        check=True,
    )


def rounded(value, precision):
    """OTP rounds decimal coordinates to 7 places and step lengths to 2 places."""
    return float(Decimal(str(value)).quantize(precision, rounding=ROUND_HALF_UP))


def length(row):
    if float(row[10]) > 0:
        return float(row[10])
    # Independent haversine calculation of OTP's spherical fallback distance.
    coords = [
        math.radians(rounded(float(row[i]), Decimal("1e-7"))) for i in (5, 6, 8, 9)
    ]
    a, b, c, d = coords
    h = (
        math.sin((a - c) / 2) ** 2
        + math.cos(a) * math.cos(c) * math.sin((b - d) / 2) ** 2
    )
    return 2 * 6371010 * math.asin(math.sqrt(h))


def java_hex(value):
    """Match the spelling of Java Double.toHexString on these normal positive weights."""
    significand, power = value.hex().split("p")
    trimmed = significand.rstrip("0")
    if trimmed.endswith("."):
        trimmed += "0"
    return trimmed + "p" + str(int(power))


def observations(row):
    """Expected before and after traces. Every trial starts with an isolated edge."""
    metres = length(row)
    sec, count = int(row[11]), int(row[12])
    stair = row[3] == "2"
    sign = row[14]
    require(abs(float(row[13])) <= 0.083, "out-of-scope slope")
    elapsed = sec * 1000
    if not elapsed:
        elapsed = int((1000.0 * metres if metres > 0 else 400.0 * abs(count)) / 1.33)
    cost = elapsed / 1000.0
    plain = java_hex((cost * (4 if count else 2)) or 1.0)
    chair = java_hex((cost * (5000 if stair else 2)) or 1.0)
    distance = str(rounded(metres, Decimal("1e-2")))
    title = sign or "pathway"

    def result(instruction, flag):
        fields = list(row[:3])
        for weight in (plain, chair):
            fields.extend([str(elapsed), weight, distance, title, instruction, flag])
        return fields

    old = result("FOLLOW_SIGNS" if sign else "DEPART", "-")
    if not stair:
        return old, old
    direction = "UP" if count > 0 else "DOWN" if count < 0 else "UNKNOWN"
    return old, result("FOLLOW_SIGNS" if sign else "CONTINUE", direction)


FILES = ("links.tsv", "before.tsv", "after.tsv")


def record(stats, row, result):
    group = stats[row[0]]
    group["links"] += 1
    if row[3] != "2":
        group["controls"] += 1
        return
    group["stairs"] += 1
    group[result[8]] += 1
    group["signs"] += bool(row[14])
    group["positive_length"] += float(row[10]) > 0
    group["positive_time"] += int(row[11]) > 0
    group["zero_metres"] += float(result[5]) == 0
    require(int(result[3]) > 0, row[:3])


def reconstruct(landing, out=None):
    sums = {n: sha256() for n in FILES}
    stats = {feed: Counter() for feed in SOURCES}
    with ExitStack() as stack:
        files = {}
        if out:
            out.mkdir()
            for n in FILES:
                files[n] = stack.enter_context((out / n).open("xb"))
        for row in directions(landing):
            old, new = observations(row)
            record(stats, row, new)
            for label, fields in zip(FILES, (row, old, new), strict=True):
                data = encode(fields)
                sums[label].update(data)
                if files:
                    files[label].write(data)
    return {"feeds": stats, "sha256": {k: v.hexdigest() for k, v in sums.items()}}


def verify(landing, out=None):
    result = reconstruct(landing, out)
    require(
        result == json.loads(SAVED.read_bytes()),
        "different inputs or instruction traces",
    )
    counts = sum(result["feeds"].values(), Counter())
    require(counts["links"] == 135386 and counts["controls"] == 129834, counts)
    require(counts["stairs"] == 5552 and counts["signs"] == 460, counts)
    require(
        (counts["UP"], counts["DOWN"], counts["UNKNOWN"]) == (541, 541, 4470), counts
    )
    print(
        "Both profiles match both saved production traces. 5,552 directed stairs and 129,834 controls per profile.",
        flush=True,
    )
    print("541 up, 541 down, 4,470 unknown. All 460 stair signs retained.", flush=True)


def compare(expected, actual):
    with expected.open("rb") as refs, actual.open("rb") as answers:
        for i, ref in enumerate(refs, 1):
            if answers.readline() != ref:
                key = ref.decode("utf8").split("\t")[:3]
                raise ValueError(f"{expected.name} differs at line {i} for {key}")
        require(not answers.readline(), expected.name + " extra rows")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--landing", required=True, type=Path, help="extracted LandingLevels folder"
    )
    p.add_argument(
        "--out", type=Path, help="write all three reconstructed TSVs into a new folder"
    )
    p.add_argument("--jdk", type=Path, help="JDK 25 home for a fresh production run")
    p.add_argument(
        "--before-cp-file", type=Path, help="production classpath for mode.patch only"
    )
    p.add_argument(
        "--after-cp-file",
        type=Path,
        help="production classpath after the instruction patch",
    )
    args = p.parse_args()
    inputs = args.jdk, args.before_cp_file, args.after_cp_file
    if any(inputs) and not all(inputs):
        p.error("provide all three Java options together")
    if not args.jdk:
        verify(args.landing, args.out)
        return
    with TemporaryDirectory() as tmp:
        out = args.out or Path(tmp) / "expected"
        verify(args.landing, out)
        for cp, label in zip(inputs[1:], FILES[1:], strict=True):
            observed = Path(tmp) / label
            execute(args.jdk, cp, out / FILES[0], observed)
            compare(out / label, observed)
            print("Matched each field of", label, flush=True)


if __name__ == "__main__":
    main()
