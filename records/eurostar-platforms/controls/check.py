#!/usr/bin/env python3
"""Review the #2262 examples with Python 3.10+ and the official v9.0.1 CLI.
All inputs are synthetic and local. No new GTFS download is performed.
"""

import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build_feeds import CASES, write

RELEASE_SHA256 = "59616efa88ea0abe83feb00bc961f925e7ac6ea5629bf5e0ca8a1cc6cc4e2ccb"
# First entry is the stock warning count. Other entries are warnings left by each proposal.
EXPECTED = {
    "rail": (2, 0, 0),
    "bus": (2, 0, 0),
    "detached": (2, 2, 2),
    "spare-coded": (1, 0, 1),
    "spare-uncoded": (1, 0, 0),
    "spare-correct": (0, 0, 0),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def raw(path):
    with zipfile.ZipFile(path) as z:
        require(len(set(z.namelist())) == len(z.namelist()), "Duplicate entry")
        return {k: z.read(k) for k in z.namelist()}


def rows(data):
    return list(csv.DictReader(io.StringIO(data.decode("utf-8-sig"), newline="")))


def one_change(a, b, file, key, ident, column, start, end):
    require(a.keys() == b.keys(), "File set changed")
    require([k for k in a if a[k] != b[k]] == [file], "Extra file difference")
    x, y = rows(a[file]), rows(b[file])
    require(
        len(x) == len(y) and [r[key] for r in x] == [r[key] for r in y],
        "Different records",
    )
    diffs = [(r[key], k, r[k], t[k]) for r, t in zip(x, y) for k in r if r[k] != t[k]]
    require(diffs == [(ident, column, start, end)], f"Unexpected differences {diffs}")
    offset = next(i for i, (u, v) in enumerate(zip(a[file], b[file])) if u != v)
    old, new = a[file], b[file]
    require(len(old) - len(new) in (0, 1), "Unexpected length change")
    cut = offset + 1 if len(old) == len(new) else offset
    require(old[offset + 1 :] == new[cut:], "More than one byte")
    return f"{file} {key}={ident} {column} {start!r} -> {end!r}"


def inspect(d):
    require(
        not {"location_groups.txt", "location_group_stops.txt", "locations.geojson"}
        & set(d),
        "This small checker handles the supplied non-Flex fixtures only",
    )
    s = {r["stop_id"]: r for r in rows(d["stops.txt"])}
    routes = {r["route_id"]: r["route_type"] for r in rows(d["routes.txt"])}
    trips = {r["trip_id"]: routes[r["route_id"]] for r in rows(d["trips.txt"])}
    served = {}
    for r in rows(d["stop_times.txt"]):
        served.setdefault(r["stop_id"], set()).add(trips[r["trip_id"]])
    require(
        [k for k, r in s.items() if r["location_type"] == "1"] == ["S"],
        "Not one station",
    )
    warnings = {
        k for k, r in s.items() if r["location_type"] in ("", "0") and k not in served
    }
    broad = set()
    narrow = set()
    for k in warnings:
        p = s[k]["parent_station"]
        if not (p and s[k]["platform_code"]):
            continue
        sibs = [j for j in served if j != k and s[j]["parent_station"] == p]
        if sibs:
            broad.add(k)
        if any(not s[j]["platform_code"] for j in sibs):
            narrow.add(k)
    return warnings, warnings - broad, warnings - narrow, served


def check_java(jar, feed, out):
    out.mkdir()
    cmd = [
        "java",
        "-XX:-UsePerfData",
        f"-Djava.io.tmpdir={out}",
        f"-Duser.home={out}",
        "-jar",
        str(jar),
        "--skip_validator_update",
        "--quiet",
        "--date",
        "2026-12-28",
        "-i",
        str(feed),
        "-o",
        str(out),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
    require(proc.returncode == 0, proc.stderr[-1800:])
    require(
        json.loads((out / "system_errors.json").read_text())["notices"] == [],
        "System errors",
    )
    r = json.loads((out / "report.json").read_text())
    require(r["summary"]["validatorVersion"] == "9.0.1", "Wrong CLI version")
    if not r["notices"]:
        return set()
    require(len(r["notices"]) == 1, "Extra notices")
    n = r["notices"][0]
    require(
        n["code"] == "stop_without_stop_time" and n["severity"] == "WARNING",
        "Wrong notice",
    )
    ids = {a["stopId"] for a in n["sampleNotices"]}
    require(
        len(ids) == len(n["sampleNotices"]) == n["totalNotices"],
        "Truncated or repeated notice",
    )
    return ids


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jar", type=Path, help="Path to the unmodified v9.0.1 CLI")
    a = p.parse_args()
    if a.jar:
        require(
            hashlib.sha256(a.jar.read_bytes()).hexdigest() == RELEASE_SHA256,
            "Unexpected CLI digest",
        )
    inputs = {k: HERE / "feeds" / (k + ".zip") for k in CASES}
    d = {k: raw(f) for k, f in inputs.items()}
    for x, y, table, key, ident, col, before, after in [
        ("rail", "bus", "routes.txt", "route_id", "L", "route_type", "2", "3"),
        ("bus", "detached", "stops.txt", "stop_id", "G", "parent_station", "S", ""),
        (
            "spare-coded",
            "spare-uncoded",
            "stops.txt",
            "stop_id",
            "G",
            "platform_code",
            "A",
            "",
        ),
        (
            "spare-correct",
            "spare-uncoded",
            "stop_times.txt",
            "trip_id",
            "x5",
            "stop_id",
            "T5",
            "T4",
        ),
    ]:
        print(
            "[MEASURED]",
            x,
            "vs",
            y,
            one_change(d[x], d[y], table, key, ident, col, before, after),
        )
    print("Warnings remaining (dash means none)")
    print(
        "case            " + ("v9.0.1" if a.jar else "model ") + "    broad*    narrow*"
    )
    with tempfile.TemporaryDirectory(dir=HERE) as td:
        for k, feed in inputs.items():
            temp = Path(td) / (k + ".zip")
            write(k, temp)
            require(
                temp.read_bytes() == feed.read_bytes(), "Fixture cannot be regenerated"
            )
            w, b, n, s = inspect(d[k])
            require(
                (len(w), len(b), len(n)) == EXPECTED[k], f"Unexpected counts for {k}"
            )
            expected_ids = (
                set()
                if k == "spare-correct"
                else ({"T5"} if k.startswith("spare") else {"T1", "T2"})
            )
            require(w == expected_ids, "Unexpected warning IDs")
            require(s["G"] == ({"2"} if k == "rail" else {"3"}), "Wrong mode at G")
            if k.startswith("spare"):
                require(
                    all(s["T" + str(i)] == {"2"} for i in range(1, 5)),
                    "Missing scheduled track",
                )
                (x5,) = [
                    r
                    for r in rows(d[k]["stop_times.txt"])
                    if r["trip_id"] == "x5" and r["stop_sequence"] == "1"
                ]
                require(
                    x5["stop_id"] == ("T5" if k == "spare-correct" else "T4"),
                    "Unexpected trip x5 call",
                )
                require(
                    s.get("T5", set()) == ({"2"} if k == "spare-correct" else set()),
                    "Unexpected T5 service",
                )
            if a.jar:
                require(check_java(a.jar, feed, Path(td) / k) == w, "Java ID mismatch")
            print(
                f"{k:15s} "
                + " ".join(
                    (",".join(sorted(g)) or "-").ljust(9) for g in (w, b, n)
                ).rstrip()
            )
    print("* Both proposed policies are simulations. Neither is enabled in v9.0.1.")
    print(
        "PASS with official CLI"
        if a.jar
        else "PASS for fixtures only. Add --jar for the actual CLI."
    )


if __name__ == "__main__":
    main()
