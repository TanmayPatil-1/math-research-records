#!/usr/bin/env python3
"""Verify the archived evidence offline or rebuild the pinned OpenTripPlanner sources."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "proof"))

from build import EVIDENCE, build, patches, validate
from local import prepare_local
from prepare import check, digest, inputs, read
from reports import ADJACENT, FEEDS, FOCUS, VALIDATOR
from verify import field_summary, profile_summary, traces


def inventory():
    manifest = ROOT / "MANIFEST.sha256"
    hashes = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        check(name not in hashes, "duplicate manifest row")
        hashes[name] = expected
    actual = {
        p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in ROOT.rglob("*")
        if p.is_file() and p != manifest and "__pycache__" not in p.parts
    }
    mismatches = [k for k in set(hashes) | set(actual) if hashes.get(k) != actual.get(k)]
    check(not mismatches, "manifest mismatch " + str(sorted(mismatches)))
    print(f"Verified {len(actual)} files", flush=True)


def reports():
    metadata = json.loads((EVIDENCE / "build.json").read_bytes())
    check(
        metadata["javap_public_s"] == digest((EVIDENCE / "public-api.txt").read_bytes())
        and metadata["focus"] == FOCUS
        and metadata["adjacent"] == ADJACENT,
        "build metadata",
    )
    focused = json.loads((EVIDENCE / "focus.json").read_bytes())
    for variant in ("after", "experimental"):
        runs = metadata["variants"][variant]
        check(
            runs["test_only"]["maven"] == "FAILURE"
            and all(runs[k]["maven"] == "SUCCESS" for k in ("fixed", "adjacent", "formatting"))
            and runs["adjacent"]["modules_with_zero_checkstyle_violations"] == 17,
            "build outcomes",
        )
        red = focused[variant]["test_only"]
        fixed = focused[variant]["fixed"]
        check(
            red["counts"] == dict(tests=5, failures=2, errors=0, skipped=0)
            and fixed["counts"] == dict(tests=5, failures=0, errors=0, skipped=0)
            and red["cases"].keys() == fixed["cases"].keys()
            and all(v == "passed" for v in fixed["cases"].values())
            and len(fixed["cases"]) == 5,
            "unexpected focused test summary",
        )
        failures = [v for v in red["cases"].values() if v != "passed"]
        check(len(failures) == 2, "unexpected initial failures")
        if variant == "after":
            check(all("but was empty" in v for v in failures), "unexpected failure cause")
    suites = list(read((EVIDENCE / "adjacent.csv").read_bytes()))
    check(
        len(suites) == 99
        and sum(int(row["tests"]) for row in suites) == 704
        and all(row[f] == "0" for row in suites for f in ("errors", "failures", "skipped")),
        "adjacent suites",
    )
    full = list(read((EVIDENCE / "reactor.csv").read_bytes()))
    totals = {
        field: sum(int(r[field]) for r in full)
        for field in ("tests", "skipped", "failures", "errors")
    }
    expected = metadata["proposed_reactor"]
    check(
        totals == dict(tests=10361, skipped=20, failures=0, errors=0)
        and totals["tests"] - totals["skipped"] == expected["passed"]
        and len(full) == expected["suites"]
        and len({(r["module"], r["suite"]) for r in full}) == len(full)
        and all(row in full for row in suites),
        "application reactor suites",
    )
    validation = json.loads((EVIDENCE / "validator.json").read_bytes())
    check(sorted(validation) == sorted(FEEDS), "synthetic validator inputs")
    for name, summary in validation.items():
        check(
            summary["feed"] == digest((ROOT / (name + ".zip")).read_bytes())
            and summary["validatorJarSha256"] == VALIDATOR
            and summary["dateForValidation"] == "2027-01-01"
            and not summary["systemErrors"]
            and all(m["severity"] == "WARNING" for m in summary["notices"]),
            "validator record " + name,
        )
    print("Checked archived JUnit and validator records", flush=True)


def offline(work):
    inventory()
    patches(work)
    reports()
    folder = work / "inputs"
    tables = inputs(folder)
    tables.update(traces(folder, EVIDENCE))
    tables["field.csv"] = field_summary(EVIDENCE, tables)
    for name, regenerated in tables.items():
        check(regenerated == (EVIDENCE / name).read_bytes(), "derived table " + name)
    mapped = EVIDENCE / "mapped"
    other = traces(folder, mapped, speed=1.0)
    other["field.csv"] = field_summary(mapped, other)
    for name, regenerated in other.items():
        check(regenerated == (mapped / name).read_bytes(), "mapped table " + name)
    check(
        profile_summary(EVIDENCE) == (EVIDENCE / "profiles.csv").read_bytes(),
        "cross-profile comparisons",
    )
    for stage in ("before", "after", "experimental"):
        name = stage + "_hops.csv"
        check(
            (mapped / name).read_bytes() == (EVIDENCE / name).read_bytes(),
            "request changed a lift traversal",
        )
    totals = list(read(tables["queries.csv"]))
    lifts = list(read(tables["elevators.csv"]))
    n = sum(int(r["queries"]) for r in totals)
    m = sum(int(r["directions"]) for r in lifts)
    print(
        f"Recomputed {m:,} lift movements and {n:,} searches per build "
        "for three builds and two request profiles",
        flush=True,
    )
    return folder


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scratch", type=Path, help="existing workspace for temporary files")
    parser.add_argument("--source", type=Path, help="pinned upstream tarball or Git checkout")
    parser.add_argument("--offline", action="store_true", help="pass -o to Maven")
    parser.add_argument("--experimental", action="store_true", help="also build the timing trial")
    parser.add_argument(
        "--mapped", action="store_true",
        help="also run the application's wheelchair RouteRequest through the street request mapper",
    )
    parser.add_argument("--adjacent", action="store_true", help="repeat 704 related tests")
    parser.add_argument(
        "--single-fork-reactor", action="store_true",
        help="repeat all default application reactor tests on the proposed patch with one fork",
    )
    parser.add_argument("--validator", type=Path, help="MobilityData GTFS Validator 9.0.1 CLI JAR")
    parser.add_argument("--local-station", type=Path, help="local GTFS ZIP to probe separately")
    parser.add_argument("--station-results", type=Path, help="new folder for local CSVs")
    args = parser.parse_args()
    if args.local_station is not None or args.station_results is not None:
        if not args.local_station or not args.station_results:
            parser.error("supply --local-station and --station-results together")
        if args.station_results.exists() or args.station_results.resolve().is_relative_to(ROOT):
            parser.error("choose a new --station-results folder outside the packet")
    needs_source = (
        args.offline or args.experimental or args.adjacent or args.mapped
        or args.single_fork_reactor or args.local_station
    )
    if needs_source and not args.source:
        parser.error("Maven options require --source")
    for key in ("source", "validator", "scratch", "local_station", "station_results"):
        value = getattr(args, key)
        if value:
            setattr(args, key, value.expanduser().resolve())
    return args


def main():
    args = arguments()
    with TemporaryDirectory(prefix="otp-levels-", dir=args.scratch) as name:
        work = Path(name)
        folder = offline(work)
        if args.validator:
            validate(args, work)
        local = None
        if args.local_station:
            local = work / "local-input", work / "local-results"
            prepare_local(args.local_station, local[0])
            local[1].mkdir()
        if args.source:
            build(args, work / "proposed", folder, "after", local)
            if args.experimental:
                build(args, work / "timing", folder, "experimental", local)
        if local:
            shutil.copytree(local[1], args.station_results)
    print("Verification complete")


if __name__ == "__main__":
    main()
