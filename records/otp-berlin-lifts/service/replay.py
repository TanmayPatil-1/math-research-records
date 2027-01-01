#!/usr/bin/env python3
"""Inspect the retained observations or reproduce them from local inputs."""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check import verify
from engine import AFTER, BEFORE, COMMIT, POLICIES, Engine, check_fixture
from project import digest, pack, require, select
from query import requests, run
from records import TABLES, normalize

HERE = Path(__file__).resolve().parent
EXPECTED = HERE / "evidence"
FIXTURE = HERE.parent / "fixture"


def integrity():
    filenames = set()
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(digest(HERE / name) == expected, "checksum " + name)
        filenames.add(name)
    require({"evidence/" + x for x in TABLES} <= filenames, "table checksums")


def classpath(args, name):
    path = getattr(args, name + "_cp_file")
    return (
        path.read_text(encoding="utf-8").strip()
        if path
        else getattr(args, name + "_cp")
    )


def compare(out):
    for name in TABLES:
        have = (out / name).read_bytes()
        want = (EXPECTED / name).read_bytes()
        if have != want:
            line = next(
                (
                    i
                    for i, (a, b) in enumerate(
                        zip(have.splitlines(), want.splitlines(), strict=False), 1
                    )
                    if a != b
                ),
                "end or line endings",
            )
            raise ValueError(f"changed output in {name}, line {line}")


def reproduce(args):
    print("Expected OTP base", COMMIT)
    work = args.out.resolve()
    work.mkdir(parents=True)
    engine = Engine(
        work, args.java, classpath(args, BEFORE), classpath(args, AFTER), args.fixture
    )
    feed = work / "service.gtfs.zip"
    print("Checking the local archive and retaining service-day trips.", flush=True)
    pack(feed, select(args.vbb))
    print("Projected GTFS SHA-256", digest(feed), flush=True)
    for variant in (BEFORE, AFTER):
        for policy in POLICIES:
            if policy == "permissive":
                graph = work / ("cost-" + variant)
            else:
                graph = engine.build(variant, policy, feed)
            run(
                engine,
                variant,
                graph,
                label=policy + "-" + variant,
                allow_trips=policy == "permissive",
            )
    out = normalize(work, args.fixture, work / "evidence")
    verify(out)
    compare(out)
    print("All normalized results and scope counts match the included tables.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    commands = ap.add_subparsers(dest="command", required=True)
    review = commands.add_parser(
        "verify", help="check the recorded cases without starting OTP"
    )
    review.add_argument(
        "--fixture", type=Path, help="also require the shared station files"
    )
    show = commands.add_parser(
        "request", help="print an actual JSON body without sending it"
    )
    show.add_argument(
        "name",
        nargs="?",
        default="platform.chair.standard",
        choices=[n for n, _, _ in requests()],
    )
    rerun = commands.add_parser(
        "run", help="build four graphs and run six loopback servers in series"
    )
    rerun.add_argument("--vbb", type=Path, required=True)
    rerun.add_argument(
        "--java", type=Path, required=True, help="JDK 25 Java executable"
    )
    rerun.add_argument("--fixture", type=Path, default=FIXTURE)
    rerun.add_argument(
        "--out", type=Path, required=True, help="new, private working directory"
    )
    for name in (BEFORE, AFTER):
        group = rerun.add_mutually_exclusive_group(required=True)
        group.add_argument(f"--{name}-cp", help="expanded local Java classpath")
        group.add_argument(
            f"--{name}-cp-file", type=Path, help="text file containing the classpath"
        )
    args = ap.parse_args()
    integrity()
    if args.command == "verify":
        if args.fixture or FIXTURE.is_dir():
            check_fixture(args.fixture or FIXTURE)
            print("Shared station fixture verified.")
        verify(EXPECTED)
    elif args.command == "request":
        q, v = next((q, v) for n, q, v in requests() if n == args.name)
        print(json.dumps({"query": q, "variables": v}, indent=2))
    else:
        reproduce(args)


if __name__ == "__main__":
    main()
