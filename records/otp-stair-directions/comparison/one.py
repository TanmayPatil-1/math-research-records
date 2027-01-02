"""One reproducible GraphQL request. Optionally build an S5 graph and query a local OTP build."""

from argparse import ArgumentParser
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from live import inputs, require  # noqa: E402

CASE = "enter-000300817015-walk"
REFERENCE = "cb883c6168de0aa09777a1e37f3335ce10c90893f94f42488c0506445e037297"


def example(arm):
    data = HERE / "evidence" / (arm + "-normal.json.gz")
    return json.loads(gzip.decompress(data.read_bytes()))[CASE]


def render(observation):
    walk, train = observation["edges"][0]["node"]["legs"]
    print(
        f"Walk {walk['duration']:g} s, cost {walk['generalizedCost']}, S5 {train['start']['scheduledTime']}"
    )
    for item in walk["steps"]:
        feature = item["feature"] or {}
        text = feature.get("__typename", "")
        direction = feature.get("verticalDirection", "")
        print(
            f"{item['distance']:>4g} m  {item['streetName']}  {text} {direction}".rstrip()
        )


def records(engine, params, query):
    request = engine.canonical({"query": query, "variables": params[CASE]})
    files = {"request.json": request, "request.graphql": query.encode("utf-8")}
    for arm in ("before", "after"):
        files[arm + ".json"] = (
            json.dumps(example(arm), ensure_ascii=False, indent=2, sort_keys=True)
            + "\n"
        ).encode("utf-8")
    return files


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jdk", type=Path, help="trusted JDK 25 home")
    p.add_argument("--classpath-file", type=Path, help="OTP production classpath file")
    p.add_argument(
        "--expect",
        choices=("before", "after"),
        help="output to compare with a new server run",
    )
    p.add_argument(
        "--out", type=Path, help="export the example documents to a new directory"
    )
    args = p.parse_args()
    flags = [args.jdk, args.classpath_file, args.expect]
    if any(flags) and not all(flags):
        p.error("for a fresh run, specify --jdk, --classpath-file and --expect")
    archive = HERE.parent / "inputs/StairMode.zip"
    require(
        sha256(archive.read_bytes()).hexdigest() == REFERENCE, "unexpected fixture ZIP"
    )
    with TemporaryDirectory(prefix="s5-example-") as raw:
        tmp = Path(raw)
        with ZipFile(archive) as z:
            z.extractall(tmp)
        engine, params, query = inputs(tmp / "StairMode")
        files = records(engine, params, query)
        if args.out:
            args.out.mkdir()
            for name, body in files.items():
                (args.out / name).write_bytes(body)
        else:
            for name, body in files.items():
                require(
                    (HERE / "example" / name).read_bytes() == body,
                    "changed example " + name,
                )
        for arm in ("before", "after"):
            print(arm)
            render(example(arm))
        if args.jdk:
            cp = args.classpath_file.read_text(encoding="utf-8").strip()
            require(
                all(
                    Path(s).is_absolute()
                    and Path(s).exists()
                    and Path(s).name != "test-classes"
                    for s in cp.split(os.pathsep)
                ),
                "expected a complete production classpath",
            )
            graph = tmp / "run"
            graph.mkdir()
            with (
                patch.object(engine, "tests", lambda _: [(CASE, params[CASE])]),
                patch.object(engine, "QUERY", query),
            ):
                got = engine.buildserve(graph, "s5", args.jdk.resolve(), cp)
            require(got == {CASE: example(args.expect)}, "unexpected local response")
            print(
                "Both returned itineraries match the saved "
                + args.expect
                + " response."
            )


if __name__ == "__main__":
    main()
