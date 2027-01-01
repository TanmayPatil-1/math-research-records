"""Verify the directions-only change offline or against freshly built OTP graphs."""

import argparse
import csv
import gzip
import hashlib
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import replay  # noqa: E402

server = replay.server
check = server.check
EVIDENCE = ROOT / "evidence"


def fresh(jdk, jar, work):
    check(server.digest(jar) == server.JAR_SHA, "OTP version")
    (work / "http").mkdir()
    (work / "derived").mkdir()
    for name, blob in replay.field.derived().items():
        (work / "derived" / name).write_bytes(blob)
    levels = server.compile_patch(jdk, jar, work, directions=True)
    stairs = server.compile_patch(jdk, jar, work, stairs=True)
    fixtures = json.loads((server.FIX / "cases.json").read_bytes())
    for scenario, case in fixtures.items():
        name = f"{scenario}-patched"
        graph = server.capture(jdk, jar, work, [levels, jar], name, case)
        server.serve(jdk, work, graph, name, case, [jar])
        if scenario in {"boston", "trace"}:
            server.serve(jdk, work, graph, scenario + "-both", case, [stairs, jar])


def check_choice(name, before, after):
    """Reconstruct the expected competing-lift reply by filling the two labels and direction."""
    data = json.loads(before)
    up = "-access-" in name
    ground = {"level": 0.0, "name": "Ground"}
    fourth = {"level": 4.0, "name": "Fourth"}
    rides = []
    for edge in data["data"]["planConnection"]["edges"]:
        for leg in edge["node"]["legs"]:
            for step in leg["steps"]:
                feature = step["feature"]
                if not feature or feature["__typename"] != "ElevatorUse":
                    continue
                check(
                    feature["verticalDirection"] == "UNKNOWN"
                    and feature["from"] is None
                    and feature["to"] is None,
                    "unexpected initial labels",
                )
                rides.append(leg["duration"])
                feature.update(
                    {
                        "verticalDirection": "UP" if up else "DOWN",
                        "from": ground if up else fourth,
                        "to": fourth if up else ground,
                    }
                )
    check(rides == [140 if up else 153], "competing lift access or exit duration")
    check(json.loads(after) == data, "unexpected response difference in " + name)


def expected():
    archive, _, _ = replay.archive()
    # Reuse the 40 Boston and four explicit-time replies byte for byte. The experimental
    # file slots "patched" and "both" now refer to the directions-only graph.
    bodies = {
        n: b
        for n, b in archive.items()
        if n.split("-")[1] in {"patched", "both"} and not n.startswith("choice-")
    }
    check(len(bodies) == 44, "Boston and explicit-time bodies")
    extra = json.loads(gzip.decompress((EVIDENCE / "directions.json.gz").read_bytes()))
    check(len(extra) == 4, "competing-lift replies")
    for name, text in extra.items():
        check(name.startswith("choice-patched-"), "case")
        check_choice(name, archive[name.replace("-patched-", "-release-")], text)
        bodies[name] = text.encode("utf-8")
    with (EVIDENCE / "directions.csv").open(encoding="utf-8") as source:
        rows = list(csv.DictReader(source))
    check(
        len(rows) == 48 and {r["response"] for r in rows} == bodies.keys(), "inventory"
    )
    for row in rows:
        check(
            hashlib.sha256(bodies[row["response"]]).hexdigest() == row["sha256"],
            "response digest",
        )
    windows = replay.budget.read_saved()
    for arm in ("patched", "both"):
        check(len(windows[arm]) == 301, "one-second inventory")
        check(
            {
                hashlib.sha256(b).hexdigest()
                for n, b in bodies.items()
                if n.startswith(f"boston-{arm}-access-chair-")
            }
            == set(windows[arm].values()),
            "window and sample digests",
        )
    print("PASS 48 saved HTTP digests including all four competing-lift controls")
    print(
        "PASS 44 shared bodies and four replies differing from release only in elevator metadata"
    )
    return bodies, windows


def compare(work, bodies, windows):
    check(
        {p.name: p.read_bytes() for p in (work / "http").glob("*.json")} == bodies,
        "fresh HTTP bodies",
    )
    for arm in ("patched", "both"):
        with (work / f"boston-{arm}-window.csv").open(encoding="utf-8") as source:
            rows = list(csv.reader(source))
        times = {f"{k[:2]}:{k[2:4]}:{k[4:]}": digest for k, digest in rows}
        check(len(rows) == 301 and times == windows[arm], "one-second responses")
    print(
        "PASS fresh directions-only build, 48 HTTP bodies and 602 whole-second comparisons"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jdk", type=Path)
    parser.add_argument("--jar", type=Path)
    args = parser.parse_args()
    if bool(args.jdk) != bool(args.jar):
        parser.error("supply both --jdk and --jar")
    replay.integrity()
    bodies, windows = expected()
    if args.jdk:
        with tempfile.TemporaryDirectory(prefix="directions-only-") as tmp:
            work = Path(tmp)
            fresh(args.jdk.resolve(), args.jar.resolve(), work)
            compare(work, bodies, windows)
    else:
        print("Offline verification only. Supply --jdk and --jar to rerun the servers.")


if __name__ == "__main__":
    main()
