"""Verify the saved evidence, with optional local OTP and React reruns."""

import argparse
import gzip
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "checks"))

import budget
import example
import field
import graph
import server
import verify

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"


def integrity():
    rows = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    names = set()
    for row in rows:
        expected, name = row.split("  ", 1)
        verify.check(name not in names, "duplicate manifest entry")
        names.add(name)
        verify.check(server.digest(ROOT / name) == expected, "file digest " + name)
    print(f"PASS {len(names)} package file digests")


def archive():
    def inflate(name):
        return gzip.decompress((EVIDENCE / (name + ".gz")).read_bytes())

    responses = {
        name: body.encode("utf-8")
        for name, body in json.loads(inflate("responses.json")).items()
    }
    probes = {name: inflate(name) for name in ("release.tsv", "signed.tsv")}
    probes["defaults.txt"] = (EVIDENCE / "defaults.txt").read_bytes()
    output = inflate("rendered.json")
    verify.check(
        hashlib.sha256(output).hexdigest()
        == "5a2fd63023acc7f50963eaf4395ce424a7e99b4550bb518ff6928b27f62c7cbc",
        "original React output",
    )
    return responses, output, probes


def render(modules, run):
    dependencies = json.loads((ROOT / "client/package.json").read_bytes())["dependencies"]
    for name, version in dependencies.items():
        actual = json.loads((modules / name / "package.json").read_bytes())
        verify.check(actual["version"] == version, f"expected {name} {version}")
    env = {
        "PATH": os.environ["PATH"],
        "STEP_NODE_MODULES": str(modules),
        "HOME": str(run),
        "TMPDIR": str(run),
        "TZ": "UTC",
    }
    out = run / "rendered.json"
    subprocess.run(
        ["node", str(ROOT / "client/render.mjs"), str(run / "http"), str(out)],
        env=env,
        cwd=run,
        check=True,
        timeout=100,
    )
    return out.read_bytes()


def write_set(directory, contents):
    directory.mkdir()
    for name, raw in contents.items():
        (directory / name).write_bytes(raw)


def execute(args, run, assets, saved):
    bodies, rendered, probes = saved
    if args.jdk:
        print("Rebuilding eight graphs and running twelve local servers", flush=True)
        server.replay(args.jdk, args.jar, run, assets)
        http = run / "http"
        verify.check(set(bodies) == {p.name for p in http.iterdir()}, "live HTTP inventory")
        for name, expected in bodies.items():
            verify.check((http / name).read_bytes() == expected, "HTTP body " + name)
        for name, expected in probes.items():
            verify.check((run / name).read_bytes() == expected, "graph probe " + name)
        graph.verify_builds(graph.build_summary(run), live=True)
        budget.verify_window(bodies, live=run)
        print(
            "PASS 96 fresh HTTP bodies and both graph probes match byte for byte", flush=True
        )
    else:
        run.mkdir()
        write_set(run / "http", bodies)
        write_set(run / "derived", assets)
        for name, data in probes.items():
            (run / name).write_bytes(data)
    write_set(run / "requests", verify.request_map())
    if args.modules:
        sys.stdout.flush()
        fresh = render(args.modules, run)
        verify.check(fresh == rendered, "React output differs")
        print("PASS fresh React output matches byte for byte")
    else:
        (run / "rendered.json").write_bytes(rendered)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", action="store_true", help="print the 09:02 walkthrough")
    parser.add_argument(
        "--out", type=Path, help="new directory for expanded evidence or rerun"
    )
    parser.add_argument("--jdk", type=Path, help="JDK 25 home for an OTP rerun")
    parser.add_argument("--jar", type=Path, help="OTP 2.10.0 shaded JAR, used with --jdk")
    parser.add_argument(
        "--modules", type=Path, help="node_modules for an isolated React rerun"
    )
    args = parser.parse_args()
    if bool(args.jdk) != bool(args.jar):
        parser.error("--jdk and --jar must be supplied together")
    for key in ("out", "jdk", "jar", "modules"):
        value = getattr(args, key)
        if value:
            setattr(args, key, value.resolve())
    if args.out and (args.out.exists() or args.out.is_relative_to(ROOT)):
        parser.error("choose a new output directory outside the packet")

    integrity()
    assets = field.derived()
    print("PASS generated street inputs and labelled GTFS control")
    saved = archive()
    bodies, rendered, probes = saved
    records, display, t = verify.verify(bodies, rendered)
    graph.verify_builds((EVIDENCE / "builds.csv").read_bytes())
    graph.verify_graphs(probes, t)
    budget.verify_window(bodies)
    example.explain(records, display, t, args.example)
    if args.out:
        execute(args, args.out, assets, saved)
        print("PASS expanded files saved in the requested directory")
    elif args.jdk or args.modules:
        with tempfile.TemporaryDirectory(prefix="otp-passenger-") as temp:
            execute(args, Path(temp) / "run", assets, saved)
    else:
        print("Saved evidence verified offline. No server or React process was started.")


if __name__ == "__main__":
    main()
