#!/usr/bin/env python3
"""Optional local Java replay. Supply the v9.0.1 CLI JAR and the archived MBTA ZIP."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import subprocess
import tempfile

E = Path(__file__).resolve().parent / "evidence"


def check_digest(p, digest):
    with p.open("rb") as f:
        if file_digest(f, "sha256").hexdigest() != digest:
            raise ValueError(f"Input hash mismatch for {p.name}")


def project(data, fixture):
    def normalize(group):
        examples = group["sampleNotices"]
        if len(examples) != group["totalNotices"]:
            raise ValueError("truncated notice group")
        return (group["code"], group["severity"], group["totalNotices"],
                sorted(json.dumps(x, sort_keys=True) for x in examples))
    return sorted(normalize(g) for g in data["notices"]
                  if fixture or g["code"] == "stop_without_stop_time" or g["severity"] == "ERROR")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jar", type=Path)
    parser.add_argument("--mbta-zip", type=Path)
    args = parser.parse_args()
    src = json.loads((E/"sources.json").read_bytes())
    expected = json.loads((E/"validator.json").read_bytes())
    check_digest(args.jar, src["cli"]["digest"].removeprefix("sha256:"))
    feeds = {"fixture": E/"fixture_cross_mode_2262.zip", "eurostar": E/"eurostar.zip"}
    if args.mbta_zip:
        feeds["mbta"] = args.mbta_zip
    env = {k: v for k, v in os.environ.items() if k not in
           ("JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS", "CLASSPATH")}
    with tempfile.TemporaryDirectory() as work:
        for key, feed in feeds.items():
            check_digest(feed, src["fixture_sha256"] if key == "fixture" else src[key]["static"]["sha256"])
            out = Path(work) / key
            proc = subprocess.run(["java", "-Xmx4096m", "-XX:-UsePerfData", "-Duser.home=" + work,
                                   "-Djava.io.tmpdir=" + work, "-jar", str(args.jar.resolve()),
                                   "--skip_validator_update", "-t", "2", "-d", "2026-12-29",
                                   "-i", str(feed.resolve()), "-o", str(out)],
                                  cwd=work, env=env, capture_output=True, timeout=240)
            if proc.returncode:
                raise RuntimeError(proc.stderr[-2500:].decode(errors="replace"))
            if json.loads((out/"system_errors.json").read_bytes())["notices"]:
                raise ValueError(key + " internal validator error")
            report = json.loads((out/"report.json").read_bytes())
            for field in ["validatorVersion", "dateForValidation"]:
                if report["summary"][field] != expected[key][field]:
                    raise ValueError("validator version or date drift")
            if project(report, key == "fixture") != project(expected[key], key == "fixture"):
                raise ValueError(key + " result differs from saved groups")
            print(key, "PASS", [(a, c) for a, _, c, _ in project(report, key == "fixture")])


if __name__ == "__main__":
    main()
