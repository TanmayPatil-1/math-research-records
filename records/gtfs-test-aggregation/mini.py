"""Show how an empty peer shadows processor tests using only Gradle's shipped libraries."""

import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = (
    ("original", ["-PfailProbe"], 0, 1, 0),
    ("separate-group", ["-PfailProbe", "-PseparateGroup"], 1, 2, 1),
    ("fixed", ["-PfailProbe", "-PremoveEmpty"], 1, 2, 1),
    ("clean", ["-PremoveEmpty"], 0, 2, 0),
)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def table(dest):
    index = dest / "build/reports/tests/test/aggregated-results/index.html"
    require(index.exists(), "Aggregate HTML not found")
    return [
        int(n)
        for n in re.findall(
            r'<div class="counter">(\d+)</div>', index.read_text(encoding="utf-8")
        )[:3]
    ]


def parse_choices(lines):
    selected = {}
    for line in lines.splitlines():
        m = re.fullmatch(
            r"SELECTION project (:[^ ]+) => project (:[^ ]+)", line.strip()
        )
        if m:
            key, value = m.groups()
            require(
                selected.setdefault(key, value) == value,
                "conflicting selection for " + key,
            )
    return selected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--gradle", default="gradle", help="Gradle 8.14.3 binary")
    p.add_argument("--out", type=Path, help="new directory for raw logs and results")
    args = p.parse_args()
    executable = shutil.which(args.gradle)
    require(executable, "Set --gradle to Gradle 8.14.3")
    executable = str(Path(executable).resolve())
    if args.out:
        args.out.mkdir(parents=True)
    results = {}
    for tag, options, code, count, failed in CASES:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "mini"
            shutil.copytree(HERE / "minimal", target)
            env = os.environ.copy()
            env["JAVA_TOOL_OPTIONS"] = (
                env.get("JAVA_TOOL_OPTIONS", "") + " -XX:ActiveProcessorCount=1"
            )
            cmd = [
                executable,
                "--offline",
                "--no-daemon",
                "--console=plain",
                "--no-scan",
                "--max-workers=1",
                "--continue",
                "showSelection",
                "testAggregateTestReport",
                *options,
            ]
            run = subprocess.run(
                cmd,
                cwd=target,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                env=env,
                text=True,
            )
            if args.out:
                (args.out / (tag + ".log")).write_text(run.stdout, encoding="utf-8")
            require(
                run.returncode == code,
                f"{tag} unexpected exit code {run.returncode}\n{run.stdout[-600:]}",
            )
            selected = parse_choices(run.stdout)
            require(
                selected.get(":processor:tests")
                == (":tests" if tag == "original" else ":processor:tests"),
                tag,
            )
            require(
                selected.get(":processor:notices:tests") == ":processor:notices:tests",
                tag,
            )
            require(("ControlTest > separateGroupRuns PASSED" in run.stdout), tag)
            require(
                ("ProbeTest > processorSchemaRuns FAILED" in run.stdout)
                == bool(failed),
                tag,
            )
            require(
                ("ProbeTest > processorSchemaRuns PASSED" in run.stdout)
                == (tag == "clean"),
                tag,
            )
            require(table(target) == [count, failed, 0], tag + " aggregate summary")
            results[tag] = {
                "choices": selected,
                "exit": code,
                "tests": count,
                "failed": failed,
                "skipped": 0,
            }
            print(tag, code, selected[":processor:tests"], count, failed, flush=True)
    if args.out:
        (args.out / "mini.json").write_text(
            json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
    stored = HERE / "evidence" / "mini.json"
    if stored.exists():
        require(json.loads(stored.read_text()) == results, "Saved outcomes differ")


if __name__ == "__main__":
    main()
