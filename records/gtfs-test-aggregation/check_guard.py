"""Exercise the standalone Gradle guard against positive, negative and unavailable cases."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GOOD = "Every direct project request selected its own project."
WRONG = "AGGREGATION MISMATCH : | :processor:tests selected : | :tests"
MISSING = "No resolvable root aggregateTestReportResults configuration."
EMPTY = "No direct project requests in the root aggregate. No comparison made."
CASES = {
    "sample-before": (1, 6, WRONG, []),
    "sample-after": (0, 5, GOOD, ["-PremoveEmpty"]),
    "sample-distinct-group": (0, 6, GOOD, ["-PseparateGroup"]),
    "no-aggregation-plugin": (1, 0, MISSING, []),
    "no-direct-requests": (1, 0, EMPTY, []),
}


def parse(code, output, expected):
    wanted, n, reason, _ = expected
    if (
        code != wanted
        or reason not in output
        or (n and f"Direct project requests checked: {n}\n" not in output)
        or (wanted and GOOD in output)
        or output.count("AGGREGATION MISMATCH") != int(reason == WRONG)
    ):
        raise ValueError(
            f"Unexpected guard response {code} for {reason}.\n{output[-900:]}"
        )
    return {"exit": code, "requests": n, "message": reason}


def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--gradle", default="gradle")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    executable = shutil.which(args.gradle)
    if not executable:
        p.error("Use --gradle for Gradle 8.14.3")
    if args.out:
        args.out.mkdir(parents=True)
    records = {}
    for name, case in CASES.items():
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "probe"
            if name.startswith("sample-"):
                shutil.copytree(HERE / "minimal", root)
            else:
                root.mkdir()
                (root / "settings.gradle").write_text("rootProject.name = 'empty'\n")
                (root / "build.gradle").write_text(
                    ""
                    if name == "no-aggregation-plugin"
                    else "plugins { id 'test-report-aggregation' }\n"
                    "reporting { reports { testAggregateTestReport(AggregateTestReport) { testSuiteName = 'test' } } }\n"
                )
            env = os.environ.copy()
            env["JAVA_TOOL_OPTIONS"] = (
                env.get("JAVA_TOOL_OPTIONS", "") + " -XX:ActiveProcessorCount=1"
            )
            cmd = [
                str(Path(executable).resolve()),
                "--offline",
                "--max-workers=1",
                "--no-daemon",
                "--console=plain",
                "--no-configuration-cache",
                "--no-scan",
                "--init-script",
                str(HERE / "check-aggregation.gradle"),
                ":checkTestAggregation",
                *case[-1],
            ]
            result = subprocess.run(
                cmd,
                cwd=root,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if args.out:
                (args.out / (name + ".log")).write_text(result.stdout, encoding="utf-8")
            records[name] = parse(result.returncode, result.stdout, case)
            print(name, result.returncode, records[name]["message"], flush=True)
    if args.out:
        (args.out / "guard.json").write_text(
            json.dumps(records, indent=2, sort_keys=True) + "\n"
        )
    archived = HERE / "evidence/guard.json"
    if archived.exists() and json.loads(archived.read_bytes()) != records:
        raise ValueError("Saved guard cases differ")


if __name__ == "__main__":
    run()
