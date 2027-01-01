"""Confirm the three local builds and replay the loader and class inventory checks."""

import argparse
from pathlib import Path
import subprocess
import runpy

ROOT = Path(__file__).resolve().parent
V = runpy.run_path(str(ROOT / "verify.py"))
E = ROOT / "evidence"


def replay(jars, out):
    jars = jars.resolve()
    out = out.resolve()
    out.mkdir(parents=True)
    with V["ZipFile"](E / "runs.zip") as z:
        V["verify_builds"](z, jars)
    java = ["java", "-Xmx512m", "-XX:TieredStopAtLevel=1"]
    for arm, threads, expected in [
        ("baseline", 1, "original"),
        ("initial", 1, "initial"),
        ("candidate", 1, "candidate-1"),
        ("candidate", 3, "candidate-3"),
    ]:
        target = out / (expected + ".json")
        with (out / (expected + ".log")).open("wb") as log:
            subprocess.run(
                [
                    *java,
                    "-XX:ActiveProcessorCount=" + str(threads),
                    "-cp",
                    str(jars / (arm + ".jar")),
                    str(ROOT / "ObserveCoverage.java"),
                    str(target),
                    str(threads),
                    *map(str, V["FIXTURES"]),
                ],
                stdout=log,
                stderr=subprocess.STDOUT,
                check=True,
                timeout=180,
            )
        V["require"](
            V["load"](target.read_bytes()) == V["load"]((E / target.name).read_bytes()),
            "probe drift " + expected,
        )
        print(expected, "31 loader records matched")
    with (out / "production.tsv").open("wb") as result:
        subprocess.run(
            [
                *java,
                "-XX:ActiveProcessorCount=1",
                "-cp",
                str(jars / "candidate.jar"),
                str(ROOT / "MapCheck.java"),
            ],
            stdout=result,
            check=True,
            timeout=90,
        )
    V["require"](
        (out / "production.tsv").read_bytes() == (E / "production.tsv").read_bytes(),
        "production mapping changed",
    )
    print("231 validator/code pairs matched.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jars", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    replay(a.jars, a.out)
