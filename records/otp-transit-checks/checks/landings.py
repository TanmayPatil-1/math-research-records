"""Run the pinned landing probes with production classes from the combined patch."""

import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys


def run(args):
    root = args.landing.resolve() / "otp"
    output = args.out.resolve()
    cp = args.classpath_file.read_text(encoding="utf8").strip()
    entries = [Path(k) for k in cp.split(os.pathsep)]
    if not all(
        e.is_absolute() and e.exists() and e.name != "test-classes" for e in entries
    ):
        raise ValueError("use an expanded production classpath")
    if output.is_relative_to(root) or output.is_relative_to(
        Path(__file__).resolve().parents[1]
    ):
        raise ValueError("use a new folder outside the studies")
    output.mkdir()
    classes = output / "classes"
    classes.mkdir()
    sys.path.insert(0, str(root / "proof"))
    import prepare

    prepare.inputs(output / "inputs")
    java = args.jdk.resolve() / "bin"
    subprocess.run(
        [
            str(java / "javac"),
            "-J-Xmx384m",
            "-proc:none",
            "-encoding",
            "UTF-8",
            "-cp",
            cp,
            "-d",
            str(classes),
            str(root / "proof/StationReplay.java"),
            str(root / "proof/GraphQLReplay.java"),
        ],
        check=True,
        cwd=output,
    )
    results = {}
    for profile in ["direct", "mapped"]:
        base = root / "evidence"
        if profile == "mapped":
            base = base / "mapped"
        target = output / profile
        target.mkdir()
        with (target / "run.log").open("wb") as log:
            subprocess.run(
                [
                    str(java / "java"),
                    "-XX:ActiveProcessorCount=2",
                    "-Xmx512m",
                    "-Dfile.encoding=UTF-8",
                    "-cp",
                    str(classes) + os.pathsep + cp,
                    "StationReplay",
                    str(output / "inputs"),
                    str(target),
                ]
                + (["--mapped"] if profile == "mapped" else []),
                check=True,
                cwd=output,
                stdout=log,
                stderr=subprocess.STDOUT,
            )
        for key in ("api", "routes", "costs", "hops"):
            f = target / (key + ".csv")
            ref = base / ("after_" + key + ".csv")
            with f.open(encoding="utf8", newline="") as reader:
                n = sum(1 for _ in csv.DictReader(reader))
            result = {
                "rows": n,
                "sha256": sha256(f.read_bytes()).hexdigest(),
                "matches_standalone": ref.read_bytes() == f.read_bytes(),
            }
            print(profile, key, result, flush=True)
            results[profile + "/" + key] = result
    (output / "landing.json").write_text(
        json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf8"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jdk", type=Path, required=True)
    p.add_argument("--classpath-file", type=Path, required=True)
    p.add_argument(
        "--landing", type=Path, required=True, help="extracted LandingLevels directory"
    )
    p.add_argument("--out", type=Path, required=True)
    run(p.parse_args())
