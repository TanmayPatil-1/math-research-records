"""Offline consistency checks for Berlin. Fresh runs are optional and compared byte for byte."""

import argparse
import csv
import gzip
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "checks"))
import feeds  # noqa: E402
import journeys  # noqa: E402
import junit  # noqa: E402
import model  # noqa: E402
import project  # noqa: E402
import view  # noqa: E402
from model import check, EVIDENCE  # noqa: E402


def manifest():
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    items = {p: h for h, p in (s.split("  ", 1) for s in lines)}
    check(len(items) == len(lines) and "verify.py" in items, "invalid checksum list")
    for name, digest in items.items():
        p = ROOT / name
        check(
            p.resolve().is_relative_to(ROOT)
            and not p.is_symlink()
            and sha256(p.read_bytes()).hexdigest() == digest,
            name,
        )
    print("Checked", len(items), "file digests.", flush=True)


def reports():
    directory = EVIDENCE / "tests"
    expected = json.loads((directory / "results.json").read_bytes())
    for name, counts in {
        "baseline": (497, 0, 0, 0),
        "test-only": (29, 7, 0, 0),
        "patch": (506, 0, 0, 0),
        "reactor": (10368, 0, 0, 20),
    }.items():
        content = (directory / (name + ".csv")).read_bytes()
        actual = junit.totals(content)
        check(
            tuple(actual[k] for k in junit.FIELDS) == counts
            and all(expected[name][k] == v for k, v in actual.items()),
            name,
        )
        check(len(expected[name]["failed_cases"]) == actual["failures"], name)
        if name in ("patch", "reactor"):
            with (directory / (name + ".csv")).open(encoding="utf-8", newline="") as f:
                check(
                    [
                        r["tests"]
                        for r in csv.DictReader(f)
                        if r["suite"].endswith(
                            "DefaultRegularTransferGeneratorAlternativesTest"
                        )
                    ]
                    == ["29"],
                    "test class",
                )
    print(
        "Recorded JUnit results agree. 7 of 29 focused tests failed before, all 29 passed after."
    )
    print("Application reactor: 10,348 passed and 20 skipped.")


def compare(matrix=None, outages=None):
    for branch in ("before", "after"):
        src = EVIDENCE / branch
        if matrix:
            folder = matrix / branch
            for key in ("templates.csv", "crossing.tsv", "build.json"):
                check(
                    (folder / key).read_bytes() == (src / key).read_bytes(),
                    branch + " " + key,
                )
            check(
                (folder / "matrix.csv").read_bytes()
                == lzma.decompress((src / "matrix.csv.xz").read_bytes()),
                branch + " street matrix",
            )
            print(branch, "fresh graph and all 93,184 street results match.")
        if outages:
            folder = outages / branch
            check(
                (folder / "build.json").read_bytes()
                == (src / "connection-build.json").read_bytes(),
                branch + " two-trip graph",
            )
            check(
                gzip.decompress((folder / "outages.json.gz").read_bytes())
                == gzip.decompress((src / "outages.json.gz").read_bytes()),
                branch + " SIRI-FM replay",
            )
            print(branch, "all 22 fresh, normalized GraphQL results match.")


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix", type=Path, help="new output of checks/engine.py")
    parser.add_argument("--outages", type=Path, help="new output of checks/outages.py")
    parser.add_argument(
        "--lean",
        action="store_true",
        help="also recompile and check the proof with an installed Lean 4.34.1",
    )
    args = parser.parse_args()
    manifest()
    project.run()
    feeds.verify()
    reports()
    results = model.replay()
    check(
        results == json.loads((EVIDENCE / "counts.json").read_bytes()), "matrix totals"
    )
    print(
        "Reconstructed every ordered template. 6,176 missing transfers recovered across 93,184 cases."
    )
    journeys.replay()
    view.verify()
    compare(args.matrix, args.outages)
    sys.stdout.flush()
    subprocess.run(
        [sys.executable, "-IB", ROOT / "service/replay.py", "verify"],
        check=True,
        cwd=ROOT / "service",
    )
    if args.lean:
        subprocess.run(
            [sys.executable, "-IB", ROOT / "proof/replay.py"],
            check=True,
            cwd=ROOT / "proof",
        )
    print("Berlin checks complete.")


if __name__ == "__main__":
    run()
