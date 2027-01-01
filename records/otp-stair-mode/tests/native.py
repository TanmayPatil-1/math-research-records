"""Verify regular OTP binaries after a full build, with no replacement Java classes."""

import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
FIELD = ROOT / "field"
sys.path.insert(0, str(FIELD))
import engine  # noqa: E402
import nearby  # noqa: E402
from project import check  # noqa: E402


def saved(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def run(folder, jdk, cp, variant):
    profile = "mode" if variant == "patched" else "original"
    fine = saved(FIELD / "sensitivity/replies.json.gz")
    receipt = {}
    base_tests = engine.tests

    def all_tests(extended):
        yield from base_tests(extended)
        for key, value in nearby.requests(extended):
            yield "fine-" + key, value

    for trace in (False, True):
        name = profile + ("-trace" if trace else "")
        primary = saved(FIELD / "evidence" / (name + ".json.gz"))
        reference = {**primary, **{"fine-" + k: v for k, v in fine[name].items()}}
        with patch.object(engine, "tests", all_tests):
            got = engine.buildserve(folder, variant, jdk, cp, trace=trace)
        (folder / (name + ".json.gz")).write_bytes(engine.compact(got))
        check(got.keys() == reference.keys(), name + " cases differ")
        diff = [key for key in reference if got[key] != reference[key]]
        check(not diff, f"{name}: {len(diff)} mismatches, first keys {diff[:6]}")
        receipt[name] = {
            "queries": len(got),
            "canonical_sha256": sha256(engine.canonical(got)).hexdigest(),
        }
        print(name, len(got), "complete replies matched", flush=True)
    check(sum(r["queries"] for r in receipt.values()) == 2283, "total")
    (folder / "replies.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf8"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jdk", type=Path, required=True)
    p.add_argument("--classpath-file", type=Path, required=True)
    p.add_argument("--variant", required=True, choices=["original", "patched"])
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    cp = a.classpath_file.read_text(encoding="utf-8").strip()
    check(
        all(Path(s).is_absolute() and Path(s).exists() for s in cp.split(os.pathsep)),
        "use an expanded absolute classpath",
    )
    target = a.out.resolve()
    check(not target.is_relative_to(ROOT), "choose a new workspace outside the packet")
    target.mkdir()
    run(target, a.jdk.resolve(), cp, a.variant)
