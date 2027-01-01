"""Replay the Neuenhagen evidence and check the link to the proposed production change."""

import argparse
import csv
import gzip
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
TESTS = ROOT / "tests"
FIELD = ROOT / "field"
sys.path.insert(0, str(TESTS))
sys.path.insert(0, str(FIELD))
import control  # noqa: E402
import junit  # noqa: E402
from reconstruct import check, digest, rebuild  # noqa: E402


def manifest():
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    items = {p: h for h, p in (s.split("  ", 1) for s in lines)}
    check(len(items) == len(lines) and "verify.py" in items, "checksum list")
    for name, expected in items.items():
        p = ROOT / name
        check(
            p.resolve().is_relative_to(ROOT)
            and not p.is_symlink()
            and sha256(p.read_bytes()).hexdigest() == expected,
            name,
        )
    print("Checked", len(items), "file digests.", flush=True)


def field_controls():
    """Require a single source revision for the patch and both optional controls."""
    otp = json.loads((FIELD / "inputs/sources.json").read_bytes())["otp"]
    lookup = json.loads((ROOT / "patches/sources.json").read_bytes())
    inputs = {k: v["before"] for k, v in lookup.items() if "/src/main/java/" in k}
    check(
        otp["source_commit"]
        == control.COMMIT
        == "127720170ecc3486057053b4146a1c3be82bbdc0",
        "base revision",
    )
    check(
        len(inputs) == 2
        and control.SHA == inputs
        and all(otp["sources"][k] == h for k, h in inputs.items()),
        "field controls must use the patch base",
    )
    with TemporaryDirectory() as temp, ZipFile(ROOT / "patches/base.zip") as archive:
        root = Path(temp).resolve()
        for key, h in inputs.items():
            dst = (root / key).resolve()
            check(dst.is_relative_to(root), key)
            body = archive.read(key)
            check(digest(body) == h, key)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(body)
        for profile in ("original", "mode", "positive"):
            transformed = control.sources(root, profile)
            actual = {
                name: digest(s.encode("utf-8")) for name, s in transformed.items()
            }
            expected = (
                inputs
                if profile == "original"
                else otp["generated_control_sha256"][profile]
            )
            check(actual == expected, "field source transformation " + profile)
    print(
        "Both field controls regenerate from the unmodified sources in the patch archive.",
        flush=True,
    )


def reports():
    summaries = json.loads((TESTS / "results.json").read_bytes())
    for name, expected in {
        "test-only": (23, 3, 0, 0),
        "related": (54, 0, 0, 0),
        "reactor": (10363, 0, 0, 20),
    }.items():
        raw = (TESTS / (name + ".csv")).read_bytes()
        counts = junit.totals(raw)
        check(tuple(counts[k] for k in junit.FIELDS) == expected, name)
        check(all(summaries[name][k] == v for k, v in counts.items()), name)
        failed = summaries[name]["failed_cases"]
        check(len(set(failed)) == len(failed) == expected[1], name)
        check(all(".StairPathwayTest." in s for s in failed), name)
        focused = [
            r
            for r in csv.DictReader(io.StringIO(raw.decode()))
            if r["suite"].endswith(".StairPathwayTest")
        ]
        check(
            len(focused) == 1
            and tuple(int(focused[0][k]) for k in junit.FIELDS)
            == (4, expected[1], 0, 0),
            name,
        )
    print(
        "Recorded Java suites agree. Three regression failures before, all four pass after."
    )
    print("Patched application reactor has 10,343 passes and 20 skips.")


def canonical(obj):
    return (
        json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        + "\n"
    ).encode()


def receipt(obj):
    return {"queries": len(obj), "canonical_json_sha256": digest(canonical(obj))}


def compare(fresh=None):
    code = rebuild()
    overlay = json.loads((TESTS / "candidate.json").read_bytes())
    region = json.loads((TESTS / "nearby.json").read_bytes())
    check(overlay["base"] == "127720170ecc3486057053b4146a1c3be82bbdc0", "base")
    check(
        overlay["source_sha256"]
        == {k: digest(v) for k, v in code.items() if "/src/main/java/" in k},
        "Java control vs production",
    )
    print(
        "All four patched sources rebuilt. The two production classes match the isolated control."
    )
    with ZipFile(FIELD / "evidence/station-routes.zip") as archive:
        for kind, n in (("fixture", 112), ("s5", 126)):
            for method in ("direct", "mapped"):
                key = method + "-" + kind
                data = archive.read(f"{method}-mode-{kind}.csv")
                check(
                    overlay["stations"][key]
                    == {"queries": n, "csv_sha256": digest(data)},
                    key,
                )
                check(len(list(csv.DictReader(io.StringIO(data.decode())))) == n, key)
    print("Verified the four recorded station comparisons with 476 responses.")
    fine = json.loads(
        gzip.decompress((FIELD / "sensitivity/replies.json.gz").read_bytes())
    )
    for arm, profile in (("original", "original"), ("patched", "mode")):
        all_results = {}
        for suffix, n in (("", 1389), ("-trace", 12)):
            key = profile + suffix
            data = json.loads(
                gzip.decompress((FIELD / f"evidence/{key}.json.gz").read_bytes())
            )
            more = fine[key]
            check(len(data) == n and len(more) == 441, key)
            if profile == "mode":
                check(
                    overlay["http"][key] == receipt(data)
                    and region[key] == receipt(more),
                    key,
                )
            merged = {**data, **{"fine-" + k: v for k, v in more.items()}}
            check(len(merged) == n + 441, key)
            all_results[key] = {
                "queries": len(merged),
                "canonical_sha256": digest(canonical(merged)),
            }
            if fresh:
                file = fresh / arm / (key + ".json.gz")
                check(
                    canonical(json.loads(gzip.decompress(file.read_bytes())))
                    == canonical(merged),
                    str(file),
                )
        check(
            json.loads((TESTS / f"regular-{arm}.json").read_bytes()) == all_results, arm
        )
        print(
            arm, "regular build receipt agrees with 2,283 saved responses.", flush=True
        )
    if fresh:
        print("Fresh results match both sets of 2,283 responses.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fresh",
        type=Path,
        help="parent of original/ and patched/ output directories from tests/native.py",
    )
    args = parser.parse_args()
    if (ROOT / "SHA256SUMS").exists():
        manifest()
    field_controls()
    reports()
    compare(args.fresh)
    for folder, script, *extra in (
        ("field", "replay.py"),
        ("field", "nearby.py"),
        ("field", "test_replay.py"),
        ("release", "replay.py", "verify"),
    ):
        subprocess.run(
            [sys.executable, "-IB", script, *extra], cwd=ROOT / folder, check=True
        )
    print("PASS. Offline checks used saved responses. See NOTE.md for a new Java run.")
