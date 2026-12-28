"""Read the page's actual exported bytes, replay its counts and test rejection paths."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PY = [sys.executable, "-IB", HERE/"verify_report.py"]


def run(file, code, *extra):
    p = subprocess.run(PY + [file, *extra], capture_output=True, text=True)
    if p.returncode != code:
        raise ValueError(f"unexpected exit {p.returncode} for {file}: {p.stderr[:180]}")
    if code == 2:
        if "Report rejected" not in p.stderr:
            raise ValueError("invalid report was not identified")
        return
    out = json.loads(p.stdout)
    if not out["reproduced"] or out["meets_21_target"]:
        raise ValueError("unexpected report result")
    return out


def main():
    with TemporaryDirectory() as temp:
        root = Path(temp)
        subprocess.run(["node", HERE/"test_audit.cjs", "--export", root], check=True)
        for name in ("published", "second", "inserted", "shift", "damaged"):
            f = root/(name+".report.json")
            result = run(f, int(name in ("shift", "damaged")), "--alphabet", "0123")
            if result["valid"] != (name not in ("shift", "damaged")) or result["source_checked"]:
                raise ValueError("wrong verdict")
        for name in ("shift", "damaged", "test24", "test48", "test96", "test128"):
            result = subprocess.run([sys.executable, "-IB", HERE/"verify_repair.py",
                                     root/(name+".original.json"), root/(name+".repair.json"), "--extract"],
                                    capture_output=True, check=True)
            if json.loads(result.stdout) != json.loads((root/(name+".kept.json")).read_bytes()):
                raise ValueError("wrong saved kept subset")
        print("PASS Python verification of all six JavaScript repair proofs and kept lists")
        good = root/"published.report.json"
        ok = run(good, 0, "--source", HERE/"published.json")
        if not ok["source_checked"] or ok["pairs"] != 190 or ok["minimum"] != 5:
            raise ValueError("source validation failed")
        run(good, 1, "--require-target")
        run(good, 2, "--source", HERE/"second.json")
        run(good, 2, "--alphabet", "3120")
        bad = root/"edited.json"
        for key, value in (("valid", 1), ("minimum", 5.0), ("conflicts", [[0, 1, 2]]),
                           ("pairTable", []), ("index_origin", False), ("histogram", {}),
                           ("checks", []), ("meets_21_target", True), ("extra", 0)):
            report = json.loads(good.read_bytes())
            report[key] = value
            bad.write_text(json.dumps(report))
            run(bad, 2)
        report = json.loads(good.read_bytes())
        report["pairTable"][0][2] += 1
        bad.write_text(json.dumps(report))
        run(bad, 2)
        bad.write_text('{"size":20,' + good.read_text()[1:])
        run(bad, 2)
    print("PASS JSON exports, independent Python replay, supplied source, target and deliberate alterations")


if __name__ == "__main__":
    main()
