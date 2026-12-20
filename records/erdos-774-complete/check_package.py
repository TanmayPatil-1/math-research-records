"""Offline integrity check of the saved Erdős 774 formal results. No Lean execution."""
from pathlib import Path
import hashlib
import json
import sys

sys.dont_write_bytecode = True
from verify import DIGEST, FCREV, ID, MLREV, NAMES, SAFE, VER, validate_source

root = Path(__file__).resolve().parent
names = set("Proof774.lean GUIDE.md README.md LICENSE NOTICE verify.py check_package.py "
            "verified.json local-verdict.json".split())


def check(test, description):
    if not test:
        raise SystemExit("Failed check for " + description)


def inspect():
    seen = set()
    for line in (root / "SHA256SUMS").read_text().splitlines():
        sig, name = line.split("  ", 1)
        check(name in names and name not in seen, "filename")
        check(hashlib.sha256((root / name).read_bytes()).hexdigest() == sig, "hash " + name)
        seen.add(name)
    check(seen == names, "manifest")
    validate_source(root / 'Proof774.lean')
    r = json.loads((root / "verified.json").read_text())
    check(r["success"] is True and r["target"] == ID and r["sha256"] == DIGEST, "proof targets")
    check(r["formal_conjectures"] == FCREV and r["mathlib"] == MLREV and
          "version " + VER + "," in r["lean"], "pinned dependencies")
    for label in ("dependencies", "compile", "kernel", "audit"):
        check(r[label]["exit"] == 0, label)
    check(set(r["axioms"]) == set(NAMES) and len(r["axioms"]) == len(NAMES) == 783 and
          {"OMA.solution", "OddDegree.selection", "Review774.raw", "Review774.cover"} <= set(NAMES),
          "theorem names")
    for name, axioms in r["axioms"].items():
        check(set(axioms) <= SAFE, "axioms for " + name)
    check(set(r["axioms"]["OMA.solution"]) == SAFE, "final axioms")
    local = json.loads((root / "local-verdict.json").read_text())
    check(local["local"] is True and local["formal_conjectures"] == FCREV, "local report")
    d = local["checks"]["Proof774.lean"]
    check(d["theorem"] == "OMA.solution" and d["sha256"] == DIGEST and
          d["target"] == "type_of% @" + ID and d["decl"] == d["problem"] == ID and
          d["polarity"] == "proof", "target")
    check(d["guard"] is True and d["ok"] is True and d["verdict"] == "accepted" and
          not d["errors"] and set(d["axioms"]) == set(r["axioms"]["OMA.solution"]), "verdict")
    print("Checked", len(seen), "file hashes, 1 local verdict and 783 saved axiom reports.")
    print("For a fresh Lean replay of the full argument, run verify.py as described in README.md.")


if __name__ == "__main__":
    inspect()
