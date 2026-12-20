"""Offline integrity check of the saved Erdős 774 formal results. No Lean execution."""
from pathlib import Path
import hashlib
import json
import sys

sys.dont_write_bytecode = True
from verify import DIGEST, FCREV, ID, MLREV, NAMES, SAFE, VER, validate_source

root = Path(__file__).resolve().parent
names = set("Count774.lean Target774.lean README.md LICENSE NOTICE verify.py check_package.py "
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
    validate_source()
    r = json.loads((root / "verified.json").read_text())
    check(r["success"] is True and r["target"] == ID and r["sha256"] == DIGEST, "proof targets")
    check(r["formal_conjectures"] == FCREV and r["mathlib"] == MLREV and
          "version " + VER + "," in r["lean"], "pinned dependencies")
    for name in ("OMAReductions.R_Erdos774_erdos_774_R2", "Count774"):
        for label in ("compile_", "kernel_"):
            check(r[label + name]["exit"] == 0, label + name)
    check(r["audit"]["exit"] == r["dependencies"]["exit"] == 0, "audit and dependencies")
    check(set(r["axioms"]) == set(NAMES) and len(NAMES) == 69 and "DissPart.remaining" in NAMES,
          "theorem names")
    for name, axioms in r["axioms"].items():
        check(set(axioms) <= SAFE, "axioms for " + name)
    local = json.loads((root / "local-verdict.json").read_text())
    check(local["local"] is True and local["formal_conjectures"] == FCREV, "local reports")
    for f, theorem, target in [
            ("Target774.lean", "OMA.R_Erdos774_erdos_774_R2.main", "type_of% @Erdos774.erdos_774"),
            ("Count774.lean", "OMA.solution", "OMA.R_Erdos774_erdos_774_R2.H2")]:
        d = local["checks"][f]
        check(d["theorem"] == theorem and d["sha256"] == DIGEST[f] and d["target"] == target, f)
        check(d["guard"] is True and d["ok"] is True and d["verdict"] == "accepted" and
              not d["errors"] and set(d["axioms"]) == set(r["axioms"][theorem]), "verdict " + f)
    check(local["checks"]["Count774.lean"]["prerequisite"] ==
          local["checks"]["Target774.lean"]["file"], "prerequisite")
    print("Checked", len(seen), "file hashes, 2 local verdicts and 69 saved axiom reports.")
    print("The reduction and counting proof leave H1 open. Run verify.py for a fresh Lean replay.")


if __name__ == "__main__":
    inspect()
