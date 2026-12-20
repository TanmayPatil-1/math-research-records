"""Offline integrity and report checks. Run verify.py to recheck the proof in Lean."""
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
from verify import ID, NAMES, SAFE, FCREV, MLREV, VER, require, sha, validate_source

root = Path(__file__).resolve().parent
proof = "Proof579.lean"
expected = {"README.md", "NOTE.md", "LICENSE", "NOTICE", "verify.py", "check_package.py",
            "local-verdict.json", "verified.json", proof}
expected_fc_source = "91436b46ceefc55ee5ca48493bffc4e65681feb8b29260917fea0e5955063386"
expected_license = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"


def check():
    lines = (root / "SHA256SUMS").read_text().splitlines()
    seen = set()
    for line in lines:
        part = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(part, "manifest entry")
        digest, name = part.groups()
        require(name in expected and name not in seen, "unexpected or duplicate path")
        seen.add(name)
        path = root / name
        require(path.is_file() and not path.is_symlink() and path.resolve() == path, "file " + name)
        require(sha(path) == digest, "sha256 mismatch for " + name)
    require(expected == seen, "manifest contents")
    require(sha(root / "LICENSE") == expected_license, "upstream license")
    src = root / proof
    validate_source(src)
    require(src.stat().st_size <= 512 * 1024, "submission size")
    require([p.relative_to(root).as_posix() for p in root.rglob("*.lean")] == [proof],
            "single Lean source")
    report = json.loads((root / "verified.json").read_text())
    require(report["success"] is True and report["target"] == ID, "replay target")
    require(report["sha256"] == sha(src), "replay source")
    require(report["formal_conjectures"] == FCREV and report["mathlib"] == MLREV, "revisions")
    require(report["source_of_statement"] == expected_fc_source, "upstream statement")
    require("version " + VER + "," in report["lean"], "version")
    for name in ("dependencies", "compile", "kernel", "audit"):
        require(report[name]["exit"] == 0, name)
    names = report["axioms"]
    require("Octa.octahedron_density" in names and "Octa.density" in names,
            "stronger theorem coverage")
    require(set(names) == set(NAMES), "audit coverage")
    for name in names:
        require(set(names[name]) <= SAFE, "unexpected axiom in " + name)
    require(set(names["OMA.disproof"]) == SAFE, "audit of the final theorem")
    verdict = json.loads((root / "local-verdict.json").read_text())
    require(verdict["sha256"] == sha(src) and verdict["file"] == "proofs/" + ID + ".lean", "checker source")
    require(verdict["guard"] and verdict["verdict"] == "accepted" and verdict["ok"],
            "local proof checker")
    require(verdict["problem"] == ID and verdict["decl"] == ID and verdict["kind"] == "open"
            and verdict["target"] == "type_of% @" + ID and verdict["type"] == "proof"
            and verdict["polarity"] == "disproof" and verdict["theorem"] == "OMA.disproof",
            "catalogue disproof")
    require(set(verdict["axioms"]) == SAFE, "checker axiom list")
    print(f"Integrity OK. {len(seen)} files, 1 proof, {len(names)} recorded axiom audits.")
    print("Kernel replay and local checker records match the checked source.")


if __name__ == "__main__":
    check()
