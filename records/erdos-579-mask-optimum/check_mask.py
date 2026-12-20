"""Offline integrity checks for the paired octahedron archive. No Lean execution."""
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from verify_mask import FCREV, ID, MLREV, MORE, NAMES, SAFE, VER, require, sha

root = Path(__file__).resolve().parent
base = root.parent / "erdos-579-octahedron"
files = {"MaskOptimum.lean", "README.md", "check_mask.py", "verify_mask.py", "verified-mask.json"}


def check():
    expected = {Path(name).name for name in files}
    for line in (root / "SHA256SUMS").read_text().splitlines():
        entry = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(entry is not None, "bad manifest row")
        digest, name = entry.groups()
        require(name in expected, "unexpected file or duplicate")
        expected.remove(name)
        path = root / name
        require(path.is_file() and not path.is_symlink() and sha(path) == digest, "hash " + name)
    require(not expected, "incomplete manifest")
    require([p.name for p in root.glob("*.lean")] == ["MaskOptimum.lean"], "source inventory")
    require(sha(base / "Proof579.lean") == "5d752e7808ec18d8780cef0cd630e226998907752d8566362db399e97dac165b",
            "base file")
    require(sha(base / "check_package.py") == "e5379679c5e10d5636c3c552f54d1cf03e48f38f8ddff3c1225f3f94f657f616", "base checker")
    require(sha(base / "verify.py") == "281b93e247ffcc9e61c89f40f33d75a8cb8d0f2c250e82705bf0595173d635ea", "base verifier")
    subprocess.run([sys.executable, "-B", "check_package.py"], cwd=base, check=True)
    rec = json.loads((root / "verified-mask.json").read_text())
    require(rec["success"] is True and rec["target"] == ID, "replay target")
    require(rec["sha256"] == sha(base / "Proof579.lean"), "base replay source")
    require(rec["extension_sha256"] == sha(root / "MaskOptimum.lean"), "extension replay source")
    require(rec["formal_conjectures"] == FCREV and rec["mathlib"] == MLREV, "dependencies")
    require(rec["source_of_statement"] == "91436b46ceefc55ee5ca48493bffc4e65681feb8b29260917fea0e5955063386",
            "catalogue")
    require("version " + VER + "," in rec["lean"], "Lean version")
    for label in ("dependencies", "compile", "kernel", "compile_mask", "kernel_mask", "audit"):
        require(rec[label]["exit"] == 0, label)
    deps = rec["axioms"]
    require(set(deps) == set(NAMES + MORE), "theorem coverage")
    require(len(deps) == len(NAMES + MORE), "duplicates")
    require({"Octa.octahedron_finite", "Octa.mask_optimum", "Octa.masked_octahedron"} <= set(MORE),
            "main results")
    for name, axioms in deps.items():
        require(set(axioms) <= SAFE, "unexpected axiom for " + name)
    print("Extension OK. Both Lean sources and", len(deps), "recorded axiom audits checked.")


if __name__ == "__main__":
    check()
