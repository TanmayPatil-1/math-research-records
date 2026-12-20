"""Build and replay the chord proofs. Requires Python 3.9+, git, elan and Lean."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = ['p642_esp', 'random_matching_params', 'exists_dist_coloring', 'separated_charge', 'thin_join', 'walk_prefix', 'keeps_grow', 'good_grow', 'can_far', 'many_cells', 'can_round', 'many_rounds', 'trim_to_size', 'successor', 'supply', 'high_girth_boards', 'cycle_size', 'cycle_degree', 'chord_count', 'Thin.cycle_bound', 'Short.girth', 'dense', 'Thin.pull', 'LowDegree.pull', 'choose_ports', 'miss_bound', 'raw_total', 'raw_bound', 'scale_score', 'raise_score', 'get_network', 'sum_layers', 'edge_layers', 'one_port', 'project_left', 'project_right', 'weave_count', 'cycle_exit', 'projected_bounded', 'terminal_charge', 'block_charge', 'lift_arith', 'sum_copies', 'thin_weave', 'short_weave', 'LowDegree.weave', 'rich_next', 'rich_all', 'Thin.sparse', 'Score.fractional', 'Fractional.pull', 'Fractional.ordinary', 'abundant', 'Sparse.uneven', 'path_max', 'path_witness', 'Sparse.paths', 'Sparse.path', 'Sparse.cycle', 'few_chords', 'Uneven.no_regular']
SOURCES = ['FewChords', 'FractionalChords']


def require(value, message):
    if not value:
        raise SystemExit("Check failed: " + message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path,
                        help="Use an existing Lake project with the pinned Mathlib build.")
    args = parser.parse_args()
    for line in (HERE / "PROOF.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(Path(name).name == name, name)
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, name)
    root = (args.mathlib_project or HERE).resolve()
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")

    def run(*cmd, cwd=root):
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)
        if proc.returncode:
            print(proc.stdout)
            raise SystemExit("Command failed: " + str(cmd[0]))
        return proc.stdout.strip()

    if not args.mathlib_project and not (root / "lake-manifest.json").exists():
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
        run("lake", "update")
    mathlib = root / ".lake" / "packages" / "mathlib"
    require(run("git", "rev-parse", "HEAD", cwd=mathlib) == MATHLIB, "Mathlib revision")
    require(not run("git","status","--porcelain","--untracked-files=no",cwd=mathlib),
            "modified Mathlib sources")
    if not args.mathlib_project:
        imports = sorted(set(item for m in SOURCES for item in re.findall(
            r"^import (Mathlib\.\S+)", (HERE / (m + ".lean")).read_text(), re.M)))
        require(imports, "Mathlib imports")
        run("lake", "exe", "cache", "get", *imports)
    prefix = Path(run("lean", "--print-prefix"))
    lean = str(prefix / "bin" / "lean")
    version = run(lean, "--version")
    require("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
            "Lean version")
    print(version, flush=True)
    parts = run("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
    lib = [str((root / p).resolve()) for p in parts if p]
    with tempfile.TemporaryDirectory(prefix="verification-chords-") as tmp:
        work = Path(tmp)
        for name in [m + ".lean" for m in SOURCES] + ["AuditChords.lean"]:
            shutil.copyfile(HERE / name, work / name)
        env["LEAN_PATH"] = os.pathsep.join([tmp] + lib)
        env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
        for name in SOURCES:
            print("Compiling " + name + ".lean", flush=True)
            run(lean, "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean", cwd=work)
            print("Replaying " + name + ".olean", flush=True)
            kernel = run(str(prefix / "bin" / "leanchecker"), "--verbose", name, cwd=work)
            require("replaying " + name in kernel, "kernel target " + name)
        audit = run(lean, "-j1", "-DwarningAsError=true", "AuditChords.lean", cwd=work)
        print(audit)
        checks = re.findall(r"'Light\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
        names = set()
        for name, deps in checks:
            require({a.strip() for a in deps.split(",")} <= AXIOMS, name)
            names.add(name)
        require(len(checks) == len(REQUIRED) and names == set(REQUIRED), "audit coverage")
        print("Kernel replay and all 61 axiom checks passed.")


if __name__ == "__main__":
    main()
