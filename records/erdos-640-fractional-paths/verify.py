"""Build and replay the fractional path-coloring proof. Python 3.9+, git, elan and Lean are required."""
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
REQUIRED = ['fractional_paths', 'fractional_stage', 'step_fractional', 'raise_bound', 'chromatic_lower', 'path_union', 'fractional_lower', 'upper_terminal', 'small_end', 'choose_thin', 'iterate_decay', 'block_step', 'density_eq', 'spend_mass', 'normalized', 'Schedule.flex', 'Schedule.paint_leaf', 'several_live', 'several_slice', 'sample_schedule', 'accurate_of_sample', 'sampling', 'exp_adjusted', 'balanced', 'sparseAt_step', 'fiber_bound', 'allocate', 'insert_surplus', 'trace_path']
SOURCES = ['FractionalPaths']


def require(value, message):
    if not value:
        raise SystemExit("Check failed: " + message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path,
                        help="Use an existing Lake project with the pinned Mathlib build.")
    args = parser.parse_args()
    for line in (HERE / "LEAN.sha256").read_text().splitlines():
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
    with tempfile.TemporaryDirectory(prefix="verification-paths-") as tmp:
        work = Path(tmp)
        for name in [m + ".lean" for m in SOURCES] + ["AuditPaths.lean"]:
            shutil.copyfile(HERE / name, work / name)
        env["LEAN_PATH"] = os.pathsep.join([tmp] + lib)
        env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
        for name in SOURCES:
            print("Compiling " + name + ".lean", flush=True)
            run(lean, "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean", cwd=work)
            print("Replaying " + name + ".olean", flush=True)
            kernel = run(str(prefix / "bin" / "leanchecker"), "--verbose", name, cwd=work)
            require("replaying " + name in kernel, "kernel target " + name)
        audit = run(lean, "-j1", "-DwarningAsError=true", "AuditPaths.lean", cwd=work)
        print(audit)
        checks = re.findall(r"'PathSpan\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
        names = set()
        for name, deps in checks:
            require({a.strip() for a in deps.split(",")} <= AXIOMS, name)
            names.add(name)
        require(len(checks) == len(REQUIRED) and names == set(REQUIRED), "audit coverage")
        print("Kernel replay and all 29 axiom checks passed.")


if __name__ == "__main__":
    main()
