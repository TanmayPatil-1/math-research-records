"""Build and replay both the fractional path-coloring proof and its four-color extension. Python 3.9+, git, elan and Lean are required."""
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
REQUIRED = ['four_fractional_paths', 'path_union_four', 'SmallTwo.no_odd', 'walk_color', 'four_tower', 'tower_step', 'grid_raise', 'grid_link', 'grid_reservation', 'composite_accurate', 'mean_density', 'mask_density', 'masks_agree', 'density_product', 'avg_split', 'Wiring.extend_four', 'Wiring.paint_terminal', 'Wiring.paint_nodes', 'ownership', 'Wiring.map', 'Plan.route', 'Plan.with_one', 'Sealed.target', 'plan_exists', 'close_zone', 'label_sparse', 'forest_signs', 'one_join', 'Robust.extend', 'Robust.extra', 'Robust.on_pins', 'choose_thin', 'small_end', 'upper_terminal', 'sample_schedule', 'trace_path', 'several_slice', 'several_live', 'chromatic_lower', 'fractional_lower']
SOURCES = ['FractionalPaths', 'FourPaths']


def require(value, message):
    if not value:
        raise SystemExit("Check failed: " + message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path,
                        help="Use an existing Lake project with the pinned Mathlib build.")
    args = parser.parse_args()
    for line in (HERE / "FOUR.sha256").read_text().splitlines():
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
        for name in [m + ".lean" for m in SOURCES] + ["AuditFour.lean"]:
            shutil.copyfile(HERE / name, work / name)
        env["LEAN_PATH"] = os.pathsep.join([tmp] + lib)
        env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
        for name in SOURCES:
            print("Compiling " + name + ".lean", flush=True)
            run(lean, "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean", cwd=work)
            print("Replaying " + name + ".olean", flush=True)
            kernel = run(str(prefix / "bin" / "leanchecker"), "--verbose", name, cwd=work)
            require("replaying " + name in kernel, "kernel target " + name)
        audit = run(lean, "-j1", "-DwarningAsError=true", "AuditFour.lean", cwd=work)
        print(audit)
        checks = re.findall(r"'PathSpan\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
        names = set()
        for name, deps in checks:
            require({a.strip() for a in deps.split(",")} <= AXIOMS, name)
            names.add(name)
        require(len(checks) == len(REQUIRED) and names == set(REQUIRED), "audit coverage")
        print("Kernel replay and all 40 axiom checks passed.")


if __name__ == "__main__":
    main()
