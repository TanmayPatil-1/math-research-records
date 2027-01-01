"""Recompile and check all Haymarket modules in an isolated temporary directory."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = {
    "Atlas": (),
    "Snapshot": (),
    "Haymarket": ("normal", "detour"),
    "Outages": ("classify", "platformEssential", "exampleGap", "fourShortfalls"),
}


def run(cmd, folder, env):
    p = subprocess.run(
        cmd,
        cwd=folder,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if p.returncode:
        print(p.stdout)
        p.check_returncode()
    return p.stdout


def main():
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    subprocess.run(
        [sys.executable, "-IB", str(HERE.parent / "snapshot.py")], check=True
    )
    with tempfile.TemporaryDirectory(prefix="haymarket-") as tmp:
        folder = Path(tmp)
        env["LEAN_PATH"] = tmp
        shutil.copy(HERE / "lean-toolchain", folder)
        version = run(["lean", "--version"], folder, env)
        if "version 4.34.1," not in version:
            raise ValueError("Use Lean 4.34.1")
        print(version.strip())
        for name, theorems in MODULES.items():
            src = name + ".lean"
            shutil.copy(HERE / src, folder)
            out = run(
                ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", src],
                folder,
                env,
            )
            for thm in theorems:
                ax = (
                    "propext, Quot.sound"
                    if thm == "platformEssential"
                    else "propext, Classical.choice, Quot.sound"
                )
                line = f"'Haymarket.{thm}' depends on axioms: [{ax}]"
                if line not in out.splitlines():
                    raise ValueError(f"Unexpected axiom list for {thm}\n{out}")
                print(line)
        for name in MODULES:
            run(["leanchecker", "--fresh", "-v", name], folder, env)
            print("Fresh Lean kernel check passed for", name)
        print("All modules passed.")


if __name__ == "__main__":
    main()
