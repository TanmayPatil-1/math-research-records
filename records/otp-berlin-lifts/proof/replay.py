"""Recompile the closure coverage lemmas and run a fresh Lean kernel check."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    with tempfile.TemporaryDirectory(prefix="transfer") as name:
        for f in ("Coverage.lean", "lean-toolchain"):
            shutil.copyfile(HERE / f, Path(name) / f)

        def run(*args):
            p = subprocess.run(
                args,
                cwd=name,
                env=dict(os.environ, LEAN_PATH=name, LEAN_NUM_THREADS="1"),
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if p.returncode:
                raise RuntimeError(p.stdout)
            return p.stdout

        version = run("lean", "--version").strip()
        if "version 4.34.1," not in version:
            raise ValueError(version)
        print(version)
        logs = run(
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "-o",
            "Coverage.olean",
            "Coverage.lean",
        )
        for thm in ("Build.round", "Build.completeAtLimit", "preserveChoice", "firstOpen"):
            expected = (
                "propext, Quot.sound"
                if thm == "preserveChoice"
                else "propext, Classical.choice, Quot.sound"
            )
            line = f"'ClosureCoverage.{thm}' depends on axioms: [{expected}]"
            if line not in logs.splitlines():
                raise ValueError(logs)
            print(line)
        run("leanchecker", "--fresh", "-v", "Coverage")
        print("Fresh Lean kernel check passed for Coverage")


if __name__ == "__main__":
    main()
