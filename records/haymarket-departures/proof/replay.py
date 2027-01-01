"""Recompile the transfer timing lemmas and run a fresh Lean kernel check."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    with tempfile.TemporaryDirectory(prefix="transfer") as name:
        for f in ("Transfer.lean", "lean-toolchain"):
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
            "Transfer.olean",
            "Transfer.lean",
        )
        for thm in ("changesIff", "allMinutes", "twoLengths", "onePerArrival"):
            expected = (
                "propext, Quot.sound"
                if thm in {"changesIff", "onePerArrival"}
                else "propext, Classical.choice, Quot.sound"
            )
            line = f"'Transfer.{thm}' depends on axioms: [{expected}]"
            if line not in logs.splitlines():
                raise ValueError(logs)
            print(line)
        run("leanchecker", "--fresh", "-v", "Transfer")
        print("Fresh Lean kernel check passed for Transfer")


if __name__ == "__main__":
    main()
