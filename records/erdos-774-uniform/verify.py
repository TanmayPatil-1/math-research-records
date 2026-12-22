"""Check the Erdős 774 reduction, both steps and their composition in pinned Formal Conjectures."""
from pathlib import Path
from hashlib import sha256
import argparse
import datetime as dt
import json
import os
import re
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
ID = "Erdos774.erdos_774"
FCREV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MLREV = "0df444a360eaa60ab8c11dca51a86af692955474"
VER = "4.33.1"
SAFE = {"propext", "Classical.choice", "Quot.sound"}
UNITS = {
    "OMAReductions.R_Erdos774_erdos_774_R2": "reductions/Erdos774.erdos_774.R2.lean",
    "Selection774": "proofs/Erdos774.erdos_774.R2.H1.lean",
    "Counting774": "proofs/Erdos774.erdos_774.R2.H2.lean",
    "Joined774": "Joined774.lean",
    "Uniform774": "Uniform774.lean"
}
DIGEST = {
    "reductions/Erdos774.erdos_774.R2.lean": "b00cf8a2b9d77b084a78622c4f65833fe7655d89f8031554f16eed1753b27904",
    "proofs/Erdos774.erdos_774.R2.H1.lean": "1fc62149032660b690021d00ea7a2ca0bcf4573727ee4b27277deb747541a440",
    "proofs/Erdos774.erdos_774.R2.H2.lean": "a2642e04f051d5f6cfe2332f63a91cc256cebff5cba7f9fb1bcd50557e52e3d0",
    "Joined774.lean": "611d5e4dd91cef5651fb4e3a52da41e705873d860b6237806ec611c74b924015",
    "Uniform774.lean": "6d0f2b72589e63f2e08ba5beda989a37a4db81d5926ccf72cef9795414169cf4"
}


def require(ok, why):
    if not ok:
        raise SystemExit("Failed: " + why)


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def timestamp():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")



def validate_source():
    for name in DIGEST:
        path = BASE / name
        require(sha(path) == DIGEST[name], "source hash " + name)
        require(not re.search(r"\b(?:sorry|admit|axiom|sorryAx|unsafe|native_decide|run_tac)\b", path.read_text()),
                "unexpected token in " + name)
    require("theorem main : H1 → H2 → type_of% @Erdos774.erdos_774 :=" in
            (BASE / next(iter(UNITS.values()))).read_text(), "reduction target")
    for i, key in enumerate(["Selection774", "Counting774"], 1):
        require(f"theorem OMA.solution : OMA.R_Erdos774_erdos_774_R2.H{i} :=" in
                (BASE / UNITS[key]).read_text(), "step target")

def region(module):
    src = (BASE / UNITS[module]).read_text()
    new = {"Selection774": "OMA.selection774", "Counting774": "OMA.counting774"}.get(module)
    if new:
        require(src.count("theorem OMA.solution ") == 1, module + " export")
        src = src.replace("theorem OMA.solution ", "theorem " + new + " ")
    return src

def declarations(src):
    stack = []
    for line in src.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif stack and line == "end " + stack[-1]:
            stack.pop()
        m = re.match(r"^(?:@\[simp\] )?theorem ([\w.']+)", line)
        if m:
            yield ".".join(stack + [m[1]])
    require(not stack, "unclosed namespace")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fc", type=Path, required=True, help="Formal Conjectures checkout with dependencies")
    ap.add_argument("--report", type=Path, default=Path("recheck.json"))
    ap.add_argument("--logs", type=Path, help="save local compiler output here")
    args = ap.parse_args()
    validate_source()
    root = args.fc.resolve()
    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    def query(*cmd):
        return subprocess.check_output(cmd, cwd=root, text=True, env=env).strip()
    require(query("git", "rev-parse", "HEAD") == FCREV, "Formal Conjectures revision")
    require(query("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD") == MLREV,
            "Mathlib revision")
    require(not query("git", "-C", ".lake/packages/mathlib", "status", "--porcelain",
                      "--untracked-files=no"), "modified Mathlib sources")
    lake_base = query("git", "show", "HEAD:lakefile.toml")
    oma = ('\n\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
           'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }')
    require((root / "lakefile.toml").read_text().strip() in (lake_base, lake_base + oma),
            "unexpected Lake configuration")
    require(not query("git", "status", "--porcelain", "--untracked-files=no", "--",
                      "FormalConjectures", "FormalConjecturesUtil", "FormalConjecturesForMathlib",
                      "lean-toolchain", "lake-manifest.json"), "modified dependency sources")
    require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VER,
            "Lean toolchain")
    prefix = Path(query("lean", "--print-prefix"))
    lean = str(prefix / "bin" / "lean")
    version = query(lean, "--version")
    require("version " + VER + "," in version, "Lean version")
    report = {"started": timestamp(), "target": ID, "sha256": DIGEST,
              "source_of_statement": sha(root / "FormalConjectures/ErdosProblems/774.lean"),
              "formal_conjectures": FCREV, "mathlib": MLREV, "lean": version}
    def run(label, cmd, cwd):
        print(timestamp(), label, flush=True)
        start = time.monotonic()
        run = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True)
        raw = run.stdout
        if args.logs:
            (args.logs / (label + ".log")).write_text(raw)
        if run.returncode:
            print(raw[-4800:], file=sys.stderr)
            raise SystemExit("Failure in " + label)
        report[label] = {"exit": run.returncode, "seconds": round(time.monotonic()-start, 2)}
        return raw
    run("dependencies", ["lake", "build", "FormalConjectures.ErdosProblems.«774»"], root)
    lib = query("lake", "env", "printenv", "LEAN_PATH")
    lib = os.pathsep.join(str((root / p).resolve()) for p in lib.split(os.pathsep) if p)
    with tempfile.TemporaryDirectory(prefix="verify774-") as tmp:
        work = Path(tmp)
        env.update(LEAN_PATH=tmp + os.pathsep + lib, PATH=str(prefix / "bin") + os.pathsep + env["PATH"])
        rename = {"Selection774": "OMA.selection774", "Counting774": "OMA.counting774"}
        report["staged"] = {}
        report["style_exception"] = "linter.style.moduleDocstring for the 3 checker files only"
        names = []
        for module in UNITS:
            stem = module.replace(".", "/")
            file = work / (stem + ".lean")
            file.parent.mkdir(parents=True, exist_ok=True)
            staged = region(module)
            file.write_text(staged)
            names.extend(declarations(staged))
            report["staged"][module] = {"sha256": sha(file), "new_export": rename.get(module)}
            run("compile_" + module, [lean, "-j1", "-s", "65520", "-DwarningAsError=true",
                *(["-Dlinter.style.moduleDocstring=false"] if "/" in UNITS[module] else []),
                "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                "-o", stem + ".olean", stem + ".lean"], work)
        require(len(names) == len(set(names)), "unexpected duplicate declaration")
        for name in ["OMA.solution", "OMA.selection774", "OMA.counting774", "Review774.raw"]:
            require(name in names, name)
        for module in UNITS:
            replay = run("kernel_" + module, [str(prefix / "bin" / "leanchecker"),
                         "--verbose", module], work)
            require("replaying " + module in replay, "kernel replay target " + module)
        audit = "import " + list(UNITS)[-1] + "\n\n/-! Axiom dependencies of all named Erdős 774 theorems. -/\n\n" + "".join(
            "#print axioms " + t + "\n" for t in names)
        (work / "Audit774.lean").write_text(audit)
        logs = run("audit", [lean, "-j1", "-DwarningAsError=true", "Audit774.lean"], work)
        checked = {}
        for name, text in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", logs):
            axioms = [a.strip() for a in text.split(",") if a.strip()]
            require(set(axioms) <= SAFE, "unexpected axiom for " + name)
            checked[name] = axioms
        for name in re.findall(r"'([^']+)' does not depend on any axioms", logs):
            checked[name] = []
        require(set(checked) == set(names), "missing theorem audit")
        report["axioms"] = checked
    report.update(success=True, finished=timestamp())
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print("All modules compiled, kernel replays succeeded and", len(checked), "declarations audited.")


if __name__ == "__main__":
    main()
