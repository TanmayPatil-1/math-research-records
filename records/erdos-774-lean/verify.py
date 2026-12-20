"""Check the Erdős 774 reduction and counting step in pinned Formal Conjectures."""
from pathlib import Path
from hashlib import sha256
import argparse
import datetime as dt
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
ID = "Erdos774.erdos_774.R2.H2"
FCREV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MLREV = "0df444a360eaa60ab8c11dca51a86af692955474"
VER = "4.33.1"
SAFE = {"propext", "Classical.choice", "Quot.sound"}
NAMES = [
    "OMA.R_Erdos774_erdos_774_R2.pass_to_sets",
    "OMA.R_Erdos774_erdos_774_R2.cancel_collision",
    "OMA.R_Erdos774_erdos_774_R2.dominant",
    "OMA.R_Erdos774_erdos_774_R2.main",
    "DissPart.kraft_pi",
    "DissPart.kraft_count",
    "DissPart.exp_two_le_one",
    "DissPart.exp_half_le_two",
    "DissPart.two_le_exp_one",
    "DissPart.exp_small_mul",
    "DissPart.exp_bound_of_bits",
    "DissPart.charge_codes",
    "DissPart.fiber_projection",
    "DissPart.unflip",
    "DissPart.flip_swap",
    "DissPart.flip_cancel",
    "DissPart.bitPrice_formula",
    "DissPart.bitPrice_one",
    "DissPart.bitPrice_sum",
    "DissPart.bit_overhead",
    "DissPart.spend_pos",
    "DissPart.spend_sum",
    "DissPart.spend_all",
    "DissPart.level_gap",
    "DissPart.highPrice_one",
    "DissPart.highPrice_le",
    "DissPart.lowPrice_bound",
    "DissPart.kraft_fees",
    "DissPart.shrink_slots",
    "DissPart.grow_slots",
    "DissPart.slot_control",
    "DissPart.shrink_entries",
    "DissPart.grow_entries",
    "DissPart.fee_slots_small",
    "DissPart.fee_items_large",
    "DissPart.fee_slots_large",
    "DissPart.fee_items_small",
    "DissPart.fee_side",
    "DissPart.choose_prices",
    "DissPart.room_in_bits",
    "DissPart.Valid.side_sub",
    "DissPart.key_inj",
    "DissPart.equal_rows",
    "DissPart.readCount_eq",
    "DissPart.read_level",
    "DissPart.read_balanced",
    "DissPart.equal_cross",
    "DissPart.single_atomic",
    "DissPart.diss_weights",
    "DissPart.atomic_cross",
    "DissPart.atomic_identifies",
    "DissPart.recover",
    "DissPart.row_eval",
    "DissPart.row_both",
    "DissPart.row_level",
    "DissPart.kraft_bill",
    "DissPart.billAt_formula",
    "DissPart.bill_secondary",
    "DissPart.bill_primary",
    "DissPart.volume_bound",
    "DissPart.volume_residue",
    "DissPart.bill_main_le",
    "DissPart.bill_le",
    "DissPart.projection_bound",
    "DissPart.ticket_fiber",
    "DissPart.forbid_tickets",
    "DissPart.complete_count",
    "OMA.solution",
    "DissPart.remaining"
]
DIGEST = {
    "Target774.lean": "b00cf8a2b9d77b084a78622c4f65833fe7655d89f8031554f16eed1753b27904",
    "Count774.lean": "b1b5f27c81e7af37b5e471dba22ebe53ad5c928f63833c8e7fc3bcae2c532cf8"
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
    require("theorem main : H1 → H2 → type_of% @Erdos774.erdos_774 :=" in (BASE/"Target774.lean").read_text(),
            "reduction target")
    require("theorem OMA.solution : OMA.R_Erdos774_erdos_774_R2.H2 :=" in (BASE/"Count774.lean").read_text(),
            "counting target")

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
        report["style_exception"] = "linter.style.moduleDocstring"
        modules = ("OMAReductions.R_Erdos774_erdos_774_R2", "Count774")
        for filename, module in zip(("Target774.lean", "Count774.lean"), modules):
            stem = module.replace(".", "/")
            path = work / (stem + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(BASE / filename, path)
            require(sha(path) == DIGEST[filename], "staged source")
            run("compile_" + module, [lean, "-j1", "-DwarningAsError=true",
                "-Dlinter.style.moduleDocstring=false", "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false", "-o", stem + ".olean", stem + ".lean"], work)
        for module in modules:
            replay = run("kernel_" + module, [str(prefix / "bin" / "leanchecker"), "--verbose", module], work)
            require("replaying " + module in replay, "kernel replay target " + module)
        audit = """import Count774
/-! The exact remaining implication and a dependency audit. -/
theorem DissPart.remaining :
    OMA.R_Erdos774_erdos_774_R2.H1 → type_of% @Erdos774.erdos_774 := by
  intro h
  exact OMA.R_Erdos774_erdos_774_R2.main h OMA.solution
""" + "".join("#print axioms " + t + "\n" for t in NAMES)
        (work / "Audit774.lean").write_text(audit)
        logs = run("audit", [lean, "-j1", "-DwarningAsError=true", "Audit774.lean"], work)
        checked = {}
        for name, text in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", logs):
            axioms = [a.strip() for a in text.split(",") if a.strip()]
            require(set(axioms) <= SAFE, "unexpected axiom for " + name)
            checked[name] = axioms
        for name in re.findall(r"'([^']+)' does not depend on any axioms", logs):
            checked[name] = []
        require(set(checked) == set(NAMES), "missing theorem audit")
        report["axioms"] = checked
    report.update(success=True, finished=timestamp())
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print("Reduction and counting step compiled, kernel replays succeeded and", len(checked), "declarations audited.")


if __name__ == "__main__":
    main()
