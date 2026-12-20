"""Check and replay the Erdős 579 submission in pinned Formal Conjectures."""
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
ID = "Erdos579.erdos_579"
FCREV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MLREV = "0df444a360eaa60ab8c11dca51a86af692955474"
VER = "4.33.1"
SAFE = {"propext", "Classical.choice", "Quot.sound"}
NAMES = [
    "Octa.mix_same",
    "Octa.mix_mono",
    "Octa.mix_sq",
    "Octa.step_comm",
    "Octa.step_twice",
    "Octa.noise_nil",
    "Octa.noise_cons",
    "Octa.noise_last",
    "Octa.avg_nil",
    "Octa.avg_cons",
    "Octa.step_noise",
    "Octa.noise_twice",
    "Octa.avg_noise",
    "Octa.noise_pin",
    "Octa.avg_pin",
    "Octa.prob_zero",
    "Octa.prob_half",
    "Octa.noise_mono",
    "Octa.avg_mono",
    "Octa.noise_const",
    "Octa.avg_const",
    "Octa.avg_pos",
    "Octa.avg_sq_pos",
    "Octa.noise_add",
    "Octa.avg_add",
    "Octa.noise_sub",
    "Octa.avg_sub",
    "Octa.noise_mul",
    "Octa.avg_mul",
    "Octa.avg_sum",
    "Octa.real_cs",
    "Octa.avg_cs",
    "Octa.avg_sq_le",
    "Octa.noise_sq_le",
    "Octa.step_zero",
    "Octa.step_step",
    "Octa.step_swap",
    "Octa.avg_last",
    "Octa.avg_fixed",
    "Octa.avg_keep",
    "Octa.avg_inside",
    "Octa.avg_avg",
    "Octa.step_symmetric",
    "Octa.noise_symmetric",
    "Octa.noise_diff_other",
    "Octa.step_diff",
    "Octa.step_diff_fixed",
    "Octa.noise_diff",
    "Octa.diff_avg_bound",
    "Octa.noise_energy",
    "Octa.noise_inner",
    "Octa.one_loss",
    "Octa.coord_loss",
    "Octa.budget",
    "Octa.poincare",
    "Octa.expand_sq",
    "Octa.average_inner",
    "Octa.projected_loss",
    "Octa.smooth_loss",
    "Octa.approximate",
    "Octa.Bias.prob",
    "Octa.fourth_rem",
    "Octa.mix_four",
    "Octa.step_four",
    "Octa.sq_mix",
    "Octa.bonami",
    "Octa.IsBit.nn",
    "Octa.IsBit.le",
    "Octa.IsBit.sq_eq",
    "Octa.energy_nn",
    "Octa.dual_four",
    "Octa.square_link",
    "Octa.Prob.squared",
    "Octa.Prob.times",
    "Octa.interpolate_aux",
    "Octa.small_energy",
    "Octa.diff_smooth",
    "Octa.parameters",
    "Octa.truncate_sum",
    "Octa.bounded_masks",
    "Octa.mark_yes",
    "Octa.mark_no",
    "Octa.mark_bit",
    "Octa.mark_nn",
    "Octa.mark_le",
    "Octa.mark_mono",
    "Octa.flag_bit",
    "Octa.flag_mono",
    "Octa.update_le",
    "Octa.Upper.mono",
    "Octa.Upper.diff_bit",
    "Octa.avg_same_outside",
    "Octa.avg_mono_bias",
    "Octa.avg_all",
    "Octa.IsBit.unit",
    "Octa.mass_unit",
    "Octa.avg_diff_new",
    "Octa.avg_deriv",
    "Octa.min_slope",
    "Octa.global_min",
    "Octa.Meets.coupling",
    "Octa.Meets.half",
    "Octa.below_half",
    "Octa.Meets.mass",
    "Octa.upper_all",
    "Octa.choose_mask",
    "Octa.size_nn",
    "Octa.size_pos",
    "Octa.size_prod",
    "Octa.uni_const",
    "Octa.uni_mono",
    "Octa.uni_le",
    "Octa.uni_add",
    "Octa.uni_sub",
    "Octa.uni_mul",
    "Octa.uni_sum",
    "Octa.uni_prod",
    "Octa.uni_prod_rev",
    "Octa.uni_swap",
    "Octa.uni_perm",
    "Octa.uni_nn",
    "Octa.sum_mark",
    "Octa.uni_mark",
    "Octa.uni_mem",
    "Octa.missed_all",
    "Octa.mass_all",
    "Octa.total_mass",
    "Octa.crop_upper",
    "Octa.crop_sub",
    "Octa.crop_miss",
    "Octa.Off.meets",
    "Octa.penalty_bound",
    "Octa.crop_contradiction",
    "Octa.mask_lemma",
    "Octa.OK.symm",
    "Octa.double_off",
    "Octa.mark_exists",
    "Octa.union_bound",
    "Octa.Thin.fails",
    "Octa.Thin.exceptional",
    "Octa.uni_refresh",
    "Octa.rate_bool",
    "Octa.rate_nn",
    "Octa.rate_form",
    "Octa.comp_update",
    "Octa.uni_step",
    "Octa.uni_avg",
    "Octa.uni_iid",
    "Octa.uni_coord",
    "Octa.mass_half",
    "Octa.takeBit_rate",
    "Octa.rate_near",
    "Octa.profile_bound",
    "Octa.screen_dom",
    "Octa.screen_rare",
    "Octa.screen_density",
    "Octa.overlap_flip",
    "Octa.overlap_inc",
    "Octa.variance_bound",
    "Octa.overlap_field",
    "Octa.variance_lower",
    "Octa.apart_symm",
    "Octa.apart_iff",
    "Octa.cube_balanced",
    "Octa.cube_hits",
    "Octa.many_bits",
    "Octa.wt_nn",
    "Octa.wt_ins",
    "Octa.wt_sum",
    "Octa.pot_step",
    "Octa.pot_greedy",
    "Octa.exists_budget",
    "Octa.Budget.small",
    "Octa.mem_big",
    "Octa.univ_big",
    "Octa.Budget.select",
    "Octa.undir_symm",
    "Octa.Many.hits",
    "Octa.cnt_filter",
    "Octa.cnt_mem",
    "Octa.cnt_nn",
    "Octa.cnt_le",
    "Octa.cnt_mono",
    "Octa.cnt_eq",
    "Octa.mark_or",
    "Octa.mark_and",
    "Octa.cnt_or",
    "Octa.cnt_loss",
    "Octa.cnt_and",
    "Octa.cnt_exists",
    "Octa.cnt_prod",
    "Octa.cnt_rev",
    "Octa.cnt_swap",
    "Octa.cnt_fst",
    "Octa.cnt_snd",
    "Octa.cnt_eq_one",
    "Octa.cnt_inside",
    "Octa.supply_of",
    "Octa.rich_card",
    "Octa.cnt_raised",
    "Octa.cnt_raised_all",
    "Octa.raised_lower",
    "Octa.Short.symm",
    "Octa.edge_ins",
    "Octa.Fresh.outside",
    "Octa.Fresh.restore",
    "Octa.ins_loop",
    "Octa.ins_ne",
    "Octa.ins_triangle",
    "Octa.ins_square",
    "Octa.Sparse.insert",
    "Octa.sparse_empty",
    "Octa.sum_deg",
    "Octa.deg_ins",
    "Octa.Capped.insert",
    "Octa.near_cap",
    "Octa.cnt_link",
    "Octa.Capped.short",
    "Octa.many_sat",
    "Octa.unsafe_bound",
    "Octa.safe_empty",
    "Octa.Safe.insert",
    "Octa.Safe.supply",
    "Octa.above_of",
    "Octa.size_one",
    "Octa.size_right",
    "Octa.cnt_present",
    "Octa.raised_dense",
    "Octa.choose_q",
    "Octa.choose_cap",
    "Octa.first_lift",
    "Octa.mem_put",
    "Octa.distinct_empty",
    "Octa.fresh_eq",
    "Octa.fresh_used",
    "Octa.Spread.insert",
    "Octa.Distinct.insert",
    "Octa.used_bound",
    "Octa.clash_bound",
    "Octa.Spread.sparse",
    "Octa.many_raised",
    "Octa.raised_upper",
    "Octa.little_clash",
    "Octa.second_lift",
    "Octa.large_fin",
    "Octa.second_parameters",
    "Octa.robust_lift",
    "Octa.Pattern.missing",
    "Octa.Pattern.split",
    "Octa.other_part",
    "Octa.left_of",
    "Octa.right_of",
    "Octa.no_pattern",
    "Octa.realize",
    "Octa.Matched.free",
    "Octa.Matched.back",
    "Octa.Matched.edges",
    "Octa.Matched.indep",
    "Octa.link_free",
    "Octa.link_density",
    "Octa.count_link",
    "Octa.linked_graph",
    "Octa.balanced_lift",
    "Octa.masked",
    "Octa.from_bits",
    "Octa.from_rate",
    "Octa.density",
    "Octa.octahedron_density",
    "OMA.disproof",
]


def require(ok, why):
    if not ok:
        raise SystemExit("Failed: " + why)


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def timestamp():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")


def validate_source(file):
    s = file.read_text()
    imports = re.findall(r"(?m)^import (.*)", s)
    require(imports == ["FormalConjectures.ErdosProblems.«579»"], "unexpected import")
    require("theorem OMA.disproof : ¬ (type_of% @Erdos579.erdos_579) := by" in s,
            "wrong disproof type")
    require(not re.search(r"\b(?:sorry|admit|axiom|sorryAx|unsafe|native_decide|run_tac)\b", s),
            "unexpected token")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fc", type=Path, required=True, help="Formal Conjectures checkout with dependencies")
    ap.add_argument("--report", type=Path, default=Path("recheck.json"))
    ap.add_argument("--logs", type=Path, help="save local compiler output here")
    ap.add_argument("--source", type=Path, default=BASE / "Proof579.lean")
    args = ap.parse_args()
    src = args.source.resolve()
    validate_source(src)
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
    report = {"started": timestamp(), "target": ID, "sha256": sha(src),
              "source_of_statement": sha(root / "FormalConjectures/ErdosProblems/579.lean"),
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
    run("dependencies", ["lake", "build", "FormalConjectures.ErdosProblems.«579»"], root)
    lib = query("lake", "env", "printenv", "LEAN_PATH")
    lib = os.pathsep.join(str((root / p).resolve()) for p in lib.split(os.pathsep) if p)
    with tempfile.TemporaryDirectory(prefix="verify579-") as tmp:
        work = Path(tmp)
        env.update(LEAN_PATH=tmp + os.pathsep + lib, PATH=str(prefix / "bin") + os.pathsep + env["PATH"])
        unit = work / "Proof579.lean"
        shutil.copyfile(src, unit)
        require(sha(unit) == report["sha256"], "staged source")
        report["style_exception"] = "linter.style.moduleDocstring"
        run("compile", [lean, "-j1", "-DwarningAsError=true", "-Dlinter.style.moduleDocstring=false",
                        "-o", "Proof579.olean", unit.name], work)
        replay = run("kernel", [str(prefix / "bin" / "leanchecker"), "--verbose", "Proof579"], work)
        require("replaying Proof579" in replay, "kernel replay target")
        audit = "import Proof579\n/-! Dependency audit of the disproof. -/\n" + "".join(
            "#print axioms " + t + "\n" for t in NAMES)
        (work / "Audit579.lean").write_text(audit)
        logs = run("audit", [lean, "-j1", "-DwarningAsError=true", "Audit579.lean"], work)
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
    print("Full proof compiled, kernel replay succeeded and", len(checked), "declarations audited.")


if __name__ == "__main__":
    main()
