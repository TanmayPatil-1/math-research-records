#!/usr/bin/env python3
"""Differential test of the shipped A304081 engines against the
independent verifier (GPT audit condition C3, strong route).

Builds src/engine.c and src/vmslice.c FROM THEIR SHIPPED SOURCES and
compares their per-value candidate logic against verify_zero.py
(whose is_prime/factor are imported and driven by an enumerator that
mirrors verify_zero.main's pair enumeration exactly, deduplicating
representations by the term t — the engines count distinct t):

  Phase A: every n in [8, 20000]
    - reference a*(n) (distinct-t representation count) for all n;
    - vmslice `counts 8 20001` (exact a(n), full term set) vs a*(n);
    - engine.c production `run` mode over a synthetic one-item plan
      covering [8, 20001): candidate set must equal {n : a*(n) = 0}
      and the INCONSISTENCY (screen-missed-witness) file must be
      empty;
    - engine.c `count` mode on a subsample vs a*(n);
    - the shipped verify_zero.py CLI itself on a spot sample
      (verdict agreement; its REP lines count (k,m) pairs, so its
      count may exceed a*(n) when two pairs give the same t — any
      such case is reported, verdicts must still agree).
  Phase B: 2,000 values sampled from [10^12, 2*10^13], seed fixed
    - reference a*(n) for all 2,000;
    - engine.c `run` mode and vmslice `search` mode over a synthetic
      plan of 2,000 single-value items: candidate sets must equal
      {n : a*(n) = 0};
    - `count` modes of both engines on a subsample vs a*(n).
  Phase C: positive control (see POSITIVE_CONTROL.md in this dir /
    the log): test-only copies of the engines with the term-table
    height truncated to 2,000 MUST flag a chosen n (whose every
    representation uses a term >= 2,000) through their real
    candidate-reporting paths, while the production builds and
    verify_zero.py agree the same n has representations.

Any verdict or count disagreement in Phases A/B is a DISCREPANCY:
the harness prints it and exits nonzero. Nothing here re-runs the
historical campaign; all plans are synthetic and tiny.

Usage: python3 tests/engine_diff_test.py [release_dir]
Output: stdout (the run log is tests/engine_diff_test.log).
"""
import hashlib
import importlib.util
import os
import random
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.dirname(HERE)
WORK = os.path.join(HERE, "work")
BIN = os.path.join(WORK, "bin")
SEED = 20261128
failures = []


def note(msg):
    print(msg, flush=True)


def fail(msg):
    failures.append(msg)
    print("DISCREPANCY: " + msg, flush=True)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


# ---------------- reference (verify_zero.py logic) ----------------
spec = importlib.util.spec_from_file_location(
    "verify_zero", os.path.join(BASE, "verify_zero.py"))
vz = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vz)


def ref_reps(n, tmax=None):
    """Distinct squarefree terms t = 2^k + (1+(n mod 2))*5^m < n with
    n - t an odd prime >= 3 — verify_zero.main's enumeration, deduped
    by t. If tmax is given, only terms t < tmax count (the truncated
    term set of the Phase C control). Returns (distinct_t_count,
    pair_count)."""
    assert n > 7
    c = 1 + (n & 1)
    pairs = []
    k = 0
    while (1 << k) < n:
        p5 = 1
        while (1 << k) + c * p5 < n:
            pairs.append((1 << k) + c * p5)
            p5 *= 5
        k += 1
    ts = set()
    npairs = 0
    for t in pairs:
        if tmax is not None and t >= tmax:
            continue
        ft = vz.factor(t)
        if any(e >= 2 for e in ft.values()):
            continue
        d = n - t
        if d < 3:
            continue
        if vz.is_prime(d):
            ts.add(t)
            npairs += 1
    return len(ts), npairs


# ---------------- build ----------------
def build():
    os.makedirs(BIN, exist_ok=True)
    ccver = run(["cc", "--version"]).stdout.splitlines()[0]
    note(f"compiler: {ccver}")
    for name, src, flags in [
            ("engine", "src/engine.c", ["cc", "-O3", "-pthread"]),
            ("vmslice", "src/vmslice.c", ["cc", "-O3"])]:
        spath = os.path.join(BASE, src)
        note(f"build {name}: {' '.join(flags)} -o {BIN}/{name} {src} "
             f"(sha256 {sha256(spath)[:16]}...)")
        r = run(flags + ["-o", os.path.join(BIN, name), spath] +
                (["-lm"] if name == "vmslice" else []))
        if r.returncode != 0:
            note(r.stdout + r.stderr)
            raise SystemExit(f"build of {name} FAILED")
    return os.path.join(BIN, "engine"), os.path.join(BIN, "vmslice")


def parse_engine_candidates(rdir):
    cands, incons = set(), set()
    for fname, acc in [("candidates.txt", cands), ("lowcounts.txt", incons)]:
        p = os.path.join(rdir, fname)
        if os.path.exists(p):
            for line in open(p):
                m = re.search(r"n=(\d+)", line)
                if m:
                    acc.add(int(m.group(1)))
    return cands, incons


def parse_vmslice_candidates(rdir):
    cands = set()
    p = os.path.join(rdir, "candidates.txt")
    if os.path.exists(p):
        for line in open(p):
            m = re.search(r"CANDIDATE n=(\d+) recount_a=(\d+)", line)
            if m and int(m.group(2)) == 0:
                cands.add(int(m.group(1)))
            elif m:
                fail(f"vmslice ENGINE-INCONSISTENCY at n={m.group(1)} "
                     f"recount_a={m.group(2)}")
    return cands


def engine_count(eng, n):
    r = run([eng, "count", str(n)])
    m = re.search(r"a\(\d+\) = (\d+)", r.stdout)
    if r.returncode != 0 or not m:
        fail(f"engine count {n}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
        return None
    return int(m.group(1))


def vmslice_count(vm, n):
    r = run([vm, "count", str(n)])
    m = re.search(r"a\(\d+\) = (\d+)", r.stdout)
    if r.returncode != 0 or not m:
        fail(f"vmslice count {n}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
        return None
    return int(m.group(1))


# ---------------- Phase A ----------------
def phase_a(eng, vm):
    note("\n== Phase A: every n in [8, 20000] ==")
    t0 = time.time()
    ref = {}
    pairdiff = []
    for n in range(8, 20001):
        a, npairs = ref_reps(n)
        ref[n] = a
        if npairs != a:
            pairdiff.append((n, a, npairs))
    note(f"reference a*(n) computed for 19,993 values in {time.time()-t0:.1f}s; "
         f"min a* = {min(ref.values())}; values with pair-count != distinct-t count: "
         f"{len(pairdiff)} (e.g. {pairdiff[:3]})")
    zeros = {n for n, a in ref.items() if a == 0}
    note(f"reference zero set in [8,20000]: {sorted(zeros) if zeros else 'empty'}")

    # vmslice counts (batch exact count, full term set)
    r = run([vm, "counts", "8", "20001"])
    got = {}
    for line in r.stdout.splitlines():
        p = line.split()
        if len(p) == 2:
            got[int(p[0])] = int(p[1])
    bad = [n for n in ref if got.get(n) != ref[n]]
    note(f"vmslice counts: {len(got)} values, mismatches vs reference: {len(bad)} {bad[:5]}")
    if bad:
        fail(f"Phase A vmslice counts mismatch at {bad[:5]}")

    # engine.c production run over [8, 20001)
    plan = os.path.join(WORK, "plan_small.txt")
    with open(plan, "w") as f:
        f.write("ITEM 4 0 1 0 8 20001\n")
    rdir = os.path.join(WORK, "run_small")
    os.makedirs(rdir, exist_ok=True)
    r = run([eng, "run", plan, rdir, "4", "7200", "--ckpt-interval", "5"])
    cands, incons = parse_engine_candidates(rdir)
    ck = open(os.path.join(rdir, "checkpoint.txt")).read()
    tested = int(re.search(r"tested (\d+)", ck).group(1))
    note(f"engine run [8,20001): tested={tested} candidates={sorted(cands)} "
         f"inconsistencies={sorted(incons)}")
    if tested != 19993:
        fail(f"Phase A engine run tested {tested} != 19993")
    if cands != zeros:
        fail(f"Phase A engine candidate set {sorted(cands)} != reference zero set {sorted(zeros)}")
    if incons:
        fail(f"Phase A engine INCONSISTENCY (screen missed witness) at {sorted(incons)}")

    # engine.c count subsample
    subs = sorted(set(range(8, 20001, 199)) | {8, 9, 11, 15, 35, 91, 20000})
    bad = []
    for n in subs:
        a = engine_count(eng, n)
        if a is not None and a != ref[n]:
            bad.append((n, a, ref[n]))
    note(f"engine count subsample: {len(subs)} values, mismatches: {bad}")
    if bad:
        fail(f"Phase A engine count mismatch {bad}")

    # shipped verify_zero.py CLI spot sample
    cli_bad = []
    for n in [8, 9, 11, 15, 35, 91, 9574899 % 20000 + 8, 19999, 20000]:
        r = run([sys.executable, os.path.join(BASE, "verify_zero.py"), str(n)])
        nreps = len(re.findall(r"^  REP ", r.stdout, re.M))
        verdict_zero = "VERIFIED ZERO" in r.stdout
        if verdict_zero != (ref[n] == 0) or (ref[n] > 0 and nreps == 0):
            cli_bad.append((n, r.stdout.splitlines()[:1]))
    note(f"verify_zero.py CLI spot sample: {'all verdicts agree' if not cli_bad else cli_bad}")
    if cli_bad:
        fail(f"Phase A verify_zero CLI disagreement {cli_bad}")
    return ref


# ---------------- Phase B ----------------
def phase_b(eng, vm, ref_small):
    note("\n== Phase B: 2,000 sampled values in [10^12, 2*10^13] ==")
    rng = random.Random(SEED)
    sample = sorted(rng.sample(range(10**12, 2 * 10**13), 2000))
    note(f"sample: seed={SEED}, 2,000 values, min={sample[0]}, max={sample[-1]}")
    t0 = time.time()
    ref = {}
    for i, n in enumerate(sample):
        ref[n], _ = ref_reps(n)
        if (i + 1) % 500 == 0:
            note(f"  reference: {i+1}/2000 ({time.time()-t0:.0f}s)")
    zeros = {n for n, a in ref.items() if a == 0}
    note(f"reference computed in {time.time()-t0:.1f}s; min a* = {min(ref.values())}; "
         f"zero set: {sorted(zeros) if zeros else 'empty'}")

    plan = os.path.join(WORK, "plan_sample.txt")
    with open(plan, "w") as f:
        for n in sample:
            f.write(f"ITEM 4 0 9699690 {n % 9699690} {n} {n + 1}\n")

    rdir = os.path.join(WORK, "run_sample")
    os.makedirs(rdir, exist_ok=True)
    r = run([eng, "run", plan, rdir, "4", "7200", "--ckpt-interval", "5"])
    cands, incons = parse_engine_candidates(rdir)
    ck = open(os.path.join(rdir, "checkpoint.txt")).read()
    tested = int(re.search(r"tested (\d+)", ck).group(1))
    note(f"engine run (sample): tested={tested} candidates={sorted(cands)} "
         f"inconsistencies={sorted(incons)}")
    if tested != 2000:
        fail(f"Phase B engine run tested {tested} != 2000")
    if cands != zeros:
        fail(f"Phase B engine candidate set != reference zero set: {sorted(cands)} vs {sorted(zeros)}")
    if incons:
        fail(f"Phase B engine INCONSISTENCY at {sorted(incons)}")

    odir = os.path.join(WORK, "vm_sample")
    os.makedirs(odir, exist_ok=True)
    deadline = int(time.time()) + 7200
    r = run([vm, "search", plan, odir, str(deadline)])
    vcands = parse_vmslice_candidates(odir)
    ck = open(os.path.join(odir, "checkpoint.txt")).read()
    vtested = int(re.search(r"tested (\d+)", ck).group(1))
    note(f"vmslice search (sample): tested={vtested} candidates={sorted(vcands)}")
    if vtested != 2000:
        fail(f"Phase B vmslice tested {vtested} != 2000")
    if vcands != zeros:
        fail(f"Phase B vmslice candidate set != reference zero set: {sorted(vcands)} vs {sorted(zeros)}")

    subs = sample[::17]
    bad = []
    for n in subs:
        a1 = engine_count(eng, n)
        a2 = vmslice_count(vm, n)
        if (a1 is not None and a1 != ref[n]) or (a2 is not None and a2 != ref[n]):
            bad.append((n, a1, a2, ref[n]))
    note(f"count-mode subsample: {len(subs)} values, mismatches: {bad}")
    if bad:
        fail(f"Phase B count mismatch {bad}")
    return sample, ref


# ---------------- Phase C: positive control ----------------
def phase_c(ref_small):
    note("\n== Phase C: positive control (truncated term tables, test-only copies) ==")
    ctrl = None
    for n in range(2001, 20001):
        if ref_small[n] >= 1 and ref_reps(n, tmax=2000)[0] == 0:
            ctrl = n
            break
    if ctrl is None:
        note("no control n found in [2001, 20000] — positive control NOT constructible this way")
        fail("Phase C: no control value found")
        return
    full = ref_reps(ctrl)
    note(f"control n = {ctrl}: full a*(n) = {full[0]} (pairs {full[1]}); "
         f"restricted to terms < 2000: a* = 0")

    # engine control copy: truncate the term-table height in do_run only
    src = open(os.path.join(BASE, "src", "engine.c")).read()
    i = src.index("static int do_run")
    j = src.index("int main", i)
    span = src[i:j].replace("gen_terms(CERT_N_MAX); build_screen();",
                            "gen_terms(2000); build_screen(); /* TEST-ONLY CONTROL: truncated tables */", 1)
    assert "TEST-ONLY CONTROL" in span
    cpath = os.path.join(WORK, "engine_control.c")
    open(cpath, "w").write(src[:i] + span + src[j:])
    cbin = os.path.join(BIN, "engine_control")
    r = run(["cc", "-O3", "-pthread", "-DNO_COVERAGE_GUARD", "-o", cbin, cpath])
    if r.returncode != 0:
        note(r.stderr)
        fail("Phase C: engine control build failed")
        return
    note("engine control build: do_run term height 2e13 -> 2000 (one call-site "
         "in a test-only copy) + -DNO_COVERAGE_GUARD (the shipped documented "
         "demo flag); candidate-reporting code path byte-identical")

    # vmslice control copy: truncate the search term bound
    vsrc = open(os.path.join(BASE, "src", "vmslice.c")).read()
    assert "u64 termbound = maxhi + 1000000ULL;" in vsrc
    vsrc = vsrc.replace("u64 termbound = maxhi + 1000000ULL;",
                        "u64 termbound = 2000; /* TEST-ONLY CONTROL: truncated tables */", 1)
    vpath = os.path.join(WORK, "vmslice_control.c")
    open(vpath, "w").write(vsrc)
    vbin = os.path.join(BIN, "vmslice_control")
    r = run(["cc", "-O3", "-o", vbin, vpath, "-lm"])
    if r.returncode != 0:
        note(r.stderr)
        fail("Phase C: vmslice control build failed")
        return
    note("vmslice control build: termbound maxhi+10^6 -> 2000 (one line in a "
         "test-only copy); candidate-reporting code path byte-identical")

    plan = os.path.join(WORK, "plan_control.txt")
    with open(plan, "w") as f:
        f.write(f"ITEM 4 0 9699690 {ctrl % 9699690} {ctrl} {ctrl + 1}\n")
    eng = os.path.join(BIN, "engine")
    vm = os.path.join(BIN, "vmslice")

    rd = os.path.join(WORK, "run_control_engine")
    os.makedirs(rd, exist_ok=True)
    r = run([cbin, "run", plan, rd, "1", "600", "--ckpt-interval", "5"])
    cands, _ = parse_engine_candidates(rd)
    note(f"engine CONTROL run on n={ctrl}: candidates={sorted(cands)}")
    if ctrl not in cands:
        fail("Phase C: control engine did NOT flag the control value")

    rd2 = os.path.join(WORK, "run_control_engine_prod")
    os.makedirs(rd2, exist_ok=True)
    r = run([eng, "run", plan, rd2, "1", "600", "--ckpt-interval", "5"])
    cands2, _ = parse_engine_candidates(rd2)
    note(f"engine PRODUCTION run on n={ctrl}: candidates={sorted(cands2)}")
    if cands2:
        fail("Phase C: production engine flagged the control value")

    od = os.path.join(WORK, "vm_control")
    os.makedirs(od, exist_ok=True)
    r = run([vbin, "search", plan, od, str(int(time.time()) + 600)])
    vc = parse_vmslice_candidates(od)
    note(f"vmslice CONTROL search on n={ctrl}: candidates={sorted(vc)}")
    if ctrl not in vc:
        fail("Phase C: control vmslice did NOT flag the control value")

    od2 = os.path.join(WORK, "vm_control_prod")
    os.makedirs(od2, exist_ok=True)
    r = run([vm, "search", plan, od2, str(int(time.time()) + 600)])
    vc2 = parse_vmslice_candidates(od2)
    note(f"vmslice PRODUCTION search on n={ctrl}: candidates={sorted(vc2)}")
    if vc2:
        fail("Phase C: production vmslice flagged the control value")

    r = run([sys.executable, os.path.join(BASE, "verify_zero.py"), str(ctrl)])
    note(f"verify_zero.py on control n={ctrl}: {r.stdout.splitlines()[0]} "
         f"(representations exist -> the control candidate is an artifact of "
         f"the truncated term set, exactly as designed)")
    if "VERIFIED ZERO" in r.stdout:
        fail("Phase C: verify_zero reports the control value as a true zero")


def main():
    note("== engine differential test (audit condition C3) ==")
    note(f"release dir: {BASE}")
    for rel in ["src/engine.c", "src/vmslice.c", "verify_zero.py"]:
        note(f"  {rel}: sha256 {sha256(os.path.join(BASE, rel))}")
    eng, vm = build()
    ref_small = phase_a(eng, vm)
    phase_b(eng, vm, ref_small)
    phase_c(ref_small)
    if failures:
        note(f"\nDIFFERENTIAL TEST: FAILED ({len(failures)} discrepancy group(s))")
        for f_ in failures:
            note("  - " + f_)
        return 1
    note("\nDIFFERENTIAL TEST: PASSED (all verdicts and counts agree; "
         "positive control fires through both engines' real reporting paths)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
