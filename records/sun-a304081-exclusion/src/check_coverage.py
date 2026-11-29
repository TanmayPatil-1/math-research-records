#!/usr/bin/env python3
"""Verify coverage recorded by the engine against a plan.

Reads plan.txt (same ITEM lines, same order -> same item indices as the
engine) and results/coverage.log ("CHUNK item=<i> chunk=<j>" lines).
Chunks are fixed partitions of each item's value range: chunk j covers
value indices [j*CS, min(count, (j+1)*CS)) with CS = --chunk (default
50000, must match the engine run's --chunk).

Default mode: progress report (items fully covered, values covered,
duplicate chunk records — duplicates are expected ONLY for chunks that
were in flight when the engine was killed and re-claimed after resume).
--require-complete: exit 0 iff the completed chunk set of EVERY item is
exactly its full chunk set (no gap, no missing chunk). Duplicates do not
affect the set check but are reported.

Usage: python3 check_coverage.py <plan> <results_dir> [--chunk N] [--require-complete]
"""
import sys, os
from collections import Counter

def load_plan(path):
    items = []
    for line in open(path):
        if line.startswith("ITEM"):
            p = line.split()
            stage, queue, mod, r, lo, hi = int(p[1]), int(p[2]), int(p[3]), int(p[4]), int(p[5]), int(p[6])
            first = lo + ((r - lo) % mod)
            if first < 8:
                first += ((8 - first + mod - 1)//mod) * mod
            count = (hi - 1 - first)//mod + 1 if first < hi else 0
            items.append((stage, queue, mod, r, lo, hi, count))
    return items

def main():
    plan_path, rdir = sys.argv[1], sys.argv[2]
    cs = 50000; require = False
    args = sys.argv[3:]
    for i, a in enumerate(args):
        if a == "--chunk": cs = int(args[i+1])
        if a == "--require-complete": require = True
    items = load_plan(plan_path)
    done = {}
    dup = 0; total_records = 0
    covpath = os.path.join(rdir, "coverage.log")
    seen = Counter()
    if os.path.exists(covpath):
        for line in open(covpath):
            p = line.split()
            if len(p) == 3 and p[0] == "CHUNK":
                key = (int(p[1].split("=")[1]), int(p[2].split("=")[1]))
                seen[key] += 1; total_records += 1
    for (i, j), k in seen.items():
        done.setdefault(i, set()).add(j)
        if k > 1: dup += k - 1
    full_items = 0; values = 0; total_values = 0; gaps = []
    for idx, (stage, queue, mod, r, lo, hi, count) in enumerate(items):
        nch = (count + cs - 1)//cs if count else 0
        total_values += count
        got = done.get(idx, set())
        if got == set(range(nch)):
            full_items += 1; values += count
        else:
            values += sum(min(cs, count - j*cs) for j in got)
            if require and got != set(range(nch)):
                missing = sorted(set(range(nch)) - got)
                extra = sorted(got - set(range(nch)))
                gaps.append((idx, missing[:5], extra[:5], len(missing)))
    print(f"items fully covered: {full_items}/{len(items)}")
    print(f"values covered: {values:,}/{total_values:,}")
    print(f"chunk records: {total_records}, duplicate records (re-claimed after kill): {dup}")
    if gaps:
        print(f"INCOMPLETE items: {len(gaps)} (first 5: {gaps[:5]})")
    if require:
        if gaps or full_items != len(items):
            print("COVERAGE CHECK: FAILED"); return 1
        print("COVERAGE CHECK: PASSED — chunk sets exactly partition every item (no gap, no missing chunk)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
