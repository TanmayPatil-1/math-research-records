#!/usr/bin/env python3
"""Independent verifier: direct simulation of the Pierce remainder chain.
No memoization shared with pierce.c; checks rows of pierce_scan.csv.
Usage: verify.py [csv] [mode]  mode=all|records|sample"""
import csv, sys, random

def P_naive(n, a):
    x, steps = a, 0
    while x != 0:
        x = n % x
        steps += 1
    return steps

def Pmax_naive(n):
    best, besta = 0, 1
    for a in range(1, n + 1):
        L = P_naive(n, a)
        if L > best:
            best, besta = L, a
    return best, besta

csvfile = sys.argv[1] if len(sys.argv) > 1 else "pierce_scan.csv"
mode = sys.argv[2] if len(sys.argv) > 2 else "all"
rows = {}
with open(csvfile) as f:
    for r in csv.reader(f):
        rows[int(r[0])] = (int(r[1]), int(r[2]))

if mode == "records":
    ns, cur = [], 0
    for n in sorted(rows):
        if rows[n][0] > cur:
            cur = rows[n][0]
            ns.append(n)
elif mode == "sample":
    rnd = random.Random(20261127)
    ns = sorted(rnd.sample(sorted(rows), min(60, len(rows))))
else:
    ns = sorted(rows)

bad = 0
for n in ns:
    b, ba = Pmax_naive(n)
    if (b, ba) != rows[n]:
        print(f"MISMATCH n={n}: csv={rows[n]} naive={(b, ba)}")
        bad += 1
print(f"verify mode={mode}: checked {len(ns)} values, mismatches={bad}")
sys.exit(1 if bad else 0)
