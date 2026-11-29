#!/usr/bin/env python3
"""Analyze pierce_scan.csv: records, growth ratios vs candidate bounds."""
import csv, math
rows = []
with open("pierce_scan.csv") as f:
    for r in csv.reader(f):
        rows.append((int(r[0]), int(r[1]), int(r[2])))
rows.sort()
print(f"n range {rows[0][0]}..{rows[-1][0]}, count {len(rows)}")
print(f"max P(n) = {max(p for _, p, _ in rows)}")
print("\nRECORDS (n where P(n) exceeds all previous):")
cur = 0
recs = []
for n, p, a in rows:
    if p > cur:
        cur = p; recs.append((n, p, a))
for n, p, a in recs:
    ln = math.log(n)
    print(f"  n={n:>6} P={p:>2} argmax a={a:>6}  P/log n={p/ln:.3f}  P/(log n/log log n)={p/(ln/math.log(ln)):.3f}  P/(log n)^2={p/ln**2:.4f}")
with open("records.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "P(n)", "argmax_a"])
    w.writerows(recs)
print("\nGROWTH at decade points (P(n), ratios):")
for n in [100, 1000, 10000, 50000, 100000]:
    p, a = next((p, a) for nn, p, a in rows if nn == n)
    ln = math.log(n)
    print(f"  n={n:>6} P={p:>2} a={a:>6}  P/log n={p/ln:.3f}  P/(log n/loglog n)={p/(ln/math.log(ln)):.3f}  P/(log n)^2={p/ln**2:.4f}  n^0.29413={n**0.29413:.1f}")
print("\nEnvelope check: max over n<=100000 of P(n) / n^0.29413:")
print(f"  {max(p / n**0.29413 for n, p, _ in rows):.4f}  (actual P is far below the Davies upper bound, as expected)")
print("Mean P(n) for n in (90000,100000]:", sum(p for n,p,_ in rows if n>90000)/10000)
