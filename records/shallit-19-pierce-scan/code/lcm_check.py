#!/usr/bin/env python3
"""Verify Shallit's Omega(log a) construction: a = lcm(1..k)-1, b = k
gives chain k, k-1, ..., 1, 0, i.e. P(a,k) = k. Also check log(a) ~ k."""
import math
from math import gcd
def P_naive(n, a):
    x, steps = a, 0
    while x:
        x = n % x; steps += 1
    return steps
l = 1
for k in range(2, 44):
    l = l * k // gcd(l, k)
    a = l - 1
    if a >= 2**63:
        print(f"k={k}: a exceeds int64, stop"); break
    p = P_naive(a, k) if a > 1 else 0
    if a <= 1:
        print(f"k={k} a={a} (degenerate, b>=a) skipped"); continue
    print(f"k={k} a={a} P(a,k)={p} expected={k} ok={p==k} log(a)={math.log(a):.2f} P/log(a)={p/math.log(a):.3f}")
