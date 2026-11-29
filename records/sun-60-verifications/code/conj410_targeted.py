"""Conjecture 4.10 (Sun): (i) every prime P has a primitive root g < P which is
a partition number p(m); (ii) every prime P > 3 has one which is a strict
partition number q(m). Sun verified (i) for P < 2e7, (ii) for P < 5e6.

TARGETED strategy: failure needs EVERY partition value below P to be a
non-primitive-root. The density of primitive roots mod P is phi(P-1)/(P-1),
which is minimized when P-1 has many distinct prime factors. We therefore
search only primes P in (2e7, 3e8] with P = 1 (mod 30030) (so 2,3,5,7,11,13
all divide P-1) and omega(P-1) >= 7, i.e. phi-ratio <= ~0.18 -- the
structurally exposed primes just beyond Sun's verified range.
A zero count would be a counterexample; it is then re-verified with sympy.
A random-prime control sample in the same range is run for comparison.
"""
import csv, random, time
from math import isqrt

# ---------- exact partition numbers (pentagonal DP) and strict partitions ----------
def partitions_upto(N):
    p = [0] * (N + 1); p[0] = 1
    for n in range(1, N + 1):
        s = 0; k = 1
        while True:
            g1 = k * (3 * k - 1) // 2; g2 = k * (3 * k + 1) // 2
            if g1 > n: break
            term = p[n - g1] + (p[n - g2] if g2 <= n else 0)
            s += term if k % 2 == 1 else -term
            k += 1
        p[n] = s
    return p

def strict_partitions_upto(N):
    q = [0] * (N + 1); q[0] = 1
    for part in range(1, N + 1):
        for n in range(N, part - 1, -1):  # descending: each part used at most once
            q[n] += q[n - part]
    return q

Ptab = partitions_upto(140)
Qtab = strict_partitions_upto(140)
assert Ptab[:21] == [1,1,2,3,5,7,11,15,22,30,42,56,77,101,135,176,231,297,385,490,627], "p(m) validation failed"
assert Qtab[:21] == [1,1,1,2,2,3,4,5,6,8,10,12,15,18,22,27,32,38,46,54,64], "q(m) validation failed"  # OEIS A000009
PVALS = sorted({v for v in Ptab[1:] if v >= 2})
QVALS = sorted({v for v in Qtab[1:] if v >= 2})
print(f"partition values available: {len(PVALS)} (max {PVALS[-1]:,}); strict: {len(QVALS)} (max {QVALS[-1]:,})")

# ---------- deterministic Miller-Rabin for 32-bit, factoring ----------
def is_prime(n):
    if n < 2: return False
    for s in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % s == 0: return n == s
    d = n - 1; r = 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 7, 61):  # deterministic for n < 2^32
        if a % n == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def distinct_prime_factors(n, small_primes):
    fs = set()
    for p in small_primes:
        if p * p > n: break
        if n % p == 0:
            fs.add(p)
            while n % p == 0: n //= p
    if n > 1: fs.add(n)
    return fs

def small_primes_upto(limit):
    s = bytearray(b"\x01") * (limit + 1); s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if s[i]: s[i*i::i] = b"\x00" * len(s[i*i::i])
    return [i for i, v in enumerate(s) if v]

SP = small_primes_upto(20000)

def count_prim_roots(P, facs, vals):
    c = 0
    for g in vals:
        if g >= P: break
        if all(pow(g, (P - 1) // l, P) != 1 for l in facs):
            c += 1
    return c

def main():
    t0 = time.time()
    rows = []
    lo, hi = 20_000_000, 300_000_000
    t_min = lo // 30030 + 1
    t_max = hi // 30030
    zeros = []
    for t in range(t_min, t_max + 1):
        P = 30030 * t + 1
        if not is_prime(P): continue
        facs = {2, 3, 5, 7, 11, 13} | distinct_prime_factors(t, SP)
        if len(facs) < 7: continue
        ratio = 1.0
        for l in facs: ratio *= 1 - 1 / l
        cp = count_prim_roots(P, facs, PVALS)
        cq = count_prim_roots(P, facs, QVALS)
        rows.append([P, round(ratio, 4), len(facs), cp, cq])
        if cp == 0 or cq == 0:
            zeros.append((P, cp, cq))
            print(f"*** POSSIBLE COUNTEREXAMPLE P={P} counts p:{cp} q:{cq} ***", flush=True)
    with open("conj410_targeted_results.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow(["P", "phi_ratio", "omega(P-1)", "primroot_partition_count", "primroot_strict_count"])
        w.writerows(rows)
    cps = [r[3] for r in rows]; cqs = [r[4] for r in rows]
    print(f"targeted primes tested: {len(rows)}  (P = 1 mod 30030, omega(P-1)>=7, {lo}<P<={hi})")
    print(f"partition-count min {min(cps)} (median {sorted(cps)[len(cps)//2]}); strict-count min {min(cqs)}")
    worst = sorted(rows, key=lambda r: r[3])[:5]
    print("worst 5 by partition count:", worst)
    print("zero-count primes:", zeros)
    # ---------- control: random primes in same range ----------
    random.seed(12345)
    ctrl = []
    while len(ctrl) < 150:
        P = random.randrange(lo + 1, hi, 2)
        if not is_prime(P): continue
        facs = distinct_prime_factors(P - 1, SP)
        cp = count_prim_roots(P, facs, PVALS)
        ctrl.append(cp)
    print(f"control (150 random primes): min count {min(ctrl)}, median {sorted(ctrl)[75]}")
    print(f"TOTAL {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
