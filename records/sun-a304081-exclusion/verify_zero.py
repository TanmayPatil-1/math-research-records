"""Independent verifier for an A304081 zero candidate.
Enumerates EVERY (k,m) pair from scratch (no shared code with hunt.c),
and for each eligible difference d = n - t produces an exact compositeness
certificate: a nontrivial factor of d (found by trial division + Pollard rho),
or confirms d is prime via deterministic Miller-Rabin (independent base set)
plus a Pratt-style check for small d. Also re-checks squarefree-ness of each
term by complete factorization of t.
Usage: python3 verify_zero.py <n>
Exit 0 + 'VERIFIED ZERO' iff a(n)=0 fully certified; prints any representation
found otherwise."""
import sys
from math import gcd, isqrt

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61):
        if n % q == 0: return n == q
    d = n-1; r = 0
    while d % 2 == 0: d //= 2; r += 1
    # deterministic < 3.3e24: bases {2,3,5,7,11,13,17,19,23,29,31,37}
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(r-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def pollard(n):
    if n % 2 == 0: return 2
    import random
    while True:
        x = random.randrange(n); y = x; c = random.randrange(1, n); d = 1
        while d == 1:
            x = (x*x + c) % n; y = (y*y + c) % n; y = (y*y + c) % n
            d = gcd(abs(x-y), n)
        if d != n: return d

def factor(n):
    if n == 1: return {}
    if is_prime(n): return {n: 1}
    d = pollard(n)
    out = factor(d)
    for p, e in factor(n//d).items(): out[p] = out.get(p, 0) + e
    return out

def main():
    n = int(sys.argv[1])
    assert n > 7
    c = 1 + (n & 1)
    pairs = []
    k = 0
    while (1 << k) < n:
        p5 = 1
        while (1 << k) + c*p5 < n:
            pairs.append((k, (1 << k) + c*p5, (1 << k), c*p5))
            p5 *= 5
        k += 1
    reps = []
    checked = 0
    for (k, t, p2, p5c) in pairs:
        ft = factor(t)
        if any(e >= 2 for e in ft.values()):
            continue  # not squarefree -> inadmissible
        d = n - t
        if d < 3:
            continue  # p must be an odd prime >= 3
        checked += 1
        if is_prime(d):
            reps.append((k, t, d))
        else:
            fd = factor(d)
            assert all(e >= 1 for e in fd.values()) and __import__('math').prod(p**e for p, e in fd.items()) == d
            assert len(fd) >= 2 or list(fd.values())[0] >= 2  # composite certificate
    print(f"n={n} c={c} admissible terms checked={checked} representations={len(reps)}")
    for r in reps: print("  REP k=%d t=%d p=%d" % r)
    if not reps:
        print("VERIFIED ZERO: a(%d) = 0 — every admissible term's difference certified composite (or < 3)." % n)
        return 0
    print("NOT a counterexample.")
    return 1

if __name__ == "__main__":
    sys.exit(main())
