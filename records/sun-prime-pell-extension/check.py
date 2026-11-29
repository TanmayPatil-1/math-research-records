#!/usr/bin/env python3
"""
Independent (second) implementation for Sun's Conjecture 1.7:
  n = p + P_s + 2*P_t, p an odd prime, s,t >= 1 (positive Pell indices).

Modes:
  validate LO HI   -- check ALL n in (5, HI] from LO upward (sieve primes);
                      used below the known verified bound 5*10^13 to prove
                      the implementation finds no false counterexamples.
  class LO HI      -- check n = 120 (mod 210) in [LO, HI] using deterministic
                      Miller-Rabin (independent code path from search.c).
  verify N         -- full pair table for a candidate N: for every (s,t),
                      s,t >= 1, print m = N - P_s - 2*P_t and its status
                      (prime / composite with smallest factor / <= 2 / even).
                      Also tests the weak variant s,t >= 0 (P_0 = 0).
"""
import sys, math

def pell_upto(limit):
    P = [1, 2]
    while P[-1] < limit:
        P.append(2 * P[-1] + P[-2])
    return [p for p in P if p < limit]

def pair_sums(limit):
    P = pell_upto(limit)
    return sorted({a + 2 * b for a in P for b in P if a + 2 * b < limit})

# ---- deterministic Miller-Rabin for < 2^64 (independent implementation) ----
def is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d = n - 1; r = 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def smallest_factor(n):
    if n % 2 == 0: return 2
    f = 3
    while f * f <= n and f <= 10**7:
        if n % f == 0: return f
        f += 2
    return None  # prime or has only large factors

def has_rep(n, V):
    for v in V:
        if v > n - 3: break
        m = n - v
        if m % 2 == 1 and is_prime(m):
            return True
    return False

def main():
    mode = sys.argv[1]
    if mode == "validate":
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        # sieve of Eratosthenes up to hi
        sieve = bytearray(b"\x01") * (hi + 1)
        sieve[0:2] = b"\x00\x00"
        for i in range(2, int(hi ** 0.5) + 1):
            if sieve[i]:
                sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
        V = pair_sums(hi)
        bad = []
        for n in range(max(lo, 6), hi + 1):
            ok = False
            for v in V:
                if v > n - 3: break
                if sieve[n - v]: ok = True; break
            if not ok: bad.append(n)
        print(f"validate [{lo},{hi}]: {hi - max(lo,6) + 1} values, failures={bad}")
    elif mode == "class":
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        V = pair_sums(hi)
        n = lo + ((120 - lo) % 210)
        cnt, bad = 0, []
        while n <= hi:
            cnt += 1
            if not has_rep(n, V): bad.append(n)
            n += 210
        print(f"class 120 mod 210 in [{lo},{hi}]: {cnt} values, failures={bad}")
    elif mode == "verify":
        N = int(sys.argv[2])
        P = [0] + pell_upto(N)          # P with index: Pell[k]
        Pell = [0, 1]
        while Pell[-1] < N: Pell.append(2 * Pell[-1] + Pell[-2])
        rows, strict_ok, weak_ok = [], False, False
        smax = max(k for k in range(1, len(Pell)) if Pell[k] < N)
        for s in range(0, smax + 1):
            for t in range(0, smax + 1):
                if Pell[s] + 2 * Pell[t] >= N - 2: continue
                m = N - Pell[s] - 2 * Pell[t]
                if m < 3:
                    status = "<=2"
                elif m % 2 == 0:
                    status = "even"
                elif is_prime(m):
                    status = "PRIME"
                    if s >= 1 and t >= 1: strict_ok = True
                    weak_ok = True
                else:
                    f = smallest_factor(m)
                    status = f"composite (smallest factor {f})" if f else "composite (no factor <= 1e7)"
                if s >= 1 and t >= 1:
                    rows.append((s, t, Pell[s], Pell[t], m, status))
        print(f"N = {N};  N mod 210 = {N % 210}")
        print(f"{'s':>3} {'t':>3} {'P_s':>16} {'P_t':>16} {'m=N-P_s-2P_t':>18}  status")
        for r in rows:
            print(f"{r[0]:>3} {r[1]:>3} {r[2]:>16} {r[3]:>16} {r[4]:>18}  {r[5]}")
        print(f"strict (s,t>=1) representation exists: {strict_ok}")
        print(f"weak   (s,t>=0) representation exists: {weak_ok}")
    else:
        sys.exit("unknown mode")

if __name__ == "__main__":
    main()
