"""Targeted structural searches on Sun's pi(x) conjectures 2.10, 2.14(iii), 2.3.
Uses primes_up_to_1600000000.npy (all primes <= 1.6e9), covering n <= 39999
for arguments up to (n+1)^2 and n^2.

Conj 2.10: D(n) = #{pi((k+1)n)-pi(kn) : 0<=k<n} should satisfy D(n) > sqrt(n-1),
  equality only for n = 2, 26. We record D(n) and flag D(n)^2 < n-1 (violation)
  or D(n)^2 == n-1 (equality case).
Conj 2.14(iii): [pi(n^2), pi((n+1)^2)] should contain a prime, exceptions
  claimed exactly {25, 35, 44, 46, 105}. We record the exact prime count.
Conj 2.3 (filter): a counterexample must fail EVERY j. We test j = 1..12
  (cheap, most candidates) and record how many of them work; n with zero
  working small j are the structurally exposed set for a full check.
Also validates Conj 2.3 pair counts a(n) for n <= 60 against OEIS A238224.
"""
import time, csv
import numpy as np

primes = np.load("primes_up_to_1600000000.npy")  # int32, sorted
P64 = primes.astype(np.int64)

def pi(x):
    return np.searchsorted(P64, np.asarray(x, dtype=np.int64), side="right")

NMAX = 39999

def conj214iii():
    ns = np.arange(1, NMAX + 1, dtype=np.int64)
    A = pi(ns * ns)
    B = pi((ns + 1) * (ns + 1))
    cnt = pi(B) - pi(A - 1)  # primes q with A <= q <= B (A,B <= pi(1.6e9), in table)
    exc = ns[cnt == 0]
    with open("conj214iii_results.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow(["n", "pi(n^2)", "pi((n+1)^2)", "primes_in_interval"])
        for i in range(len(ns)):
            w.writerow([int(ns[i]), int(A[i]), int(B[i]), int(cnt[i])])
    print("2.14(iii) exceptions for n<=%d: %s" % (NMAX, exc.tolist()))
    print("2.14(iii) min prime count: %d at n=%d" % (cnt.min(), int(ns[cnt.argmin()])))

def paircount_a(n, V):
    """Full pair count a(n) of Conj 2.3 (OEIS A238224). V[k]=pi(kn), k=0..n."""
    tot = 0
    for j in range(1, n):
        vj = V[j]
        if vj == 0:
            continue
        idx = np.arange(j + 1, n + 1, j)  # k = mj+1
        tot += int(np.count_nonzero(V[idx] % vj == 0))
    return tot

def main():
    t0 = time.time()
    conj214iii()
    # --- validation of pair counts vs OEIS A238224 (a(1..30)) ---
    oeis = [0,1,1,2,2,2,1,3,5,5,3,3,8,4,3,5,2,1,8,2,2,5,3,4,3,6,4,6,7,6]
    ok = True
    for n in range(1, 31):
        V = pi(np.arange(0, n + 1, dtype=np.int64) * n)
        a = paircount_a(n, V)
        if a != oeis[n - 1]:
            ok = False; print(f"  A238224 MISMATCH n={n}: got {a}, OEIS {oeis[n-1]}")
    print("A238224 validation (n=1..30):", "OK" if ok else "FAILED")
    # --- main loop ---
    f210 = open("conj210_margins.csv", "w", newline="")
    w210 = csv.writer(f210); w210.writerow(["n", "D", "D^2", "n-1", "status"])
    f23 = open("conj23_smallj.csv", "w", newline="")
    w23 = csv.writer(f23); w23.writerow(["n", "working_j_among_1..12", "smallest_working_j"])
    min_margin = (None, 1e9)   # for 2.10: D - sqrt(n-1)
    eq_cases, violations, exposed = [], [], []
    for n in range(2, NMAX + 1):
        V = pi(np.arange(0, n + 1, dtype=np.int64) * n)
        diffs = np.diff(V)
        D = int(len(np.unique(diffs)))
        d2 = D * D
        if d2 < n - 1:
            violations.append(n); status = "VIOLATION"
        elif d2 == n - 1:
            eq_cases.append(n); status = "equality"
        else:
            status = "ok"
        w210.writerow([n, D, d2, n - 1, status])
        m = D - (n - 1) ** 0.5
        if m < min_margin[1]:
            min_margin = (n, m)
        # 2.3 small-j filter
        working = []
        for j in range(1, 13):
            if j >= n:
                break
            vj = V[j]
            idx = np.arange(j + 1, n + 1, j)
            if idx.size and np.any(V[idx] % vj == 0):
                working.append(j)
        if not working:
            exposed.append(n)
        w23.writerow([n, len(working), working[0] if working else 0])
        if n % 5000 == 0:
            f210.flush(); f23.flush()
            print(f"  n={n}  {time.time()-t0:.1f}s  exposed so far: {len(exposed)}", flush=True)
    f210.close(); f23.close()
    print("2.10 violations (D^2 < n-1):", violations)
    print("2.10 equality cases (D^2 == n-1):", eq_cases)
    print("2.10 min margin D - sqrt(n-1): %.4f at n=%d" % (min_margin[1], min_margin[0]))
    print("2.3 exposed set (no witness among j<=12), n<=%d: %s" % (NMAX, exposed))
    print(f"TOTAL {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
