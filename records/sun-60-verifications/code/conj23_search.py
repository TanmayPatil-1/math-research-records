"""Conjecture 2.3 (Sun, Problems on Combinatorial Properties of Primes):
for every integer n > 1 there exist 1 <= j < k <= n with k = 1 (mod j) and
pi(j*n) | pi(k*n).

Search: verify for n in [N0, N1] using a prime table up to N1^2.
A FAILURE (no such pair) is a counterexample = complete disproof.
Checkpointing: appends one line per n to conj23_results.csv (flush per line),
so the run can be resumed/inspected at any point.

Independent cross-check of pi values: --verify-sample compares searchsorted
counts against sympy.primepi on random multiples.
"""
import sys, time, csv, os
import numpy as np

X = 1_600_000_000
primes = np.load(f"primes_up_to_{X}.npy").astype(np.int64)

def pi(x):
    return np.searchsorted(primes, x, side="right")

def find_witness(n):
    """Return (j,k) with j<k<=n, k=1 mod j, pi(jn)|pi(kn); or None."""
    mults = np.arange(1, n + 1, dtype=np.int64) * n
    V = pi(mults)  # V[t] = pi((t+1)*n), so pi(j*n) = V[j-1]
    for j in range(1, n):
        vj = V[j - 1]
        if vj == 0:
            continue
        # k = m*j + 1 (m >= 1) gives k = 1 (mod j), j < k <= n.
        # pi(k*n) = V[k-1] = V[m*j]; indices m*j run over arange(j, n, j).
        idx = np.arange(j, n, j)
        if idx.size:
            rem = V[idx] % vj
            if np.any(rem == 0):
                m = int(np.argmax(rem == 0))
                return (j, int(idx[m]) + 1)
    return None

def main():
    n0 = int(sys.argv[1]); n1 = int(sys.argv[2])
    assert n1 * n1 <= X, "prime table too small"
    out = "conj23_results.csv"
    done = set()
    if os.path.exists(out):
        with open(out) as f:
            for row in csv.reader(f):
                if row and row[0].isdigit():
                    done.add(int(row[0]))
    t0 = time.time(); checked = 0; worst = (0, 0)
    with open(out, "a", newline="") as f:
        w = csv.writer(f)
        for n in range(n0, n1 + 1):
            if n in done:
                continue
            wit = find_witness(n)
            if wit is None:
                w.writerow([n, "FAILURE", "", ""]); f.flush()
                print(f"*** COUNTEREXAMPLE CANDIDATE: n={n} has NO valid (j,k) ***", flush=True)
            else:
                w.writerow([n, "ok", wit[0], wit[1]]); f.flush()
                if wit[0] > worst[1]:
                    worst = (n, wit[0])
            checked += 1
            if checked % 500 == 0:
                print(f"  n={n}  checked {checked} this run  worst-j {worst}  {time.time()-t0:.1f}s", flush=True)
    print(f"DONE range [{n0},{n1}] new={checked} worst (n, smallest-witness-j) = {worst}  {time.time()-t0:.1f}s")

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--verify-sample":
        from sympy import primepi
        import random
        random.seed(42)
        bad = 0
        for _ in range(300):
            x = random.randint(2, X)
            if int(pi(np.array([x]))[0]) != int(primepi(x)):
                bad += 1
        print("sample pi mismatches vs sympy:", bad, "/300")
    else:
        main()
