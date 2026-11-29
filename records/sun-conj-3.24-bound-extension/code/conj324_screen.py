#!/usr/bin/env python3
"""
Conjecture 3.24 (Sun, arXiv:1402.6641) -- bounded obstruction screen.

(i)  Every n > 3 is a + b with a, b in S1 = {k > 0 : k^{-1} mod p_k is prime}.
(ii) Every n >= 2 is a + b with a, b in S2 = {k > 0 : k is a primitive root mod p_k}.

Sun verified (i) to 1e8, (ii) to 3e5. This script:
  * builds S1, S2 for k <= K = 500,000 (p_k from the cached prime table);
  * validates representation counts against OEIS A242753 (a(11)=a(36)=a(46)=1,
    unordered) and A242748 (a(6)=a(7)=a(15)=1, unordered);
  * computes exact ordered representation counts for all n <= K via FFT
    convolution -> margins / zeros in the required ranges
    ((ii) range extends Sun's 3e5 bound to 5e5);
  * MODULAR OBSTRUCTION SCREEN: for moduli M = 2..64, the residues hit by
    S1, S2 (k <= 2e5) and whether the sumset R+R covers all residues mod M.
    A missed sumset residue would be a genuine covering obstruction; full
    coverage everywhere = no small-modulus obstruction exists.
"""
import numpy as np
import time, json

t0 = time.time()
K = 500_000
primes_all = np.load("primes_up_to_1600000000.npy", mmap_mode="r")
pk = np.asarray(primes_all[:K], dtype=np.int64)  # pk[k-1] = p_k
print(f"p_K = {pk[-1]}, {time.time()-t0:.1f}s", flush=True)

PMAX = int(pk[-1])
is_p = bytearray(b"\x01") * (PMAX + 1)
is_p[0:2] = b"\x00\x00"
for i in range(2, int(PMAX ** 0.5) + 1):
    if is_p[i]:
        is_p[i * i:PMAX + 1:i] = b"\x00" * ((PMAX - i * i) // i + 1)
print(f"sieve to {PMAX} done {time.time()-t0:.1f}s", flush=True)

ks = np.arange(1, K + 1, dtype=np.int64)

# ---- S1: inverse of k mod p_k prime ----
S1 = np.zeros(K + 1, dtype=bool)
for k in range(1, K + 1):
    if is_p[pow(int(k), -1, int(pk[k - 1]))]:
        S1[k] = True
print(f"S1: |S1 cap [1,{K}]| = {S1.sum()} (density {S1.mean():.4f}), {time.time()-t0:.1f}s", flush=True)

# ---- S2: k a primitive root mod p_k ----
# distinct prime factors of p_k - 1 via vectorized trial division
rem = (pk - 1).astype(np.int64)
facs = [[] for _ in range(K)]
small_primes = [int(p) for p in np.flatnonzero(is_p[:3000]) if p >= 2]
for ell in small_primes:
    mask = rem % ell == 0
    if not mask.any():
        continue
    idx = np.flatnonzero(mask)
    for i in idx:
        facs[i].append(ell)
    while mask.any():
        rem[mask] //= ell
        mask = rem % ell == 0
leftover = rem > 1
for i in np.flatnonzero(leftover):
    facs[i].append(int(rem[i]))  # leftover is prime (argued: >2739^2 > PMAX bound)
print(f"factorization done {time.time()-t0:.1f}s", flush=True)

S2 = np.zeros(K + 1, dtype=bool)
for k in range(1, K + 1):
    p = int(pk[k - 1]); phi = p - 1
    ok = True
    for ell in facs[k - 1]:
        if pow(int(k), phi // ell, p) == 1:
            ok = False; break
    S2[k] = ok
print(f"S2: |S2 cap [1,{K}]| = {S2.sum()} (density {S2.mean():.4f}), {time.time()-t0:.1f}s", flush=True)

np.savez("conj324_sets.npz", S1=S1, S2=S2, pk=pk)

def unordered_count(S, n):
    a = np.flatnonzero(S[:n])
    return int(sum(1 for x in a if x <= n - x and S[n - x]))

print("\n--- OEIS validation (unordered representation counts) ---")
for n, want in ((11, 1), (36, 1), (46, 1)):
    got = unordered_count(S1, n)
    print(f"A242753 a({n}) = {got} (OEIS: {want}) {'OK' if got == want else 'MISMATCH'}")
for n, want in ((6, 1), (7, 1), (15, 1)):
    got = unordered_count(S2, n)
    print(f"A242748 a({n}) = {got} (OEIS: {want}) {'OK' if got == want else 'MISMATCH'}")

def rep_counts(S):
    ind = S.astype(np.float64)
    size = 1
    while size < 2 * len(ind):
        size *= 2
    F = np.fft.rfft(ind, size)
    conv = np.fft.irfft(F * F, size)
    return np.rint(conv[:2 * K + 1]).astype(np.int64)

out = {}
for name, S, lo in (("S1_part_i", S1, 4), ("S2_part_ii", S2, 2)):
    cnt = rep_counts(S)
    seg = cnt[lo:K + 1]
    zeros = np.flatnonzero(seg == 0) + lo
    mn = int(seg.min()); n_at = lo + int(seg.argmin())
    print(f"\n{name}: n in [{lo},{K}]: zeros = {len(zeros)}"
          + (f" at {zeros[:20].tolist()}" if len(zeros) else "")
          + f"; min ordered margin = {mn} at n = {n_at}")
    small = np.argsort(seg)[:10] + lo
    print(f"  ten smallest-margin n: {[(int(n), int(cnt[n])) for n in small]}")
    out[name] = {"zeros": zeros.tolist(), "min_margin": mn, "min_at": n_at,
                 "density": float(S.mean())}

# ---- modular obstruction screen ----
print("\n--- modular obstruction screen (k <= 200,000) ---")
sub1 = np.flatnonzero(S1[:200_001])
sub2 = np.flatnonzero(S2[:200_001])
screen = {}
for M in range(2, 65):
    row = {}
    for nm, sub in (("S1", sub1), ("S2", sub2)):
        R = set((sub % M).tolist())
        SS = {(a + b) % M for a in R for b in R}
        row[nm] = {"residues_hit": len(R), "of": M,
                   "missing_residues": sorted(set(range(M)) - R),
                   "sumset_covers_all": len(SS) == M,
                   "sumset_missing": sorted(set(range(M)) - SS)}
    screen[M] = row
    flag = ""
    if not row["S1"]["sumset_covers_all"] or not row["S2"]["sumset_covers_all"]:
        flag = "  <-- SUMSET GAP"
    if row["S1"]["missing_residues"] or row["S2"]["missing_residues"]:
        flag += "  <-- RESIDUE GAP"
    print(f"M={M:2d}: S1 hits {row['S1']['residues_hit']:2d}/{M} sumset_all={row['S1']['sumset_covers_all']}; "
          f"S2 hits {row['S2']['residues_hit']:2d}/{M} sumset_all={row['S2']['sumset_covers_all']}{flag}")

with open("conj324_screen_results.json", "w") as f:
    json.dump({"ranges": out, "screen": screen}, f, indent=1)
print(f"\ntotal {time.time()-t0:.0f}s; saved conj324_screen_results.json + conj324_sets.npz")
