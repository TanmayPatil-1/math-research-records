# Verification — sun-conj-3.16-strip

**Labels backed:** PROOF (§2 of NOTE.md) + EXACT COMPUTATION (§3).

## The proof component

The strip settlement is a self-contained mathematical argument,
reproduced in full in NOTE.md §2. It rests only on: 2 and 3 being
prime, p₂ = 3, and the floor inequality 2 ≤ (n − 2)/m < 3 for
2m + 2 ≤ n ≤ 3m + 1. It can be checked by hand; no computation is
involved and none is claimed.

## The computation component

- **Method.** Coverage reformulation: a prime p witnesses exactly the
  interval n ∈ [p + qm, p + qm + m − 1] for each good q. Exact margins
  #{valid p} for all n ≤ N are computed with numpy difference arrays
  in O(#good q × π(N)) time (~2 s per (m, form) at N = 10⁶). Margins
  are exact counts, not samples or estimates.
- **Forms tracked separately.** Margins were computed under Form A
  (OEIS A238134), Form B (OEIS A238701), and their disjunction; a zero
  under the disjunction would refute every reading. No zero occurred
  under any of the three, in any tier. Under the disjunction, a prime
  whose q is good under both forms counts once (see the margin
  definition in NOTE.md §3).
- **Exact coverage.** Tier 1 (m = 41…150, 2m + 2 ≤ n ≤ 1,000,000):
  109,978,880 pairs. Tier 2 (m = 151…600, 2m + 2 ≤ n ≤ 300,000):
  134,661,600 pairs. Tier 3 (m = 601…5000, 2m + 2 ≤ n ≤ 6m):
  49,284,400 pairs. Total: 293,924,880 unique (m, n) pairs (tiers
  disjoint in m). These counts are arithmetic consequences of the
  tier boundaries implemented in `code/conj316_probe.py` and are
  consistent with the per-m rows in
  `results/conj316_probe_results.json` (110 + 450 + 4,400 m-values,
  zero failures in every row).
- **Files in this folder.**
  - `code/conj316_probe.py`, `code/conj316_margins.py` — the probe and
    margin computation.
  - `results/conj316_probe_results.json` — per-m tier results backing
    the table in NOTE.md §3 (including the margin-1 boundary cases).
- **Consistency check.** The computation's margin-1 cases occur
  exactly at n = 2m + 2, matching the proof's boundary analysis —
  the computation and the proof agree where they overlap.
- **Brute-force cross-check.** The difference-array margin
  computation was cross-checked against direct brute-force
  enumeration from the definition — for each n, counting the primes
  p < n with ⌊(n − p)/m⌋ good, pair by pair, with no interval
  reformulation — for m ∈ {2, 3, 4, 5, 7, 10, 41, 42} at every
  n ≤ 3,000 and for m = 41..50 at every n ≤ 5,000, under Form A,
  Form B, and their disjunction. The two computations agree at
  every (m, n) in every form (74,018 (m, n) pairs per form).
- **Provenance.** Bucephalus agent, 2026-11-27, directed by Tanmay
  Patil. Source document: `sun60/FEASIBILITY_316_324.md`.
