**Verification status: EXACT COMPUTATION**

# Windowed exclusion record for the k = 17 witness step of Erdős Problem #396: no witness in two disjoint contiguous windows totalling 50,600,000 candidates

## 1. The problem

Erdős Problem #396 asks: for every k, does there exist n with

> descFactorial n (k+1) ∣ centralBinom n,

i.e. the falling factorial n·(n−1)·…·(n−k) divides the central
binomial coefficient C(2n, n)? (Statement and reduction tree as
recorded in the program's probe report, `event-nov28/probe-396.md`,
§1, from the Left to Solve reduction files for Erdős #396.)

Known steps (same source): the cases k ≤ 4 are proved, with least
witnesses n = 1, 2, 2480, 8178, 45153 (k = 0, 1, 2, 3, 4); the cases
5 ≤ k ≤ 16 are proved from a single witness
n = 20021368432952099 due to Dehorty (OEIS A375077 lists smallest
witnesses only through k = 16, a(16) = 20021368432952099, Dehorty,
Jul 2026). The first open step is therefore the **k = 17 witness
step** (reduction step R1.H2.R1.H2):

> ∃ n, descFactorial n 18 ∣ centralBinom n.

**Indexing convention:** the step index k corresponds to
descFactorial n (k+1), i.e. k+1 factors; the open step k = 17
therefore means descFactorial n 18 — the 18 factors
n·(n−1)·…·(n−17).

No k = 17 witness is published in A375077, and the reduction file
itself states "The remaining existence question begins at k = 17."
(Dehorty's witness is the one recorded for Erdős Problem #396 —
Erdős Problems site, problem #396 — and in OEIS A375077.)

## 2. This record

Two disjoint contiguous windows — one at the Dehorty scale
(≈ 2.0×10¹⁶), one at the 10¹⁵ scale, widely separated — were
searched exhaustively for a k = 17 witness, in an initial probe
(`probe-396.md`) and a follow-up background run
(`probe-396-background.md`), using the same validated C++ checker
throughout. (The search loop in `search.cpp` is
`for (n = lo; n < hi; n++)`, i.e. half-open intervals; the inclusive
endpoints below are the half-open bounds minus one, confirmed
against the code and the run reports.)

- **Window A (Dehorty scale):** n ∈ [20021368432952099,
  20021368452552098] inclusive (= half-open [20021368432952099,
  20021368452552099)) — 19,600,000 candidates.
- **Window B (10¹⁵ scale):** n ∈ [1000000000000000,
  1000000030999999] inclusive (= half-open [1000000000000000,
  1000000031000000)) — 31,000,000 candidates.
- **Combined: 50,600,000 distinct candidates, 0 witnesses.** Of
  these, 48,800,000 were tested in the background run alone
  (segments: 9,200,000 + 16,400,000 + 9,600,000 + 13,600,000; see
  VERIFICATION.md for the segment table) and the remainder in the
  earlier probe.
- **Effect:** no k = 17 witness exists in either window. In
  particular, no witness lies in the 19,600,000 values starting at
  and including Dehorty's k ≤ 16 witness (n = 20021368432952099),
  and none lies in the first
  31,000,000 values at or above 10¹⁵. Dehorty's n is the first
  candidate of Window A: it was tested at k = 17 and excluded — it
  fails there, obstructed by exactly one prime (p = 39679; see the
  validation list in §3).

**What is NOT claimed.** Erdős #396 is not solved, and the k = 17
step remains open: a witness may exist anywhere outside these two
windows, and nothing here bounds where one could lie. No mechanism
toward finding a witness, and no sieve or structural candidate
generation, is disclosed or claimed — this is an exclusion record
over the two stated finite windows only. The 50,600,000 candidates
are in any case a negligible sample of the integers at this scale:
this exclusion is not evidence for or against a k = 17 witness
existing anywhere outside the two windows. Counting an additional
overlapping ~150,000-candidate slow-checker pass in the probe,
total tests performed were ≥ 50,750,000, but only the 50,600,000
distinct candidates above are claimed as coverage.

## 3. Method and implementation, in exact detail

Single implementation: `event-nov28/work-396/search.cpp` (C++,
compiled `g++ -O2`), rebuilt fresh for the background run as
`search_bg` and re-validated before searching.

- **Exact condition (per prime, via Kummer's theorem).** A candidate
  n passes iff for every prime p,
  v_p(∏_{i=0}^{17} (n−i)) ≤ carries_p(n), where
  carries_p(n) = #{i ≥ 1 : p^i ≤ 2·(n mod p^i)} = v_p(C(2n, n)).
  This is the same definition as the merged Lean certificate for
  the k ≤ 16 step.
- **Factorization.** Trial division by sieved primes (≤ 10⁵ in the
  fast path, ≤ 10⁶ in the exact path), then deterministic
  Miller–Rabin for 64-bit integers (base set {2, 325, 9375, 28178,
  450775, 9780504, 1795265022}) with Pollard rho for residuals.
- **Fast path (`checkFast`), with principled pruning only.** A
  residual prime factor r of any of the 18 interval numbers with
  r² > 2n and r > 34 has carries_r(n) = 0, so the candidate is
  rejected immediately; partial valuations are also checked against
  carry budgets as they accumulate (valuations only grow across the
  18 factors, so an early excess is final). The production search
  ran the fast path; the exact path (`check`) is the same condition
  without pruning, and a standalone single-candidate exact verifier
  (`verify1.cpp`, wrapping `check`) was built for the witness
  protocol — it was not needed, since no candidate passed.
- **Validation before searching (all five outcomes as expected).**
  n = 2480 at k = 2: PASS; n = 8178 at k = 3: PASS; n = 45153 at
  k = 4: PASS; Dehorty's n = 20021368432952099 at k = 16: PASS; the
  same n at k = 17: FAIL, obstructed by exactly one prime —
  p = 39679, with v_p(falling factorial) = 1 and carries_p(n) = 0.
  Separately, the fast checker agreed with the exact checker on
  300/300 random candidates near 10¹³ (`xtest`) — a consistency
  check *within* the single `search.cpp` codebase (the fast and
  exact paths share the factorization and carry code), not
  independent verification. The same five
  outcomes and the same 300/300 agreement were reproduced when the
  tooling was rebuilt and re-validated for the background run.
- **Integer width (checked against the code).** Candidates satisfy
  n < 2.01×10¹⁶ < 2⁶⁴, and every product of candidate-sized
  quantities is evaluated in `__uint128_t`: `mulmod` (Miller–Rabin
  and Pollard rho), the r² > 2n test in `checkFast`, and the p^i
  and 2n arithmetic in `carries`. The only plain 64-bit product is
  p·p in trial division (`stripSmall`), where p ≤ 10⁶, so
  p² ≤ 10¹². No overflow is possible in the check as written.
- **Run accounting (background run).** Two single-threaded processes
  in parallel, wrapped in hard timeouts; progress lines every
  200,000 tested candidates in `work-396/run{A,B}{,3}.err`, and
  checkpoints in `work-396/background-run.md`. Segment 1 was ended
  by an environment-level SIGTERM sweep (not the run's own timeout);
  its final positions are the last stderr progress lines, exact
  multiples of 200,000 tested. Segment 2 therefore restarted each
  window at last-progress n+1, re-testing a disclosed tail of
  < 200,000 candidates per window. The coverage intervals in §2 are
  contiguous with no gaps (within each window). Total
  background-run cost: ~1.56
  CPU-hours, ~71 minutes of search-segment wall time.

## 4. Honest scope

This is a brute-force exclusion over two windows at ~4,300–8,100
candidates/second. The prior witness a(16) ≈ 2.0×10¹⁶ was found by
Dehorty's exhaustive governor sieve, and a(17) is plausibly much
larger than any window reachable by brute-force scanning at this
rate; the negative result is therefore unsurprising and its value
is the precise windowed exclusion itself. A competitive further
search would need Dehorty-style sieve machinery (structural
candidate generation), not wider brute-force windows. The run is
resumable from n = 20021368452552099 (window A) and
n = 1000000031000000 (window B).

## Source + Provenance

Working records: `event-nov28/probe-396.md` and
`event-nov28/probe-396-background.md`, with tooling and run logs in
`event-nov28/work-396/`, in the program archive, 2026-11-28.
Provenance: Bucephalus agent(s), directed by Tanmay Patil.
