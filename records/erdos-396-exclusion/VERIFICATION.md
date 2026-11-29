# Verification — erdos-396-exclusion

**Labels backed:** EXACT COMPUTATION — and only that label.

Justification, label by label:

- **EXACT COMPUTATION: backed.** Every candidate in the two stated
  windows was decided by an exact integer condition (per-prime
  Kummer-carry comparison, §3 of NOTE.md), not by sampling,
  floating-point approximation, or a probable-prime test: the
  factorization uses trial division plus the Miller–Rabin base set
  {2, 325, 9375, 28178, 450775, 9780504, 1795265022}, which is
  deterministic for all n < 2⁶⁴, with Pollard rho for residuals.
  The fast path's two prunings are proved rejections (a residual
  prime r with r² > 2n and r > 34 has carries_r(n) = 0; accumulated
  valuations only grow), and the fast checker agreed with the
  unpruned exact checker on 300/300 random candidates near 10¹³.
- **INDEPENDENTLY REPRODUCED: NOT claimed.** No second, independent
  implementation re-ran any part of the search. The fast-vs-exact
  `xtest` agreement is a consistency check *within* the single
  `search.cpp` codebase (the two paths share the factorization and
  carry code), and `verify1.cpp` is a wrapper that literally
  `#include`s `search.cpp`'s exact checker. Neither is an
  independent re-implementation.
- **INDEPENDENT CROSS-VALIDATION: NOT claimed**, for the same
  reason: there is no independent implementation to cross-validate
  with. The validation cases below check the checker against known
  witnesses; they do not independently re-derive the exclusion.
- **PROOF / LEAN-VERIFIED: NOT claimed.** No witness was found, so
  there is nothing to certify, and no Lean proof was attempted.
- **HEURISTIC-NEGATIVE SCREEN: NOT claimed** — the screen label
  would understate the record; the check per candidate is exact.

## Validation evidence

Validation was run twice — in the probe and again after a fresh
rebuild (`search_bg`) before the background search — with identical
outcomes both times (`probe-396.md` §2; `probe-396-background.md`,
"Sanity / validation"; `work-396/background-run.md`):

| Case | Expected | Outcome |
|---|---|---|
| n = 2480, k = 2 | PASS | PASS |
| n = 8178, k = 3 | PASS | PASS |
| n = 45153, k = 4 | PASS | PASS |
| n = 20021368432952099 (Dehorty), k = 16 | PASS | PASS |
| n = 20021368432952099, k = 17 | FAIL | FAIL, obstructed by exactly one prime: p = 39679, v_p = 1, carries = 0 |

Note on wording: these are five validation *outcomes* — three small
proved witnesses, Dehorty's witness at its own level, and Dehorty's
witness as a negative control at k = 17. Only one of the five is a
Dehorty case. Fast-vs-exact checker agreement: 300/300 random
candidates near 10¹³, in both the probe and the background run.

## Run evidence

Background run segments (`probe-396-background.md`, segment table;
`work-396/background-run.md`; per-200,000 progress lines in the
`.err` files, final lines inspected):

| Segment | Window | Tested | Witnesses |
|---|---|---|---|
| 1 (A2) | [20021368433752099, 20021368442952098] (Dehorty scale) | 9,200,000 | 0 |
| 1 (B2) | [1000000001000000, 1000000017399999] (10¹⁵ scale) | 16,400,000 | 0 |
| 2 (A3) | [20021368442952099, 20021368452552098] (Dehorty scale) | 9,600,000 | 0 |
| 2 (B3) | [1000000017400000, 1000000031000000) (10¹⁵ scale; window exhausted, `DONE tested=13600000 found=0` in `runB3.out`/`.err`) | 13,600,000 | 0 |
| **Background run total** | | **48,800,000** | **0** |

Combined with the probe (800,000 distinct candidates in window A —
inferred: the probe report records ≥ 950,000 tested in window A
including an overlapping ~150,000-candidate slow-checker pass, and
the distinct split follows the background report's combined
coverage table; 1,000,000 in window B), coverage with no gaps
within each window is:

- Window A: [20021368432952099, 20021368452552098] inclusive
  (= half-open [20021368432952099, 20021368452552099), the form in
  the run reports; the search loop is `for (n = lo; n < hi; n++)`)
  — 19,600,000.
- Window B: [1000000000000000, 1000000030999999] inclusive
  (= half-open [1000000000000000, 1000000031000000)) — 31,000,000.
- **Combined: 50,600,000 distinct candidates, 0 witnesses.** The
  two windows are disjoint and widely separated (≈ 2.0×10¹⁶ vs
  10¹⁵); "contiguous" describes the coverage inside each window,
  and the union is not one contiguous interval.

Accounting caveat (disclosed in both source reports): segment 1 was
killed by an environment-level SIGTERM sweep; its endpoints are the
last recorded progress lines, and segment 2 re-tested a tail of
< 200,000 candidates per window. The 48,800,000 figure is the sum of
the recorded segment counts; the 50,600,000 figure counts distinct
candidates in the union of the two windows and does not
double-count the
re-tested tails or the probe's overlapping ~150,000-candidate
slow-checker pass.

## Files

Source artifacts in the program archive (this draft is local; no
files were copied into the repo staging tree):

- `event-nov28/probe-396.md` — probe report (statement, inventory,
  validation, initial search).
- `event-nov28/probe-396-background.md` — background-run report
  (segment table, combined coverage, budget).
- `event-nov28/work-396/search.cpp` — the checker/search
  implementation (exact + fast paths; `validate` mode encodes the
  five validation cases above).
- `event-nov28/work-396/verify1.cpp`, `xtest.cpp` — single-candidate
  exact verifier (unused; no witness) and fast-vs-exact tester.
- `event-nov28/work-396/background-run.md` — checkpoint log.
- `event-nov28/work-396/runA.err`, `runB.err`, `runA3.err`,
  `runB3.err`, `runB3.out` — per-segment progress/output logs.

## Provenance

Bucephalus agent(s), 2026-11-28, directed by Tanmay Patil. Source
documents: `event-nov28/probe-396.md`,
`event-nov28/probe-396-background.md`.
