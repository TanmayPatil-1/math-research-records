**Verification status: EXACT COMPUTATION (bounded cycle census, §2.2) + INDEPENDENT CROSS-VALIDATION (the three X = 5 cycles, §2.2) + HEURISTIC-NEGATIVE SCREEN (the Prize 2 orbit diagnostic, §2.1 — diagnostic only, proves nothing)**

# Althöfer Prizes 1 & 2: bounded orbit diagnostics for the X·n + 1 odd-part dynamics family

## 1. The problems

Primary source: I. Althöfer, "Collatz prizes" page
(althofer.de/collatz-prizes.html, last updated November 26, 2026;
full text transcribed in the working record's `TERMS.md`, fetched
2026-11-27).

- **Prize 1 (€25):** "Prove or disprove that there exists some odd
  number X larger or equal to 5 and an odd number n(0), such that
  starting value n(0) leads to infinity under the rule
  n(t+1) = X*n(t) + 1 and subsequent halfing."
- **Prize 2 (€50):** "Prove or disprove that n(0) = 1 leads to
  infinity under the rule n(t+1) = 9*n(t) + 1 and subsequent
  halfing."

Terms (same page): computer-assisted proofs are fine if correct;
solutions only until December 31, 2037; first solution only; no
payment for partial results is offered anywhere on the page.

The rule is the odd-to-odd map, on odd n,

> T_X(n) = odd part of (X·n + 1) = (X·n + 1) / 2^{v₂(X·n+1)}.

"Leads to infinity" means the orbit is **unbounded** — not merely
"never reaches 1". This matters for decisiveness throughout: a
nontrivial cycle is a bounded orbit that never reaches 1, so a cycle
neither proves nor disproves Prize 1's existence claim; for Prize 2,
a cycle on the orbit of 1 (or reaching 1) would *disprove* the
statement, while the "prove" direction requires a proof that that
specific orbit is unbounded.

**Scope of this record.** This record covers diagnostics for Prizes
1 and 2 **only**. It contains nothing about any other Althöfer prize.
Both prizes remain **OPEN**. Nothing in this record is a solution, a
partial solution, or a mechanism toward a solution; it is honest
diagnostic data, included only as a completeness item in this
repository's records section. Nothing was submitted anywhere.

## 2. This record

### 2.1 Prize 2 diagnostic (X = 9, n₀ = 1) — DIAGNOSTIC ONLY

The single orbit of 1 under T₉ was run for **50,000 accelerated
steps** (one accelerated step = one application of T₉: multiply by
9, then divide out the full power of 2) with full cycle detection
(every iterate stored and checked against all previous iterates).

- **Outcome: no cycle and no return to 1 within 50,000 steps**
  (`prize2_result.json`: outcome `cap_steps`, cycle `null`).
- The iterate size grew to a **maximum of 58,994 bits**
  (≈ 17,760 decimal digits), attained at step 49,999; the value at
  step 50,000 was 58,992 bits (checkpoint log, `prize2_log.txt`).
- Mean growth over the run ≈ **1.180 bits/step**
  (58,994 / 50,000), close to the standard heuristic drift
  log₂(9/4) ≈ 1.170 bits/step.

**This proves nothing, and the record says so plainly.** A finite
trajectory's growth does not certify divergence: the orbit could in
principle turn around, reach 1, or enter a cycle at any later step.
The observation is *consistent with* divergence and is recorded only
as a heuristic-negative screen — negative in the sense that the one
certificate-shaped outcome that would have settled Prize 2 on the
disproof side (an exact recurring state on this orbit) did **not**
occur within the run. No rigorous modular invariant for this orbit
was found in this pass. Note also that X = 9 lies in the
expected-divergence regime — the standard heuristic drift
log₂(9/4) ≈ 1.170 bits/step is positive — so finding no cycle on
this orbit is the expected outcome and is, on its own, not
informative. Prize 2 verdict: **OPEN**.

### 2.2 Prize 1 diagnostic — bounded cycle survey

A bounded survey (not extended beyond these limits) was run with
exact integer arithmetic:

- **Range:** odd X = 5, 7, …, 99 (48 values); odd starting values
  n₀ ≤ 499 (250 starts per X).
- **Caps per orbit:** 3,000 accelerated steps, or 300 decimal digits
  of iterate size, whichever came first.
- **Cycles detected — with the classifier's convention disclosed.**
  The survey's classifier (`orbit_engine.py`, `orbit()`) tests
  arrival at 1 *before* it tests for a repeated iterate, so every
  trajectory that reaches 1 is bucketed `one`, never `cycle`. That
  convention hides two genuine cycles, disclosed here: the trivial
  cycle {1, 3} at X = 5 (trajectories entering it are bucketed
  `one`), and the one-element cycle {1} at the Mersenne values
  X = 7, 15, 31, 63 — for X = 2^j − 1, 1 is a fixed point of T_X
  (§2.3), so the start n₀ = 1 itself has the constant orbit {1},
  bucketed `one` (as are the other starts at those X whose
  trajectories reach 1 and thereby enter that fixed point). With
  the convention disclosed: **Among the bounded trajectories
  examined, all outcomes classified as cycle occurred at X = 5.
  Trajectories reaching 1 were classified separately as one,
  including the trivial fixed point at X = 2^j − 1.** All three
  X = 5 cycles are classical, previously known 5x + 1 cycles —
  none is new:
  - {13, 33, 83}: 13 → 33 (v₂ = 1), 33 → 83 (v₂ = 1), 83 → 13 (v₂ = 5);
  - {17, 43, 27}: 17 → 43 (v₂ = 1), 43 → 27 (v₂ = 3), 27 → 17 (v₂ = 3);
  - {1, 3} (the trivial cycle containing 1): 1 → 3 (v₂ = 1),
    3 → 1 (v₂ = 4).
- For every X in 5..99 other than 5 and the Mersenne values
  7, 15, 31, 63, **no cycle was reached from any surveyed start
  within the caps**; at the Mersenne values the only cycle reached
  is the fixed point {1} just described. Of the 12,000 trajectories
  (48 values of X × 250 starts), **11,914 hit a cap and are
  undecided — not cycle-free**: 151 hit the 3,000-step cap (all at
  X = 5) and 11,763 hit the 300-digit cap. Only 86 trajectories
  terminated within the caps: 65 reached 1 and 21 reached a
  nontrivial cycle (all at X = 5). Per-X examples: 19 starts for
  X = 5 reached 1 and 21 reached a cycle, of 250; 7 starts reached
  1 for each of X = 7 and X = 9 — full per-X tallies in
  `survey_summary.json` / `survey_log.txt`.

**Decisiveness: none.** None of these cycles settles Prize 1 — the
prize asks whether *some* orbit is unbounded, and a cycle is a
bounded orbit, which neither proves nor disproves the existence
claim. Equally, "no cycle reached" is exact only in the bounded
form stated: within the surveyed starts and caps. A cycle reachable
only beyond 3,000 steps or beyond the 300-digit size cap would not
have been seen, and no claim of that stronger kind is made.

### 2.3 An elementary observation (textbook-class, no novelty claimed)

> 1 is a fixed point of T_X if and only if X = 2^j − 1 for some j.

This is an elementary one-line fact, included only because it
organizes the survey data (it explains why the starts that reach 1
behave as they do at Mersenne X); **no novelty is claimed for it.**
Proof, as in the working record: T_X(n) = n with n odd forces
X·n + 1 = n·2^j, i.e. n·(2^j − X) = 1, hence n = 1 and X = 2^j − 1;
in fact the argument shows no other fixed points exist for any X.
Computational spot-checks in the verifier: T₇(1) = T₁₅(1) =
T₃₁(1) = T₆₃(1) = 1 with v₂(X + 1) = 3, 4, 5, 6 respectively, and
T_X(1) ≠ 1 for X = 5, 9, 11, 13 (`verify_log.txt`). The observation
rules out the cheapest certificate shape for Prize 1 at non-Mersenne
X and does not bear on divergence.

**What is NOT claimed.** No prize is solved or partially solved; no
orbit is proved divergent or proved bounded; no cycle found is new;
the fixed-point observation is not new; no modular invariant was
found; nothing here is a mechanism toward a solution of either
prize.

## 3. Method and implementations, in exact detail

All arithmetic is exact (Python arbitrary-precision integers).

- `orbit_engine.py` — implementation #1 (primary). Computes T_X(n)
  by dividing X·n + 1 by its lowbit (2^{v₂}). Prize 2 mode: single
  orbit of 1 under X = 9, manual checkpointed loop (checkpoint every
  5,000 steps), storing every iterate in a seen-set for exact cycle
  detection; writes `prize2_result.json`, logged in
  `prize2_log.txt` (runtime 1.7 s). Survey mode: for each odd
  X = 5..99 and each odd n₀ ≤ 499, iterates with the caps of §2.2,
  classifying each orbit as `one` / `cycle` / `cap_steps` /
  `cap_size` — with the ordering disclosed in §2.2: the arrival-at-1
  test is applied before the repeated-iterate test, so trajectories
  reaching 1 (including entries into the {1, 3} cycle at X = 5 and
  into the fixed point at Mersenne X) are classified `one`;
  writes `survey_summary.json` (per-X tallies),
  `survey_cycles.json` (cycles found), logged in `survey_log.txt`.
  Note: `survey_cycles.json` stores the two nontrivial X = 5 cycles;
  the trivial {1, 3} cycle is recorded in `verify_log.txt` and the
  working record's report.
- `verify_cycles.py` — implementation #2 (independent verifier).
  Deliberately different code path: computes T_X by repeated halving
  in a while loop instead of lowbit division. It recomputes each of
  the three claimed X = 5 cycles step by step from scratch, checking
  every transition and closure, and runs the fixed-point spot-checks
  of §2.3. Output: `verify_log.txt` — all three cycles "CLOSED and
  verified", all spot-checks as stated. It does **not** re-run the
  survey; the census's negative part (no cycles for
  X ∉ {5, 7, 15, 31, 63}, per the §2.2 disclosure) rests on
  implementation #1 alone.

## 4. Honest scope

This is the lowest-priority record in this repository, and it is
written to read that way. The Prize 2 component is a finite
trajectory diagnostic whose growth figure is a heuristic observation,
not evidence in any proof sense. The Prize 1 component is an exact
but *bounded* census whose only positive objects are three classical
cycles that decide nothing about the prize as actually phrased, plus
one elementary fixed-point fact. The working record's bottom line,
adopted here verbatim in substance: both prizes remain open, no
certificate-shaped result was obtained, and the project is parked
with no follow-on campaigns.

## Source + Provenance

Working record: `althofer-prizes/REPORT.md` in the program archive
(2026-11-27), with `TERMS.md` (prize terms, primary source
althofer.de/collatz-prizes.html, last updated November 26, 2026),
`orbit_engine.py`, `verify_cycles.py`, `prize2_log.txt`,
`prize2_result.json`, `survey_log.txt`, `survey_summary.json`,
`survey_cycles.json`, `verify_log.txt`.
Provenance: Bucephalus agent(s), directed by Tanmay Patil; working
record 2026-11-27.
