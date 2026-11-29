# A304081 coverage ledger

**Creator:** Tanmay Patil (University of Florida) — campaign design,
direction, and this archive. **AI involvement:** the search campaign and
this package were produced with substantial AI assistance (engine code
and analysis drafted and run by AI agents under the creator's
direction; the Lean components were machine-checked as described
below). No independent human or peer review is claimed.

**Archived copy:** doi:10.5281/zenodo.24644838
(https://doi.org/10.5281/zenodo.24644838)

## What this is

A public, extensible ledger of counterexample-search coverage for
Zhi-Wei Sun's conjecture at OEIS A304081: that for every n > 7, some
term t = 2^k + (1 + (n mod 2))·5^m (k, m ≥ 0) is squarefree and leaves
an odd prime difference n − t. Sun offers $250 for the first
counterexample and $2,500 for the first proof. This repository exists
so that the next investigator does not redo finished work: it records
exactly which parts of a structured search plan were completed, with
the logs to prove it, plus a Lean-verified validation layer and the
density-budget analysis of the one known proof-side obstruction
mechanism.

## Coverage statement (final, 2026-11-28)

The campaign tested values in **selected residue classes** modulo
9,699,690 (stage 3 and most of stage 4) and 510,510 (stage 2 and
the remaining stage-4 items), over ranges up to 2×10^13,
decomposed into a 38,552-item plan (`plan.txt`). Per machine:

| run | items sealed | values tested | candidates |
|-----|--------------|---------------|------------|
| Mac (Apple M3, `src/engine.c`) | 18,575 / 38,552 | 36,209,442,186 | 0 |
| VM tail slice (`src/vmslice.c`) | 1,392 / 5,624 | 2,698,601,638 | 0 |
| **combined** | | **38,908,043,824** | **0** |

We report counterexample-search coverage for OEIS A304081 in
selected arithmetic progressions extending up to 2×10^13. The
campaign tested 38,908,043,824 distinct integers (checkpoint
basis), of which 38,907,425,328 are in sealed plan items, and
reported no counterexample candidates. This coverage is noncontiguous and does
not establish a new contiguous verification bound, resolve the
conjecture, or qualify for either advertised prize. (Distinctness
is exact, not assumed: `src/union_coverage.py` normalizes every
covered progression to modulus 9,699,690, merges the resulting
index intervals, and obtains a union cardinality of exactly
38,908,043,824 on the checkpoint basis — zero overlap.)

Full accounting — including the VM's 618,496 in-flight (unsealed)
values inside its checkpoint total, and the sealed combined
figure 38,907,425,328 — is in `COVERAGE.md`, which is the canonical
record. The Mac totals were independently reconstructed from the raw
chunk log by `src/check_coverage.py` (18,575 items, 36,209,442,186
values, 728,866 chunk records, 0 duplicates), agreeing with the final
checkpoint on every figure. The two machines' totals rest on
different evidence: the Mac totals are bound by that independent
chunk-log reconstruction; the VM totals rest on progress-log
arithmetic and the engine stdout log, and item 76's
sealed-but-unlogged prefix (561,152 values) is a lower evidence tier
than the logged segments (see `COVERAGE.md`).

**Scope of the totals.** 19,967 of 38,552 plan items sealed
(51.8%); the tested set is ≈0.19% of the integers up to 2×10^13,
concentrated in the selected residue classes; unselected classes
are untested at any height and nothing is extrapolated from the
selected ones. A plan item is a bounded segment of one residue
class (see `COVERAGE.md` for the definition and the plan's item
structure); totals above are as of the final checkpoints,
2026-11-28.

**Framing — please read before citing any number here.** This is deep
coverage in selected residue classes. It is **not** a contiguous
verification range: values outside the selected classes were not
tested at any height. It is **not** a new verified bound for the
conjecture. It is **not** a claim on either prize. OEIS A304081's
contiguous verification through 2×10^10, due to earlier work by
others, is a different kind of statement and is the contiguous
verification bound reported in OEIS A304081 (2×10^10), retrieved
2026-11-28.

## What is Lean-verified, and what is not

The Lean files in `lean/` (Lean 4.36.0, Mathlib v4.36.0) verify the
following, each with an axiom audit showing only `propext`,
`Classical.choice`, `Quot.sound` (in particular, no `native_decide`):

1. **`lean/Ledger.lean` — ledger validator.** The 50,000-value chunk
   partition used to reconstruct coverage from the raw log is proved
   correct (`chunk_covers`, `chunkLen_sum`: a plan item's chunks are
   disjoint, contiguous, and sum to the item's length), and the
   recorded per-machine totals are verified as exact arithmetic on
   the logged figures: Mac 18,199 + 376 = 18,575 sealed items; VM
   2,697,421,990 in logged sealed segments + 561,152
   sealed-but-unlogged values (item 76's pre-resume prefix) +
   618,496 in-flight values (item 1393's tested prefix) =
   2,698,601,638; Mac + VM = 38,908,043,824 on the checkpoint
   basis, 38,907,425,328 sealed (`validateLedger_ok`,
   `combined_tested`, `combined_sealed`).
   Axiom audit: `chunk_covers`, `chunkLen_sum` — `propext`,
   `Quot.sound`; `validateLedger_ok`, `combined_tested` — no axioms.
   Scope note: `Ledger.lean` proves arithmetic over constants
   transcribed from the logs; it does not by itself prove the
   constants match the logs — that binding is provided by
   `src/check_coverage.py` (Mac) and the documented progress-log
   arithmetic (VM).
2. **`lean/Density.lean` — density-budget arithmetic.** Exact orders
   and fiber densities for the covering primes p ∈ {3, 7, 11, 13, 17,
   19, 31, 37, 41, 61}; exact rational budgets on the computed grid
   (L = 2, 4, 8 → 1/2; 6 → 2/3; 12, 24 → 3/4; 36 → 5/6; 48 → 13/16;
   60 → 21/20), with L = 60 the first crossing of 1 on that grid
   (`budget_60`, `budget_crossing`); G(L) = gcd(2^L − 1, 5^L − 1)
   values and factorizations, including completeness of the L = 60
   prime list (`prime_dvd_G60`); and the c = 1 / c = 2 density
   identity (`density_parity_invariant`). Axiom audit: all four
   headline theorems — `propext`, `Classical.choice`, `Quot.sound`.
   Budgets for larger periods (up to L = 110,880 → ≈1.50) were
   computed in Python only, are **not** Lean-verified, and are labeled
   as such in `docs/density-budget.md`.
3. **`lean/Checker.lean` — single-candidate checker.** A executable
   checker for the A304081 property of a single n, faithful to
   `verify_zero.py`, with its correctness proved against the
   mathematical definition: `hasRep_iff` (the checker finds a
   representation iff one exists) and `isZero_iff` (the checker
   certifies a counterexample iff n is one), plus decide-checked
   tests on the small primes 11–47 (`test_hasRep_47`). Axiom audit:
   all three — `propext`, `Classical.choice`, `Quot.sound`.
   Correspondence with the source statement, checked by hand
   against OEIS A304081 (retrieved 2026-11-28), where Zhi-Wei Sun's
   comment records "Conjecture: a(n) > 0 for all n > 7": the formal
   definition matches point for point — the domain is n > 7; the
   exponents range over k, m ≥ 0, zero exponents included (the
   2^0 and 5^0 terms are enumerated); the term t must be
   squarefree; and n − t must be an odd prime (the checker requires
   3 ≤ n − t and primality). The checker decides existence of a
   representation, so the OEIS count's pair-versus-term
   distinction does not arise.
4. **`lean/Equivalence.lean` — A304081 / A304122 equivalence.** For
   every n, the A304081 representation property holds iff the
   A304122 one does (`rep81_iff_rep122`), proved by the parity case
   analysis: three inert rows (even-grid k = 0, odd-grid k = 0,
   odd-grid k = 1 via 4 ∣ t) and the live rows by doubling, using
   Squarefree (2s) ↔ Squarefree s for odd s. Axiom audit:
   `propext`, `Classical.choice`, `Quot.sound`.

**The boundary, stated plainly:** the Lean-verified claims above are
listed separately from the engine-checked claims, and nothing here
implies that Lean re-executed the search. The 38.9 billion values were
tested by the C engines; Lean validates the ledger's arithmetic and
structure, the density arithmetic, the single-candidate checker's
correctness, and the equivalence of the two formulations — not the
search itself.

## Repository layout

```
README.md               this file
COVERAGE.md             the ledger: per-machine counts, plan, checkpoints, accounting
COVERAGE_AUDIT.md       pre-publication reconciliation of every figure, arithmetic shown
CONTRIBUTING.md         how to extend the ledger (PR rules + template)
LICENSE-MIT             MIT license (code)
LICENSE-CC-BY-4.0       CC BY 4.0 license (text and data)
OEIS_COMMENT_DRAFT.md   draft OEIS comment (submission is the creator's own later step)
plan.txt                the 38,552-item search plan
verify_zero.py          independent single-candidate verifier (prints VERIFIED ZERO)
src/engine.c            the Mac campaign engine (C11, pthreads)
src/vmslice.c           the VM tail-slice engine
src/check_coverage.py   coverage reconstruction / verification script
src/union_coverage.py   exact union (distinct-integer) coverage accounting
data/mac/               checkpoint, chunk-level coverage log, progress + run logs
data/vm/                checkpoint, coverage log, progress log, engine stdout
lean/Ledger.lean        ledger validator (chunk partition + totals arithmetic)
lean/Density.lean       covering-obstruction density budget, exact arithmetic
lean/Checker.lean       single-candidate checker, proved correct vs the definition
lean/Equivalence.lean   A304081 / A304122 parity equivalence
docs/density-budget.md  the parked covering thread, documented
tests/engine_diff_test.py  differential test: shipped engines vs verify_zero.py
tests/union_control.py     positive control for the union accounting
tests/*.log                outputs of the two test scripts
```

## Reproducing the verification

```
python3 src/check_coverage.py plan.txt data/mac   # reconstructs Mac coverage from the log
python3 src/union_coverage.py                     # exact distinct-integer (union) coverage accounting
python3 verify_zero.py <n>                        # certify a single candidate (VERIFIED ZERO or a representation)
python3 tests/union_control.py                    # positive control: synthetic overlaps are detected
python3 tests/engine_diff_test.py                 # differential test: shipped engines vs verify_zero.py
```

Lean components (with the Mathlib v4.36.0 environment):

```
lake env lean lean/Ledger.lean       # each file is self-contained
lake env lean lean/Density.lean
lake env lean lean/Checker.lean
lake env lean lean/Equivalence.lean
```

Each file ends with `#print axioms` lines for its headline theorems.

## Extending this ledger

See `CONTRIBUTING.md`. New coverage is added by pull request with
per-item logs and exact checkpoint state, must pass the verification
script, and must keep this repository's framing: selected residue
classes — never a contiguous range, never a new verified bound, never
a prize claim.

## Related records

- OEIS A304081 (the conjecture; contiguous verification through
  2×10^10 by others) and A304122 (the companion formulation).
- `docs/density-budget.md`: the Erdős covering obstruction — the
  density budget exceeds 1 from period 60, so the covering route is
  not excluded by counting; it is parked as a documented open thread
  (greedy set-cover saturates at 82–85%; the exact-cover step was not
  attempted).
