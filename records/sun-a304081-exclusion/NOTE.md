# Exclusion coverage in selected residue classes for Zhi-Wei Sun's conjecture (OEIS A304081): a coverage ledger

**Author:** Tanmay Patil (University of Florida)
**Date:** November 2026 (campaign final state: 28 November 2026)
**License:** CC BY 4.0 (this note, the ledger text, and the data);
code in the accompanying package is MIT — see `LICENSE-CC-BY-4.0`
and `LICENSE-MIT`.
**AI disclosure:** this campaign and this note were produced with
substantial AI assistance. See `AI_DISCLOSURE.md`. No independent
human or peer review is claimed.

> **Format note (pre-deposit):** no LaTeX source for this note exists
> in the research workspace, so the deposit-ready form is this
> Markdown text. If a PDF is wanted at deposit time, render this file
> unchanged; do not reword the coverage statements in the process.

## 1. The conjecture

OEIS A304081 records Zhi-Wei Sun's conjecture that for every n > 7
there exist k, m ≥ 0 such that the term

    t = 2^k + (1 + (n mod 2)) · 5^m

is squarefree and n − t is an odd prime. Sun offers $250 for the
first counterexample and $2,500 for the first proof. Prior work by
others has verified the conjecture contiguously through 2×10^10;
that contiguous verification is a different kind of statement from
everything reported here and is the contiguous verification bound
reported in OEIS A304081 (2×10^10), retrieved 2026-11-28.

## 2. What was done

A counterexample search was run over a structured plan of 38,552
items (`plan.txt`): half-open ranges inside **selected residue
classes** modulo 510,510 (stage 2 and part of stage 4) and
9,699,690 (stage 3 and the rest of stage 4), over ranges up to
2×10^13. Two C engines executed the plan — the Mac
campaign engine (`src/engine.c`) and a VM tail-slice engine
(`src/vmslice.c`) running a 5,624-item tail slice of the same plan
structure. Items were sealed in plan order, in chunks of 50,000
consecutive values, with per-chunk logs shipped in the package
(`data/`), so every figure below is reconstructible from the logs
alone (see `COVERAGE.md` and `COVERAGE_AUDIT.md`).

## 3. Result

We report counterexample-search coverage for OEIS A304081 in
selected arithmetic progressions extending up to 2×10^13. The
campaign tested 38,908,043,824 distinct integers (checkpoint
basis, final checkpoints of 2026-11-28), of which 38,907,425,328
are in sealed plan items, and reported no counterexample
candidates. This coverage is noncontiguous and does
not establish a new contiguous verification bound, resolve the
conjecture, or qualify for either advertised prize.

| run | items sealed | values tested | candidates |
|---|---|---|---|
| Mac (Apple M3, `src/engine.c`) | 18,575 / 38,552 | 36,209,442,186 | 0 |
| VM tail slice (`src/vmslice.c`) | 1,392 / 5,624 | 2,698,601,638 | 0 |
| **combined** | | **38,908,043,824** | **0** |

No counterexample was found in the covered classes.

Accounting detail (full reconciliation in `COVERAGE_AUDIT.md`): the
combined figure uses both machines' checkpoint `tested` counters and
therefore includes the VM's 618,496 in-flight (unsealed) values —
the tested prefix of its item 1393. The sealed combined total is
38,907,425,328, of which 38,906,864,176 is in the shipped segment
logs; the remaining 561,152 values are item 76's pre-resume segment
(the item was interrupted and resumed mid-item; its shipped segment
line covers only the post-resume part — see the addendum to
`COVERAGE_AUDIT.md`). Distinctness is exact: `src/union_coverage.py`
normalizes every covered progression to modulus 9,699,690, merges
the resulting index intervals, and obtains a union cardinality of
exactly 38,908,043,824 on the checkpoint basis (38,907,425,328
sealed), with zero overlap. The Mac totals were independently
reconstructed from the raw chunk log by `src/check_coverage.py`
(18,575 items, 36,209,442,186 values, 728,866 chunk records, 0
duplicates), agreeing with the final checkpoint on every figure.

## 4. Framing — what this result is, and is not

This is deep coverage in **selected residue classes**. It is **not**
a contiguous verification range: values outside the selected classes
were not tested at any height. It is **not** a new verified bound for
the conjecture. It is **not** a claim on either prize. The result is
recorded as an extensible ledger so that the next investigator does
not redo finished work. Only 19,967 of 38,552 plan items were sealed
(51.8%), and the tested set is ≈0.19% of the integers up to 2×10^13;
nothing is extrapolated from the selected classes to the unselected
ones.

## 5. What is Lean-verified, and what is engine-checked

The package contains two kinds of verification, stated separately
wherever both appear:

- **Engine-checked (not Lean-verified):** the 38,908,043,824 tested
  values and the zero-candidate outcome. These rest on the two C
  engines, their checkpoints, and the shipped chunk logs, plus the
  independent Python reconstruction of the Mac coverage
  (`src/check_coverage.py`) and the single-candidate verifier
  (`verify_zero.py`). Lean did **not** re-execute the search.
- **Lean-verified (Lean 4.36.0 / Mathlib v4.36.0, axiom-audited):**
  the validation layer in `lean/` — the ledger validator
  (`Ledger.lean`: chunk partition and totals arithmetic) and the
  density-budget arithmetic (`Density.lean`) compile clean with
  axioms only `propext`, `Classical.choice`, `Quot.sound`.
  `Ledger.lean` proves arithmetic over constants transcribed from
  the logs; it does not by itself prove the constants match the
  logs — that binding is provided by `src/check_coverage.py` (Mac)
  and the documented progress-log arithmetic (VM). The
  single-candidate checker (`Checker.lean`) and the A304081 ↔
  A304122 parity equivalence (`Equivalence.lean`) are part of the
  package's verification layer; their final compile status is
  recorded in the package's compile logs and in the README's Lean
  section, and no claim in this note depends on them beyond what
  those logs show. The checker's formal definition was checked by
  hand against Sun's statement at OEIS A304081 ("Conjecture: a(n) >
  0 for all n > 7", retrieved 2026-11-28): domain n > 7; exponents
  k, m ≥ 0 including zero exponents; t squarefree; n − t an odd
  prime.

## 6. The covering obstruction (parked thread)

The package also documents (`docs/density-budget.md`) the
density-budget analysis of the Erdős-style covering approach to a
disproof: the density budget first exceeds 1 at period 60 (exactly
21/20) and grows slowly thereafter, so the covering route is not
excluded by counting; greedy set-cover saturates at 82–85%, and the
decisive exact-cover step was not attempted. This thread is parked,
not active; it is published so the counting does not have to be
redone. It is not a proof, a disproof, or progress toward either
prize.

## 7. Contents of the accompanying package

`README.md` (framing and layout), `COVERAGE.md` (the canonical
ledger), `COVERAGE_AUDIT.md` (pre-publication reconciliation of
every figure), `CONTRIBUTING.md` (how to extend the ledger),
`plan.txt`, `verify_zero.py`, `src/` (both engines and the coverage
reconstruction script), `data/` (checkpoints and per-chunk logs for
both machines), `lean/` (the Lean validation layer and compile
logs), `tests/` (the engine differential test and the
union-accounting positive control, with their logs),
`docs/density-budget.md`, `AI_DISCLOSURE.md`,
`LICENSE-CC-BY-4.0`, `LICENSE-MIT`. The GitHub coverage ledger is
the primary, living record; this Zenodo deposit is its frozen,
DOI-citable archive copy.

## 8. References

- OEIS Foundation, sequence A304081 (Sun's conjecture; contiguous
  verification through 2×10^10 by others) and A304122 (companion
  formulation).
- Zhi-Wei Sun, prize offers attached to the conjecture: $250 for
  the first counterexample, $2,500 for the first proof (as recorded
  at OEIS A304081).
