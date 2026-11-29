# Verification — a306477-verification

**Label backed:** INDEPENDENTLY REPRODUCED — on two levels: this
record is an independent reproduction of Epoch AI's claimed
counterexample, and within the record the enumeration itself was run
by two independent implementations that agree.

**Independence of the implementation.** Both implementations in
this record (`code/check.c` and `code/crosscheck.py`) were developed
within this research program specifically for this verification,
working from the conjecture statement in OEIS A306477 and Sun's
MathOverflow question 323541 — not from the discoverers' code (no
Epoch AI code is used, referenced, or reproduced anywhere in the
source record, `a306477-verify/VERDICT.md`). The discoverers'
contribution taken as input was the claim itself
(a(896,315,812,331,399) = 0). An earlier independent replication by
Scott Sun (github.com/suns1232023/sun-2468-conjecture) also exists;
this record is an additional reproduction, not the first.

## The certificate

The enumeration is a certificate by the triangular-discriminant
criterion explained in NOTE.md §3: for each enumerated (Y, Z) pair,
every admissible X is scanned, and the remainder
R = n − C(X,4) − C(Y,6) − C(Z,8) (with R ≥ 1 enforced) equals
C(W,2) for some W ≥ 2 iff 8R + 1 = (2W−1)², tested by an exact
integer-square test. Zero hits over all 248,160 (Y, Z) pairs and
2,755,643,831 triples excludes every admissible (W, X, Y, Z). The
implementation's value-domain was verified against the canonical
bounds W ≥ 2, X ≥ 3, Y ≥ 5, Z ≥ 7 (zero-valued terms permitted):
the enumerated distinct-value sets are identical (see NOTE.md §3).

The independently checkable artifact is the exhaustive enumeration
itself:

- `code/check.c`, `code/crosscheck.py`, `code/sanity.py` — full
  source of both implementations and the sanity harness.
- `data/enumeration_log.tsv` — the complete pair-level log: all
  248,160 (v8, v6) pairs with parameters m8, m6, remainder R1, the
  number of v4 values scanned, and a hit flag (0 hit rows).
- `data/run_c.log`, `data/run_crosscheck.log`, `data/run_sanity.log`
  — the run outputs.

## Re-running

`gcc -O3 -o check check.c -lm && ./check` reproduces the C result in
~12 s. Total compute used for the original verification: ≈ 1.3
CPU-minutes.

## Exactness

No sampling, no heuristics, no floating-point decisions in the C
implementation: the triangularity test (8·R2 + 1 a perfect square) is
an exact integer test with all values < 2⁵³. The Python crosscheck
uses float64 sqrt only as a filter, with exact integer correction.

## Credit boundary

Discovery of the counterexample belongs to Tom Adamczewski / Epoch
AI (OEIS Open research effort; see NOTE.md, first paragraph). An
earlier independent replication is Scott Sun's
(github.com/suns1232023/sun-2468-conjecture). This record's
contribution is an additional independent exact reproduction, its
search-domain documentation, and the statement-form correction
recorded in NOTE.md §2 — nothing more.

## Provenance

Bucephalus agent, 2026-11-27, directed by Tanmay Patil. Source
document: `a306477-verify/VERDICT.md`.
