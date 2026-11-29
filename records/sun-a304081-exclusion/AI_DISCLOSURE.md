# AI disclosure

**Applies to:** the A304081 coverage-ledger package (this note, the
ledger, the engine code, the Lean validation layer, and the
analysis documents), deposited under the creator name Tanmay Patil
(University of Florida).

## Statement

This work was produced with **substantial AI assistance**:

- The search campaign — engine code (`src/engine.c`,
  `src/vmslice.c`), the coverage reconstruction script
  (`src/check_coverage.py`), the search plan, and the run
  supervision — was designed, drafted, and executed by AI agents
  working under the creator's direction.
- The Lean components (`lean/`), the density-budget analysis
  (`docs/density-budget.md`), and the texts of this package
  (including this disclosure) were drafted by AI agents and
  machine-checked or reconciled as described in the package.
- The creator directed the campaign, set its scope and stopping
  conditions, halted the Mac run on 2026-11-28, and is responsible
  for the decision to publish and for the framing of every claim.

## What is not claimed

- No independent human or peer review of this package is claimed.
- The engine-checked results (38,908,043,824 values tested in
  selected residue classes, 0 candidates) rest on the shipped
  checkpoints and per-chunk logs and on the independent Python
  reconstruction of the Mac coverage — not on human re-execution.
- The Lean-verified components are machine-checked as recorded in
  the package's compile logs and axiom audits; Lean did not
  re-execute the search.

This disclosure is part of the deposit and must be included,
unmodified, in any redistribution of the package that claims to
reproduce it in full.
