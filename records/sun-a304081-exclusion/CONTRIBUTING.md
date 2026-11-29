# Contributing coverage to this ledger

This repository is a **coverage ledger**: a living record of which
parts of the A304081 search plan have been completed, so future work
extends the frontier instead of redoing it. Contributions of new
coverage are welcome — under the rules below, which exist so that
every number in the ledger stays traceable to a log.

## Framing (mandatory, not negotiable)

Every contribution — code, data, documentation, and the pull-request
text itself — must use this repository's framing:

- This is **deep coverage in selected residue classes**, up to the
  stated ceiling. It is **not a contiguous verification range**.
- It is **not a new verified bound** for the conjecture.
- It is **not a claim on either prize** (the $250 counterexample /
  $2,500 proof prizes are Zhi-Wei Sun's; a ledger entry is neither).
- OEIS A304081's contiguous verification through 2×10^10 is prior work
  by others and must be described as such wherever the distinction
  matters.

Pull requests that overstate coverage (e.g. describing class coverage
as "verified up to N") will be asked to reword before review.

## What a coverage pull request must contain

1. **Per-item logs.** The chunk-level log for every newly sealed item,
   in the format of `data/mac/coverage.log` (one line per chunk:
   sequence, item, offset, length), placed under `data/<your-run>/`.
   Items are the plan items of `plan.txt` (stage, queue, modulus,
   residue, `[lo, hi)`); if you ran a different plan, include the plan
   file and say so explicitly.
2. **Exact checkpoint state.** The final checkpoint file of the run,
   verbatim, in the same directory. The ledger's sealed-item counts
   and value totals must be reproducible from the checkpoint + logs
   alone.
3. **A passing verification run.** Run
   `python3 src/check_coverage.py` (extended to your data directory if
   needed) and paste its full output into the pull request. It must
   reconstruct your sealed items and value totals exactly, with zero
   duplicate chunks and zero overlap with already-sealed items.
4. **A ledger update.** Update `COVERAGE.md`: per-machine (per-run)
   counts kept separate — never merge runs into a single number
   without also keeping the components — plus the combined totals,
   using the summary block's field names.
5. **Candidate handling.** If your run found a candidate (a value the
   engine flags as a possible zero), **do not** record it as a
   counterexample. Run `python3 verify_zero.py <n>`; only a printed
   `VERIFIED ZERO` is a result, and it belongs in its own pull request
   with the verifier output attached.

## Pull-request template

```
## Coverage added
- Run / machine:
- Plan: (plan.txt of this repo / other — attach)
- Items sealed: <n> (which: stage/queue ranges or item indices)
- Values tested: <n>
- Candidates: <n> (VERIFIED ZERO certificates attached separately, if any)

## Evidence
- [ ] Per-item chunk logs under data/<run>/
- [ ] Final checkpoint file, verbatim, under data/<run>/
- [ ] check_coverage.py output pasted below (exact reconstruction, 0 duplicates, 0 overlap)
- [ ] COVERAGE.md updated with per-run and combined totals

## Framing
- [ ] This contribution is described as coverage in selected residue
      classes — not a contiguous range, not a new verified bound,
      not a prize claim.

## Verification output
<paste here>
```

## Code contributions

Engine changes (`src/`) must keep the checkpoint and log formats
readable by the existing verification tooling, or extend the tooling
in the same pull request. Lean contributions (`lean/`) must compile
clean against the stated Mathlib version and pass the axiom audit
(`#print axioms` showing only `propext`, `Classical.choice`,
`Quot.sound` — in particular no `native_decide`), and the README's
Lean section must be updated to state exactly what the new component
does and does not establish. Never imply that Lean re-executed the
search: Lean components validate the ledger's arithmetic, the density
arithmetic, the single-candidate checker, and the formulation
equivalence — the search itself is engine-checked, and the two kinds
of claims are always listed separately.

## Licensing

Code contributions are under MIT; text and data contributions under
CC BY 4.0 (see the LICENSE files). By contributing you agree to those
terms and to the AI-involvement disclosure practice of this repository
(see README.md): disclose any AI system that materially produced the
contribution.
