# OEIS comment — DRAFT, do not submit from this repository

Status: prepared 2026-11-28. Submission is a separate, later step to be
made by Tanmay Patil personally from his own OEIS account (accounts are
never created on his behalf). The Zenodo DOI placeholder below is to be
filled in once the archive deposit is live.

---

**Comment for A304081:**

> A coverage ledger for the counterexample search is archived at
> doi:10.5281/zenodo.24644838. It records 38,908,043,824
> values tested with no counterexample found, as deep coverage in
> selected residue classes modulo 9,699,690 (and 510,510) with ranges
> up to 2×10^13, over a 38,552-item plan of which 18,575 items were
> completed on one machine and 1,392 of a 5,624-item tail slice on
> another. This is class coverage, not a contiguous verification: the
> contiguous verification through 2×10^10 recorded in this entry is
> unaffected and is the contiguous verification bound reported in
> OEIS A304081 (2×10^10), retrieved 2026-11-28. The archive
> includes the per-item logs, the engine source, a Lean-verified
> ledger validator and single-candidate checker, and the density
> budget for the Erdős covering obstruction (budget exceeds 1 from
> period 60; no covering is known). — Tanmay Patil, Nov 2026

---

Framing checks before submitting:

- [ ] DOI filled in and resolves.
- [ ] Numbers match COVERAGE.md exactly (per-machine counts available
      there if the comment needs shortening).
- [ ] No wording that reads as a contiguous range, a new verified
      bound, or a prize claim.
