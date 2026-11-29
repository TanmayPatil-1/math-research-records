# A304081 coverage ledger

Machine-readable record of the counterexample search coverage achieved
by the campaign of November 2026 (creator: Tanmay Patil; see README.md
for framing — read it before citing any number from this file).

**What this ledger is.** A record of *which parts of a structured plan
were completed* — deep coverage in selected residue classes up to
2×10^13 — so that future investigators do not redo finished work and
can extend the plan where it stops.

**What it is not.** Not a contiguous verification range. Not a new
verified bound for the conjecture. Not a claim on either prize
attached to the conjecture (Zhi-Wei Sun offers $250 for the first
counterexample and $2,500 for the first proof; this campaign found no
counterexample in the covered classes and does not prove anything).
OEIS A304081's contiguous verification through 2×10^10, due to earlier
work by others, is a different kind of statement from everything
recorded here and is the contiguous verification bound reported in
OEIS A304081 (2×10^10), retrieved 2026-11-28.

## Summary (all values as of the final checkpoints, 2026-11-28)

```
combined_values_tested: 38908043824   # checkpoint basis; of which sealed: 38907425328
combined_candidates: 0

machine mac:
  plan_items: 38552
  items_sealed: 18575
  values_tested: 36209442186
  candidates: 0
  ceiling: 20000000000000            # 2e13; plan ranges are [lo, hi) with hi <= 2e13
  chunk_records: 728866              # = claim_seq; one line per chunk in data/mac/coverage.log

machine vm:
  plan_items: 5624                   # tail slice of the same plan structure
  items_sealed: 1392
  values_tested_checkpoint: 2698601638
  values_in_sealed_segments: 2697421990
  values_sealed_unlogged: 561152    # item 76 pre-resume segment: sealed item, segment line missing from the log; see accounting note
  values_in_flight_unsealed: 618496 # tested prefix of item 1393, not sealed; see accounting note
  candidates: 0
```

**Completeness.** 19,967 of 38,552 plan items sealed (51.8%); the
tested set is ≈0.19% of the integers up to 2×10^13, concentrated in
the selected residue classes; unselected classes are untested at any
height and nothing is extrapolated from the selected ones.
(Per-machine plan sizes: the Mac plan is the 38,552 items below; the
VM tail slice is a separate 5,624-item plan of the same form, stage 4
only, of which 1,392 items were sealed. The 19,967 sealed items are
the two machines' sealed counts combined: 18,575 + 1,392.)

## The plan

The search space is decomposed into **plan items**: a plan item is a
bounded segment of one residue class — the values in a half-open
range `[lo, hi)` congruent to a fixed residue modulo a stage
modulus. In this plan each (modulus, residue) pair occurs exactly
once, so an item is the full height band of its class for its stage:
stages 2–3 items cover `[2×10^10, 1.2×10^12)` and stage-4 items
cover `[1.2×10^12, 2×10^13)`. Item counts and residue-class counts
therefore differ only through the change of modulus: normalized to
the common modulus 9,699,690, each stage-2 item (modulus 510,510)
fans out into 19 classes. The 19,967 sealed items touch 24,407
distinct residue classes modulo 9,699,690; 81 classes carry both Mac
and VM segments, at disjoint heights (the union computation in the
accounting note below verifies that all segments are disjoint). The
full Mac plan (`plan.txt`, 38,552 items) is:

```
plan.txt format:  ITEM <stage> <queue> <modulus> <residue> <lo> <hi>
stage 2:   176 items, modulus 510510
stage 3:   120 items, modulus 9699690
stage 4: 38256 items (37880 at modulus 9699690, 376 at modulus 510510)
plan_hash: 11380527875432563044
```

Items are claimed and sealed **in plan order within each stage queue**
(queue 0 = stages in order, queue 1 = the stage-4 queue), in chunks of
50,000 consecutive values. A sealed item has every chunk logged; the
per-item ranges are exactly the `[lo, hi)` ranges in `plan.txt`.

Residue classes are those selected by the campaign's sieve design
(candidate classes surviving the small-prime exclusions of the engine;
see `src/engine.c`). The covered set is a union of arithmetic
progressions, **not** an interval: values outside the selected classes
were not tested by this campaign, at any height.

## Mac record (final state, halted by the owner 2026-11-28)

```
data/mac/checkpoint.txt (verbatim):
  A304081CKPT 1
  plan_items 38552 plan_hash 11380527875432563044
  elapsed_base 68489
  tested 36209442186 candidates 0 low 0 claim_seq 728866
  SEALED 0 18199
  ITEMSTATE 18199 25 25 ffffff0100
  SEALED 1 376

sealed: queue 0: 18199 items (all 176 stage-2, all 120 stage-3, and
        the first 17903 stage-4 items, in plan order)
        queue 1: 376 items
        total 18575 of 38552
values_tested: 36209442186
candidates: 0
elapsed_base_seconds: 68489
```

Independent reconstruction (`src/check_coverage.py` run on `plan.txt`
+ `data/mac/coverage.log`): 18,575 items fully covered, 36,209,442,186
values covered of the plan's total 74,927,738,915; 728,866 chunk
records; 0 duplicate chunks. The reconstruction agrees with the
checkpoint on every figure.

Evidence tier: the Mac totals are bound by this independent
reconstruction from the raw chunk log — the strongest evidence tier
in this ledger. (The checkpoint also records one in-flight item,
18199, with 25 of 39 chunks logged; its logged chunks are inside the
reconstruction and its unlogged remainder is counted nowhere. The
Mac engine resumed once from its checkpoint — `data/mac/run4.log` —
but because every tested chunk is logged, the reconstruction covers
that resume exactly; no Mac value depends on an unlogged segment.)

Raw logs: `data/mac/coverage.log` (one line per claimed chunk:
sequence, item, offset, length), `data/mac/progress.log`,
`data/mac/run4.log` (final run's console log).

## VM record (tail slice; engine stopped 2026-11-28, unsealed tail)

The VM ran a separate 5,624-item tail slice of the same plan
structure (`src/vmslice.c`), sealing items in order.

```
data/vm/checkpoint.txt (verbatim):
  plan_items 5624
  item_index 1392
  next_n 7199227951242
  tested 2698601638
  candidates 0
  updated_epoch 1795836581

sealed: items 0..1391 (1392 items), in order
values in sealed segments (data/vm/coverage.log): 2697421990
  (1393 segment lines over the 1392 items: item 758 was logged in two
  contiguous segments, 1265664 + 672542 = 1938206 values, after a
  restart)
values sealed but not in the log: 561152
  (item 76 was interrupted mid-item and resumed at
  next_n 6643009997314 — recorded in data/vm/engine_stdout.log; its
  shipped segment line covers only [6643009997314, end). The prefix
  [1200009554434, 6643009997314), 561152 values, was tested before
  the interruption and is included in the checkpoint's `tested`;
  the item was then completed, so this is sealed coverage whose
  segment line is missing from the shipped log. It is reconstructed
  exactly by src/union_coverage.py.)

Resume inventory (from data/vm/engine_stdout.log): three resumes.
Item 76, mid-item,
above — the only resume whose tested values are not fully covered
by shipped segment lines. Item 213, at an item boundary
(`resumed: item=213 next_n=0`: no value of that item had been
tested; its single segment line is complete). Item 758, mid-item
after a clean deadline stop, whose pre-resume segment was logged
before the stop — both of its contiguous segment lines are in the
log (see above). No other item was resumed.

Evidence tier: the VM totals rest on the checkpoint counter, the
progress-log arithmetic, and the engine stdout log; unlike the Mac
totals they are not bound by an independent chunk-level
reconstruction. Item 76's 561,152-value prefix is the lowest
evidence tier in this ledger: it is fixed by the stdout resume
record plus the progress-log arithmetic, and its segment line is
missing from the shipped log.
values in flight (unsealed): 618496
  (the tested prefix of item 1393, residue 1636962 mod 9699690, up
  to next_n 7199227951242; counted in the checkpoint's `tested`,
  not sealed, not in the log)
checkpoint tested: 2698601638 = 2697421990 + 561152 + 618496
candidates: 0
```

Accounting note: the combined headline figure 38,908,043,824 uses the
checkpoint `tested` counters of both machines, i.e. it includes the
VM's 618,496 in-flight values. The sealed-and-logged combined total
is 38,906,864,176; the sealed combined total (including item 76's
reconstructed prefix) is 38,907,425,328. All figures are recorded
here deliberately; cite the one you mean. An exact
union-cardinality computation over every covered progression
(`src/union_coverage.py`, GPT-review condition, 2026-11-28)
confirms that the segments are pairwise disjoint on every basis —
logged 38,906,864,176; sealed 38,907,425,328; checkpoint
38,908,043,824 — so each total is a count of distinct integers, not
merely of evaluations. (This corrects the attribution in earlier
drafts of this ledger, which assigned the whole difference between
the checkpoint counter and the logged segments to item 1393 alone;
the decomposition above is the correct one: 561,152
sealed-but-unlogged + 618,496 in-flight. The original audit text
and its correction are preserved in `COVERAGE_AUDIT.md`.)

An earlier superseded VM attempt (a 6,000-item plan, 15 items,
35,318,378 values) exists in the working archive and is **excluded**
from every figure above.

## Extending this ledger

See CONTRIBUTING.md. New coverage is added by pull request with
per-item logs and exact checkpoint state, must pass the verification
script, and must use this file's framing: selected residue classes,
never a contiguous range, never a new verified bound, never a prize
claim.

## Engine provenance

The engine sources ship in `src/` (`engine.c`, `vmslice.c`). The
differential test in `tests/` rebuilds them from those exact
sources with cc 13.3.0 (Ubuntu 13.3.0-6ubuntu2~24.04.1) — `cc -O3
-pthread` for `engine.c`, `cc -O3` for `vmslice.c` — and compares
them against `verify_zero.py` (see `tests/engine_diff_test.py` and
`tests/engine_diff_test.log`). The historical campaign binaries are
not shipped, and their hashes are not claimed: the campaign results
rest on the shipped logs and checkpoints, not on binary identity.
