# Coverage-accounting audit

Performed 2026-11-28, before publication, at the creator's direction.
Every figure in `COVERAGE.md` and `README.md` was reconciled against
the primary records (the two checkpoint files and the raw logs), with
the arithmetic shown here. **These are the only figures authorized for
the package.** An earlier internal inventory
(`publication-pipeline/INVENTORY.md` §3) carries stale mid-run figures
(≈33.05B combined / Mac 30,355,109,272 / item 15,179); they are
superseded by this audit and appear nowhere in the package
(grep-verified 2026-11-28).

**Framing (applies to every number below):** coverage is over
**selected residue classes** — the plan's classes modulo 510,510
(stages 2–3) and 9,699,690 (stage 4), over ranges up to 2×10^13. It is
**not** a contiguous interval, **not** a new verified bound, and
**not** a prize claim. Per-machine counts are always named. OEIS
A304081's contiguous verification through 2×10^10 is prior work by
others and is unaffected.

## Mac run — final halt state (owner halt, 2026-11-28)

Primary record: `data/mac/checkpoint.txt`, read live from the machine
at the halt and transcribed verbatim:

```
A304081CKPT 1
plan_items 38552 plan_hash 11380527875432563044
elapsed_base 68489
tested 36209442186 candidates 0 low 0 claim_seq 728866
SEALED 0 18199
ITEMSTATE 18199 25 25 ffffff0100
SEALED 1 376
```

Arithmetic:

- Sealed items: 18,199 (queue 0) + 376 (queue 1) = **18,575** of
  38,552 plan items.
- Independent reconstruction, run on the shipped files
  (`python3 src/check_coverage.py plan.txt data/mac`):
  "items fully covered: 18575/38552; values covered:
  36,209,442,186/74,927,738,915; chunk records: 728866, duplicate
  records: 0." The reconstruction agrees with the checkpoint on every
  figure: sealed items 18,575 ✓, values **36,209,442,186** ✓, chunk
  records 728,866 = `claim_seq` ✓, duplicates 0 ✓.
- Candidates: **0**.

## VM tail slice — final state

Primary record: `vm-slice/results/checkpoint.txt` in the working
archive, byte-identical to the shipped `data/vm/checkpoint.txt`:

```
plan_items 5624
item_index 1392
next_n 7199227951242
tested 2698601638
candidates 0
updated_epoch 1795836581
```

Arithmetic (recomputed from the shipped `data/vm/coverage.log`):

- The log has **1,393 segment lines** over **1,392 distinct items** —
  matching `item_index 1392` sealed.
- Segment values sum to **2,697,421,990**.
- **The one-item duplicate, accounted explicitly:** item 758 is the
  only item with two segment lines — 1,265,664 + 672,542 =
  **1,938,206**, which is exactly the standard per-item value count
  of this slice (every item in the log has 1,938,206 values). It is
  one item whose log was split into two contiguous segments by a
  restart, counted **once** in the sealed total; the ≈1.94M values
  are not double-counted anywhere.
- In-flight (unsealed) remainder: 2,698,601,638 (checkpoint `tested`)
  − 2,697,421,990 (sealed segments) = **1,179,648** values — the
  partial chunk of item 1393, up to `next_n 7199227951242`. Counted in
  the checkpoint total, not sealed, not in the log.
- Candidates: **0**.

## Combined

- Values tested: 36,209,442,186 (Mac) + 2,698,601,638 (VM) =
  **38,908,043,824**.
- Sealed-and-logged only: 36,209,442,186 + 2,697,421,990 =
  38,906,864,176. (The difference is exactly the VM's 1,179,648
  in-flight values; `COVERAGE.md` records both figures.)
- Candidates: 0 + 0 = **0**.

## Exclusions

- A superseded earlier VM attempt (6,000-item plan, 15 items,
  35,318,378 values) exists in the working archive and is **excluded**
  from every figure above.
- No other runs, machines, or partial logs contribute to the totals.

## Audit verdict

All published figures trace to the two checkpoint files and are
independently reconstructible from the shipped logs. Cleared for the
publication package, subject to the framing above.

## Addendum (2026-11-28) — union cardinality and two corrections

Added when implementing the GPT pre-publish conditions
(GO-WITH-CONDITIONS, 2026-11-28). Full detail:
`gate/CONDITIONS_REPORT.md` in the program archive; the computation
ships as `src/union_coverage.py`.

**Union cardinality (the GPT mandatory condition).** Every covered
progression was normalized to modulus 9,699,690 (segments of step
510,510 split into 19 classes), represented as integer-index
intervals per class, and merged. Result — **zero overlap on every
basis**:

- logged basis (Mac chunk segments + VM log segments): segment sum
  38,906,864,176, union **38,906,864,176**;
- sealed basis (plus item 76's reconstructed prefix, below): sum
  38,907,425,328, union **38,907,425,328**;
- checkpoint basis (plus item 1393's in-flight prefix): sum
  38,908,043,824, union **38,908,043,824**.

Distinctness is therefore certified: the headline total is a count
of distinct integers, not merely of evaluations. Cross-stage
intersections (9,699,690 = 19 × 510,510), Mac–VM intersections,
restarted segments (item 758), the partially completed Mac item
18199 (25 of 39 chunks logged), and both reconstructed VM segments
are all accounted inside the computation.

**Correction 1 — the 1,179,648 decomposition.** The audit above
attributes the whole VM difference (checkpoint `tested`
2,698,601,638 − log segments 2,697,421,990 = 1,179,648) to item
1393's in-flight chunk. That attribution is wrong. Item 76 was
interrupted mid-item and resumed at `next_n 6643009997314`
(`data/vm/engine_stdout.log`: "resumed: item=76
next_n=6643009997314 tested=145926622"); its shipped segment line
covers only [6643009997314, 20000006910574), 1,377,054 values. The
prefix [1200009554434, 6643009997314) — **561,152 values** — was
tested before the interruption (it is inside the checkpoint
`tested` counter: at the item's completion the counter exceeds the
log sum by exactly 561,152) and the item was completed, so it is
sealed coverage whose segment line is missing from the shipped log.
Item 1393's actual in-flight prefix is **618,496 values**
(residue 1636962 mod 9699690, [1200008485002, 7199227951242);
(next_n − first) is exactly divisible, and 561,152 + 618,496 =
1,179,648 reconciles the checkpoint). `COVERAGE.md` and `NOTE.md`
have been corrected accordingly; the sealed combined total is
therefore 38,907,425,328, not 38,906,864,176 (which remains the
correct sealed-and-logged total).

**Correction 2 — stage/modulus listing.** `COVERAGE.md`'s plan
listing originally gave stage 3 as modulus 510,510 and stage 4 as
uniformly 9,699,690. `plan.txt` says: stage 2 — 176 items at
510,510; stage 3 — 120 items at 9,699,690; stage 4 — 38,256 items
(37,880 at 9,699,690 and 376 at 510,510). The listing, and the
corresponding stage attributions in `README.md` and `NOTE.md`,
have been corrected.
