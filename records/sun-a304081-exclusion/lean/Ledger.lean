/-
  Ledger.lean — Component (1): coverage-ledger validator for the A304081
  coverage publication (creator: Tanmay Patil; AI-assisted, disclosed).

  What this file verifies (and only this):
  * The chunk-partition mathematics behind `src/check_coverage.py`:
    an item's value range, split into fixed-size chunks, is partitioned
    by those chunks, and the chunk lengths sum to the item's value count.
  * The arithmetic of the recorded run summaries: per-machine totals,
    sealed-item counts, and the combined totals published in
    COVERAGE.md / README.md.

  What it does NOT verify: that the engines actually tested the values
  (an engine claim, audited by the per-item logs in data/), or that the
  logs are complete. See the boundary statement in README.md.
-/
import Mathlib.Tactic

namespace A304081Ledger

/-- Chunk size of the Mac engine run (`--chunk 50000`). -/
def chunkSize : ℕ := 50000

/-- Number of chunks of an item holding `count` values with chunk size
    `cs` — exactly the formula in `check_coverage.py`:
    `(count + cs - 1) / cs` (which is `0` when `count = 0`). -/
def nChunks (count cs : ℕ) : ℕ := (count + cs - 1) / cs

/-- Length of chunk `j` of an item: `cs`, except possibly the last
    chunk, which is truncated at `count`. Mirrors
    `min(cs, count - j*cs)` in `check_coverage.py`. -/
def chunkLen (count cs j : ℕ) : ℕ := min cs (count - j * cs)

/-- Chunk `j` covers the value-index interval
    `[j*cs, min count ((j+1)*cs))`. -/
def inChunk (count cs j v : ℕ) : Prop :=
  j * cs ≤ v ∧ v < min count ((j + 1) * cs)

/-- Coverage direction of the partition: every value index of an item
    lies in chunk `v / cs`, and that chunk index is in range. -/
theorem chunk_covers {count cs v : ℕ} (hcs : 0 < cs) (hv : v < count) :
    v / cs < nChunks count cs ∧ inChunk count cs (v / cs) v := by
  have h1 : v / cs * cs ≤ v := Nat.div_mul_le_self v cs
  have hdm : v / cs * cs + v % cs = v := by
    have h := Nat.div_add_mod v cs
    rwa [mul_comm cs (v / cs)] at h
  have hmod : v % cs < cs := Nat.mod_lt v hcs
  have h2 : v < (v / cs + 1) * cs := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 : v / cs < nChunks count cs := by
    by_contra hcon
    push_neg at hcon
    have hle : v / cs ≤ (count + cs - 1) / cs :=
      Nat.div_le_div_right (by omega : v ≤ count + cs - 1)
    have heq : v / cs = (count + cs - 1) / cs := le_antisymm hle hcon
    have hdm2 : (count + cs - 1) / cs * cs + (count + cs - 1) % cs
        = count + cs - 1 := by
      have h := Nat.div_add_mod (count + cs - 1) cs
      rwa [mul_comm cs ((count + cs - 1) / cs)] at h
    have hmod2 : (count + cs - 1) % cs < cs := Nat.mod_lt _ hcs
    have hlink : (count + cs - 1) / cs * cs = v / cs * cs := by rw [heq]
    omega
  exact ⟨h3, h1, lt_min hv h2⟩

/-- Uniqueness direction: a value index lies in at most one chunk. -/
theorem chunk_unique {count cs j v : ℕ} (hcs : 0 < cs)
    (h : inChunk count cs j v) : j = v / cs := by
  obtain ⟨hlo, hhi⟩ := h
  have hhi' : v < (j + 1) * cs := lt_of_lt_of_le hhi (min_le_right _ _)
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hcs]; exact hlo
  · by_contra hcon
    push_neg at hcon
    have h1 : (j + 1) * cs ≤ v / cs * cs := Nat.mul_le_mul_right cs hcon
    have h2 : v / cs * cs ≤ v := Nat.div_mul_le_self v cs
    omega

/-- The first `k` chunk lengths of an item sum to `min count (k * cs)`:
    chunks are full (`cs` each) until the item's values run out.
    Pure induction on `k`; the engine's chunk partition
    (`check_coverage.py`) is exactly this. -/
theorem chunkLen_sum_aux : ∀ (k count cs : ℕ),
    ((List.range k).map (chunkLen count cs)).sum = min count (k * cs) := by
  intro k
  induction k with
  | zero =>
    intro count cs
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    omega
  | succ k ih =>
    intro count cs
    rw [List.sum_range_succ, ih]
    have e : (k + 1) * cs = k * cs + cs := by ring
    rw [e]
    unfold chunkLen
    omega

/-- The chunk lengths of an item sum to the item's value count:
    at `k = nChunks count cs` the cap `min count (k * cs)` is `count`,
    because `count ≤ nChunks count cs * cs` (the ceiling bound, from
    `Nat.div_add_mod`). -/
theorem chunkLen_sum (count cs : ℕ) (hcs : 0 < cs) :
    ((List.range (nChunks count cs)).map (chunkLen count cs)).sum = count := by
  rw [chunkLen_sum_aux]
  have hge : count ≤ nChunks count cs * cs := by
    have hdm : cs * ((count + cs - 1) / cs) + (count + cs - 1) % cs
        = count + cs - 1 := Nat.div_add_mod _ _
    have hmod : (count + cs - 1) % cs < cs := Nat.mod_lt _ hcs
    have e : nChunks count cs * cs = cs * ((count + cs - 1) / cs) := by
      unfold nChunks
      ring
    omega
  exact min_eq_left hge

/-! ## Recorded run summaries (transcribed from the checkpoint files and
    logs in `data/`; the theorems below verify their arithmetic). -/

/-- Mac run (Apple M3, 4 threads, engine `src/engine.c`):
    final checkpoint `data/mac/checkpoint.txt`. -/
def macTested : ℕ := 36209442186
def macSealedQueue0 : ℕ := 18199
def macSealedQueue1 : ℕ := 376
def macPlanItems : ℕ := 38552
def macChunkRecords : ℕ := 728866
def macClaimSeq : ℕ := 728866
def macCandidates : ℕ := 0

/-- VM slice (bottom-up tail slice, engine `src/vmslice.c`):
    final checkpoint `data/vm/checkpoint.txt`. The checkpoint
    `tested` counter decomposes into three subtotals by evidence
    tier (see COVERAGE.md): values in the shipped segment log;
    a sealed-but-unlogged prefix (item 76 was interrupted mid-item
    and resumed — `data/vm/engine_stdout.log` records the resume
    point, and the progress-log arithmetic fixes the prefix at
    561,152 values; the item was then completed, so the prefix is
    sealed coverage whose segment line is missing from the log);
    and the unsealed in-flight prefix of item 1393 (its tested
    prefix below the checkpoint's `next_n`). -/
def vmTested : ℕ := 2698601638
def vmSealedItems : ℕ := 1392
def vmPlanItems : ℕ := 5624
def vmSegmentValues : ℕ := 2697421990
def vmSealedUnloggedValues : ℕ := 561152
def vmInflightValues : ℕ := 618496
def vmSealedValues : ℕ := 2697983142
def vmCandidates : ℕ := 0

/-- Combined totals as published, on the three bases of
    COVERAGE.md: sealed-and-logged, sealed, and checkpoint. -/
def combinedSealedLogged : ℕ := 38906864176
def combinedSealed : ℕ := 38907425328
def combinedTested : ℕ := 38908043824
def combinedCandidates : ℕ := 0

theorem mac_sealed_total : macSealedQueue0 + macSealedQueue1 = 18575 := by decide
theorem mac_sealed_le_plan : macSealedQueue0 + macSealedQueue1 ≤ macPlanItems := by decide
theorem mac_records_match_claims : macChunkRecords = macClaimSeq := by decide
theorem vm_sealed_le_plan : vmSealedItems ≤ vmPlanItems := by decide

/-- The VM sealed total: the completed-segment values in
    `data/vm/coverage.log` plus item 76's sealed-but-unlogged
    pre-resume prefix. -/
theorem vm_sealed_accounting :
    vmSegmentValues + vmSealedUnloggedValues = vmSealedValues := by decide

/-- The VM engine's `tested` counter is the sum of the three
    subtotals: logged sealed segments, item 76's sealed-but-unlogged
    prefix, and item 1393's in-flight (unsealed) prefix. -/
theorem vm_tested_accounting :
    vmSegmentValues + vmSealedUnloggedValues + vmInflightValues
      = vmTested := by decide

/-- Combined sealed-and-logged total: every value in it appears in
    a shipped segment log. -/
theorem combined_sealed_logged :
    macTested + vmSegmentValues = combinedSealedLogged := by decide

/-- Combined sealed total: logged segments plus item 76's
    reconstructed prefix. -/
theorem combined_sealed :
    macTested + vmSealedValues = combinedSealed := by decide

theorem combined_tested : macTested + vmTested = combinedTested := by decide
theorem combined_candidates : macCandidates + vmCandidates = combinedCandidates := by decide

/-- One-shot validator over the recorded summaries: every published
    arithmetic identity at once. -/
def validateLedger : Bool :=
  macSealedQueue0 + macSealedQueue1 == 18575 &&
  macTested + vmTested == combinedTested &&
  vmSegmentValues + vmSealedUnloggedValues == vmSealedValues &&
  vmSegmentValues + vmSealedUnloggedValues + vmInflightValues == vmTested &&
  macTested + vmSealedValues == combinedSealed &&
  macChunkRecords == macClaimSeq &&
  macCandidates + vmCandidates == combinedCandidates

theorem validateLedger_ok : validateLedger = true := by decide

end A304081Ledger

#print axioms A304081Ledger.chunk_covers
#print axioms A304081Ledger.chunkLen_sum
#print axioms A304081Ledger.validateLedger_ok
#print axioms A304081Ledger.combined_tested
#print axioms A304081Ledger.vm_tested_accounting
#print axioms A304081Ledger.vm_sealed_accounting
#print axioms A304081Ledger.combined_sealed
