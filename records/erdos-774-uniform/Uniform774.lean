import Joined774

/-!
# A uniform partition into sets with distinct subset sums

Tanmay Patil with OpenAI Codex. A quantitative extension of the
independent proof of Erdős 774. The earlier solution of the integer
problem by JenW1N is credited in the accompanying record.

We use the finite selection principle in the selection file without
changing it. Only the weights in a signed relation change. For torsion
groups we use cancellation, never division by an integer. The final
compactness step applies to index sets of arbitrary cardinality.
-/

open Finset Function DissPart
open scoped Classical
noncomputable section
universe u v w

namespace Uniform774

variable {G : Type u} [AddCancelCommMonoid G] {ι : Type v}

/-- Every two finite subsets with equal sums have the same indices. -/
def Independent (w : ι → G) (A : Set ι) : Prop :=
  ∀ ⦃X : Finset ι⦄, (X : Set ι) ⊆ A → ∀ ⦃Y : Finset ι⦄, (Y : Set ι) ⊆ A →
    (∑ x ∈ X, w x) = (∑ y ∈ Y, w y) → X = Y

/-- A fixed fraction can be extracted from each finite sample. -/
def Extracts (w : ι → G) (A : Set ι) (δ : ℝ) : Prop :=
  ∀ B : Finset ι, (B : Set ι) ⊆ A → ∃ D ⊆ B,
    δ * B.card ≤ (D.card : ℝ) ∧ Independent w (D : Set ι)

variable {wt : ℕ → G} {k b : ℕ}

/- A valid list of relations has the same combinatorial conditions
as in the integer case. The last field now records equality in G. -/
structure Balanced (wt : ℕ → G) (P : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ) : Prop where
  sub : ∀ a j, P.edge a j ⊆ S j
  disj : ∀ a j, Disjoint (P.U a j) (P.W a j)
  dominant : ∀ a j, (P.edge a j).card * 2 ^ h.val ≤ (P.edge a h).card * 2 ^ j.val
  residue : ∀ a j, (P.edge a j).Nonempty → j.val % b = h.val % b
  balanced : ∀ a, (∑ j, ∑ v ∈ P.U a j, wt v) = ∑ j, ∑ v ∈ P.W a j, wt v

theorem Balanced.side_sub {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Balanced wt P h S) (a : Fin P.m) (j : Lv k) (σ : Bool) : P.side a j σ ⊆ S j := by
  apply Subset.trans _ (H.sub a j)
  cases σ
  · exact subset_union_right
  · exact subset_union_left

theorem read_level (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Balanced wt P h S) (j : Lv k) (σ : Bool) (r : Label b) :
    (∑ v ∈ S j, readCount P h x j v σ r • wt v) =
      ∑ a : Fin P.m, if P.c a = r then ∑ v ∈ P.side a j σ, wt v else 0 := by
  simp only [readCount_eq, sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ee : P.c a = r
  · have sub : (S j).filter (· ∈ P.side a j σ) = P.side a j σ := by
      ext v
      exact mem_filter.trans (and_iff_right_of_imp (fun hmem => H.side_sub a j σ hmem))
    simp only [if_pos ee, ite_smul, one_smul, zero_smul, ← sum_filter, sub]
  · simp [ee]

theorem read_balanced (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Balanced wt P h S) (r : Label b) :
    (∑ j, ∑ v ∈ S j, readCount P h x j v true r • wt v) =
    (∑ j, ∑ v ∈ S j, readCount P h x j v false r • wt v) := by
  simp only [read_level P h x H]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j a =>
    if P.c a = r then ∑ v ∈ P.side a j false, wt v else 0)]
  apply sum_congr rfl
  intro a _
  by_cases he : P.c a = r
  · simpa [he, Batch.side] using H.balanced a
  · simp [he]

theorem equal_cross {P Q : Batch k b} {h : Lv k} {x y : ℕ → Label b}
    {S : Lv k → Finset ℕ} (HP : Balanced wt P h S) (HQ : Balanced wt Q h S)
    (eq : EqualRows P Q h S x y) (D : Finset ℕ) (sub : D ⊆ S h)
    (out : ∀ v ∈ S h, v ∉ D → x v = y v) (r : Label b) :
    (∑ v ∈ D, (readCount P h x h v true r + readCount Q h y h v false r) • wt v) =
    (∑ v ∈ D, (readCount P h x h v false r + readCount Q h y h v true r) • wt v) := by
  let A (j : Lv k) (v : ℕ) := (readCount P h x j v true r + readCount Q h y j v false r) • wt v
  let B (j : Lv k) (v : ℕ) := (readCount P h x j v false r + readCount Q h y j v true r) • wt v
  have e : (∑ j, ∑ v ∈ S j, A j v) = ∑ j, ∑ v ∈ S j, B j v := by
    simp only [A, B, add_smul, sum_add_distrib]
    rw [read_balanced P h x HP, read_balanced Q h y HQ]
  have same (j : Lv k) (v : ℕ) (hv : v ∈ S j) (hk : key h j x v = key h j y v) :
      A j v = B j v := by
    simp only [A, B, readCount, eq j v hv, hk, add_comm]
  have other : (∑ j ∈ univ.erase h, ∑ v ∈ S j, A j v) =
      ∑ j ∈ univ.erase h, ∑ v ∈ S j, B j v := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun v hv => same j v hv ?_
    funext z
    simp only [key, if_neg (mem_erase.mp hj).1]
  have mid : (∑ v ∈ S h, A h v) = ∑ v ∈ S h, B h v := by
    rw [← add_sum_erase _ (fun j => ∑ v ∈ S j, A j v) (mem_univ h),
      ← add_sum_erase _ (fun j => ∑ v ∈ S j, B j v) (mem_univ h), other] at e
    exact add_right_cancel e
  have rem : (∑ v ∈ S h \ D, A h v) = ∑ v ∈ S h \ D, B h v := by
    refine sum_congr rfl fun v hv => same h v (mem_sdiff.mp hv).1 ?_
    funext z
    simp only [key, out v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2]
  rw [← sum_sdiff sub (f := A h), ← sum_sdiff sub (f := B h), rem] at mid
  exact add_left_cancel mid

theorem diss_weights {D : Finset ℕ} (hd : Independent wt (D : Set ℕ))
    (a c : ℕ → ℕ) (ha : ∀ v ∈ D, a v ≤ 1) (hc : ∀ v ∈ D, c v ≤ 1)
    (eq : ∑ v ∈ D, a v • wt v = ∑ v ∈ D, c v • wt v) : ∀ v ∈ D, a v = c v := by
  have part (f : ℕ → ℕ) (hf : ∀ v ∈ D, f v ≤ 1) :
      ∑ v ∈ D, f v • wt v = ∑ v ∈ D.filter (fun v => f v = 1), wt v := by
    rw [sum_filter]
    apply sum_congr rfl
    intro v hv
    rcases Nat.eq_zero_or_pos (f v) with hz | hp
    · simp [hz]
    · simp [show f v = 1 by have := hf v hv; omega]
  rw [part a ha, part c hc] at eq
  have e : D.filter (fun v => a v = 1) = D.filter (fun v => c v = 1) :=
    hd (fun _ hv => (mem_filter.mp hv).1) (fun _ hv => (mem_filter.mp hv).1) eq
  intro v hv
  have hh := Finset.ext_iff.mp e v
  simp only [mem_filter, hv, true_and] at hh
  have := ha v hv
  have := hc v hv
  omega

theorem recover {P Q : Batch k b} {h : Lv k} {x y : ℕ → Label b}
    {S : Lv k → Finset ℕ} (HP : Balanced wt P h S) (HQ : Balanced wt Q h S)
    (eq : EqualRows P Q h S x y) (D : Finset ℕ) (sub : D ⊆ S h)
    (hd : Independent wt (D : Set ℕ)) (atD : ∀ v ∈ D, Atomic (row P h x h v))
    (out : ∀ v ∈ S h, v ∉ D → x v = y v) :
    ∀ v ∈ S h, x v = y v := by
  have cross (r : Label b) : ∀ v ∈ D,
      readCount P h x h v true r + readCount Q h y h v false r =
      readCount P h x h v false r + readCount Q h y h v true r := by
    refine diss_weights hd _ _ ?_ ?_ (equal_cross HP HQ eq D sub out r)
    · intro v hv
      simp only [readCount, ← eq h v (sub hv)]
      exact (atomic_cross (atD v hv) _ _).1
    · intro v hv
      simp only [readCount, ← eq h v (sub hv)]
      exact (atomic_cross (atD v hv) _ _).2
  intro v hv
  by_cases d : v ∈ D
  · apply atomic_identifies (atD v d)
    intro r
    simpa only [readCount, ← eq h v hv, key, if_true] using cross r v d
  · exact out v hv d

end Uniform774

namespace Uniform774

variable {G : Type u} [AddCancelCommMonoid G] {wt : ℕ → G} {k b : ℕ}

theorem single_atomic {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Balanced wt P h S) {v : ℕ} (hv : P.single h v) (x : ℕ → Label b) :
    Atomic (row P h x h v) := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hv
  have hit : v ∈ P.edge a h := (mem_filter.mp (ha.symm ▸ mem_singleton_self a :
      a ∈ univ.filter fun j : Fin P.m => v ∈ P.edge j h)).2
  let σ := decide (v ∈ P.U a h)
  have es (τ : Bool) : v ∈ P.side a h τ ↔ σ = τ := by
    have he := mem_union.mp hit
    have hd : v ∈ P.U a h → v ∈ P.W a h → False := fun hu hw =>
      disjoint_left.mp (H.disj a h) hu hw
    cases τ
    · simp only [Batch.side, Bool.false_eq_true, ↓reduceIte, σ, decide_eq_false_iff_not]
      exact ⟨fun hw hu => hd hu hw, fun hu => he.resolve_left hu⟩
    · simp [Batch.side, σ]
  refine ⟨σ, key h h x v (P.c a), ?_⟩
  intro τ w
  have esub (i : Fin P.m) (hh : v ∈ P.side i h τ) : i = a := by
    apply mem_singleton.mp
    rw [← ha]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold Batch.side at hh
    split at hh
    · exact mem_union_left _ hh
    · exact mem_union_right _ hh
  have ev : (univ.filter fun i : Fin P.m => v ∈ P.side i h τ ∧ key h h x v (P.c i) = w)
      = ({a} : Finset (Fin P.m)).filter fun _ => σ = τ ∧ key h h x v (P.c a) = w := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hi, eq⟩
      obtain rfl := esub i hi
      exact ⟨rfl, (es τ).mp hi, eq⟩
    · rintro ⟨rfl, hs, hw⟩
      exact ⟨(es τ).mpr hs, hw⟩
  unfold row
  rw [ev, card_filter, sum_singleton]

/- Bookkeeping for weighted relations. The estimates use only the
cardinality and spacing conditions on the list of groups. -/
theorem row_both (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Balanced wt P h S) (j : Lv k) (v : ℕ) (w : Label b → ℝ) :
    (∑ σ, ∑ r, (row P h x j v σ r : ℝ) * w r) =
    ∑ a : Fin P.m, if v ∈ P.edge a j then w (key h j x v (P.c a)) else 0 := by
  rw [Fintype.sum_bool, row_eval, row_eval, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hd : v ∈ P.U a j → v ∉ P.W a j := fun hu hw => disjoint_left.mp (H.disj a j) hu hw
  by_cases hv : v ∈ P.U a j
  · simp [Batch.side, Batch.edge, hv, hd hv]
  · simp [Batch.side, Batch.edge, hv]

theorem row_level (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Balanced wt P h S) (j : Lv k) (w : Label b → ℝ) :
    (∑ v : ↥(S j), ∑ σ, ∑ r, (encode P h S x j v σ r : ℝ) * w r) =
    ∑ a : Fin P.m, ∑ v ∈ P.edge a j, w (key h j x v (P.c a)) := by
  simp only [encode, row_both P h x H]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have sub : (S j).filter (· ∈ P.edge a j) = P.edge a j := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp (fun hmem => H.sub a j hmem))
  rw [sum_coe_sort (S j) (fun v => if v ∈ P.edge a j then w (key h j x v (P.c a)) else 0),
    ← sum_filter, sub]

theorem billAt_formula (P : Batch k b) (h j : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Balanced wt P h S) (t : ℝ) :
    billAt h j t (encode P h S x) =
    2 * ((S j).card : ℝ) * (∑ r : Label b, start h j t r) +
    ∑ a, ∑ v ∈ P.edge a j, price h j t (key h j x v (P.c a)) := by
  unfold billAt
  simp only [sum_add_distrib]
  rw [row_level P h x H]
  congr 1
  simp only [sum_const, card_univ, Fintype.card_coe, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem bill_secondary (P : Batch k b) (h j : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Balanced wt P h S) (t : ℝ) (ne : j ≠ h) :
    billAt h j t (encode P h S x) =
    2 * ((S j).card : ℝ) * (2:ℝ)^b * startFee j.val h.val b +
    P.volume j * itemFee j.val h.val b := by
  rw [billAt_formula P h j x H t]
  simp only [start, price, if_neg ne, sum_const, card_univ, nsmul_eq_mul,
    Batch.volume, ← sum_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

theorem bill_primary (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Balanced wt P h S) (t : ℝ) :
    billAt h h t (encode P h S x) =
    2 * ((S h).card : ℝ) * (∑ r : Label b, overhead (bitPrice t r)) +
    (P.volume h * (1 + b * Real.exp (-t)) + P.errors h x * t) := by
  rw [billAt_formula P h h x H t]
  simp only [start, price, key, if_true, bitPrice_formula, sum_add_distrib, sum_const,
    nsmul_eq_mul, Batch.volume, Batch.errors, ← sum_mul]
  ring

theorem volume_bound {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Balanced wt P h S) {M : ℝ} (hi : P.volume h ≤ 128 * M) (j : Lv k) :
    P.volume j * 2 ^ h.val ≤ 128 * M * 2 ^ j.val := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^j.val))
  unfold Batch.volume
  rw [sum_mul, sum_mul]
  exact sum_le_sum fun a _ => by exact_mod_cast H.dominant a j

theorem volume_residue {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Balanced wt P h S) (j : Lv k) (pos : 0 < P.volume j) : j.val % b = h.val % b := by
  by_contra ne
  have e : P.volume j = 0 := by
    unfold Batch.volume
    apply sum_eq_zero
    intro a _
    have hh : P.edge a j = ∅ := not_nonempty_iff_eq_empty.mp fun ex => ne (H.residue a j ex)
    simp [hh]
  exact (lt_irrefl 0) (e ▸ pos)

theorem bill_main_le {s : ℕ} {P : Batch k (s ^ 4)} {h : Lv k}
    {S : Lv k → Finset ℕ} {x : ℕ → Label (s^4)} (H : Balanced wt P h S)
    {M t : ℝ} (ht : 0 ≤ t) (size : ((S h).card : ℝ) ≤ 16 * M)
    (hi : P.volume h ≤ 128 * M) (he : P.errors h x ≤ 524288 * (s:ℝ)^3 * M) :
    billAt h h t (encode P h S x) ≤
      192 * M + 128 * M * (s:ℝ)^4 * Real.exp (-t) + 524288 * t * (s:ℝ)^3 * M := by
  rw [bill_primary P h x H]
  have ii := mul_le_mul_of_nonneg_left (bit_overhead (s^4) t)
    (by positivity : 0 ≤ 2 * ((S h).card : ℝ))
  rw [Nat.cast_pow]
  linarith only [ii, size, mul_le_mul_of_nonneg_right he ht,
    mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1 + (s:ℝ)^4 * Real.exp (-t))]

theorem bill_le {s : ℕ} {P : Batch k (s^4)} {h : Lv k}
    {S : Lv k → Finset ℕ} {x : ℕ → Label (s^4)} (H : Balanced wt P h S)
    {M t : ℝ} (hm : 0 < M) (ht : 0 ≤ t)
    (size : ∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val)
    (hi : P.volume h ≤ 128 * M) (he : P.errors h x ≤ 524288 * (s:ℝ)^3 * M) :
    bill h t (encode P h S x) ≤ totalBill s t M := by
  have primary := bill_main_le H ht
    (le_of_mul_le_mul_right (size h) (by positivity)) hi he
  let terms := fun j : Lv k => spend (Nat.dist j.val h.val)
  have side : (∑ j ∈ univ.erase h, billAt h j t (encode P h S x)) ≤ 4096 * M * 8 := by
    calc
      _ ≤ ∑ j ∈ univ.erase h, 4096 * M * terms j := by
        apply sum_le_sum
        intro j hj
        have hne := (mem_erase.mp hj).1
        rw [bill_secondary P h j x H t hne]
        exact fee_side hm.le (by positivity) (by unfold Batch.volume; positivity)
          (size j) (volume_bound H hi j) (fun e => hne (Fin.ext e)) (volume_residue H j)
      _ ≤ ∑ j, 4096 * M * terms j :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun i _ _ => mul_nonneg (by positivity) (spend_pos _).le
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (spend_all h) (by positivity)
  unfold bill totalBill
  rw [← add_sum_erase _ _ (mem_univ h)]
  linarith only [hm, primary, side]

structure Witness (wt : ℕ → G) (h : Lv k) (S : Lv k → Finset ℕ) (s : ℕ) (M : ℝ)
    (u : Words (S h) (s^4)) (P : Batch k (s^4)) (x : ℕ → Label (s^4)) : Prop where
  valid : Balanced wt P h S
  equal : ∀ v : ↥(S h), x v.val = u v
  many : M ≤ 8 * ((P.singles h S).card : ℝ)
  few : P.volume h ≤ 128 * M
  close : P.errors h x ≤ 524288 * (s:ℝ)^3 * M

theorem projection_bound {S : Lv k → Finset ℕ} {h : Lv k}
    (P : Words (S h) b → Batch k b) (x : Words (S h) b → ℕ → Label b)
    (T : Finset (Words (S h) b)) (D : Finset ℕ) (sub : D ⊆ S h)
    (hd : Independent wt (D : Set ℕ))
    (hp : ∀ u ∈ T, Balanced wt (P u) h S)
    (hx : ∀ u ∈ T, ∀ v : ↥(S h), x u v.val = u v)
    (ha : ∀ u ∈ T, ∀ v ∈ D, Atomic (row (P u) h (x u) h v))
    (he : ∀ u ∈ T, ∀ w ∈ T, EqualRows (P u) (P w) h S (x u) (x w)) :
    T.card * (2^b)^D.card ≤ Fintype.card (Words (S h) b) := by
  let X := (univ : Finset ↥(S h)).filter (fun v => v.val ∈ D)
  have ce : X.card = D.card := by
    refine card_bij (fun v _ => v.val) (fun v hv => (mem_filter.mp hv).2)
      (fun _ _ _ _ e => Subtype.ext e) ?_
    intro v hv
    exact ⟨⟨v,sub hv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  rw [← ce]
  refine (fiber_projection X T ?_).trans_eq
    (congrArg (@Fintype.card (Words (S h) b)) (Subsingleton.elim _ _))
  intro u hu w hw out
  have rest : ∀ v ∈ S h, v ∉ D → x u v = x w v := by
    intro v hv hne
    let z : ↥(S h) := ⟨v,hv⟩
    have hz : z ∉ X := fun h' => hne (mem_filter.mp h').2
    exact (hx u hu z).trans ((out z hz).trans (hx w hw z).symm)
  have same := recover (hp u hu) (hp w hw) (he u hu w hw) D sub hd (ha u hu) rest
  funext v
  exact (hx u hu v).symm.trans ((same v.val v.property).trans (hx w hw v))

theorem ticket_fiber {S : Lv k → Finset ℕ} {h : Lv k} {s : ℕ} {δ M : ℝ}
    (hm : 0 < M) (hd : 0 < δ)
    (size : ((S h).card : ℝ) ≤ 16 * M)
    (extract : ∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      Independent wt (D : Set ℕ))
    (space : 1 ≤ 16*M → 2 ≤ allowance s δ M)
    (P : Words (S h) (s^4) → Batch k (s^4)) (x : Words (S h) (s^4) → ℕ → Label (s^4))
    (B : Finset (Words (S h) (s^4))) (ok : ∀ u ∈ B, Witness wt h S s M u (P u) (x u))
    (u : Words (S h) (s^4)) (hu : u ∈ B) :
    4 * Real.exp (allowance s δ M) *
      ((B.filter (fun y => encode (P y) h S (x y) = encode (P u) h S (x u))).card : ℝ) ≤
    (Fintype.card (Words (S h) (s^4)) : ℝ) := by
  let T := B.filter fun y => encode (P y) h S (x y) = encode (P u) h S (x u)
  have ot : ∀ z ∈ T, Witness wt h S s M z (P z) (x z) :=
    fun z hz => ok z (mem_filter.mp hz).1
  have ref : ∀ z ∈ T, encode (P z) h S (x z) = encode (P u) h S (x u) :=
    fun z hz => (mem_filter.mp hz).2
  have big : 1 ≤ 16*M := by
    have p : 0 < ((P u).singles h S).card := by
      by_contra! e
      have a := (ok u hu).many
      rw [Nat.eq_zero_of_le_zero e, Nat.cast_zero, mul_zero] at a
      exact hm.not_ge a
    have n := p.trans_le (card_le_card (show (P u).singles h S ⊆ S h from filter_subset _ _))
    exact (show (1:ℝ) ≤ (S h).card by exact_mod_cast Nat.succ_le_of_lt n).trans size
  obtain ⟨D, dy, bound, diss⟩ := extract ((P u).singles h S) (filter_subset _ _)
  have sub : D ⊆ S h := dy.trans (filter_subset _ _)
  have atom : ∀ z ∈ T, ∀ v ∈ D, Atomic (row (P z) h (x z) h v) := by
    intro z hz v hv
    rw [equal_rows (ref z hz) h v (sub hv)]
    exact single_atomic (ok u hu).valid (mem_filter.mp (dy hv)).2 (x u)
  have card := projection_bound P x T D sub diss (fun z hz => (ot z hz).valid)
    (fun z hz => (ot z hz).equal) atom
    (fun z hz w hw => equal_rows ((ref z hz).trans (ref w hw).symm))
  have cash : δ*M ≤ 8 * (D.card : ℝ) := by
    linarith only [bound, mul_le_mul_of_nonneg_left (ok u hu).many hd.le]
  have fit := room_in_bits (b := s^4) rfl cash (space big)
  apply (mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg T.card)).trans
  rw [mul_comm]
  exact_mod_cast card

theorem forbid_tickets {k s : ℕ} (S : Lv k → Finset ℕ) (h : Lv k) {δ t M : ℝ}
    (hm : 0 < M) (hd : 0 < δ) (ht : 0 ≤ t)
    (size : ∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val)
    (extract : ∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      Independent wt (D : Set ℕ))
    (cap : totalBill s t M ≤ allowance s δ M) (space : 1 ≤ 16*M → 2 ≤ allowance s δ M) :
    ∃ bad : Finset (Words (S h) (s^4)),
      4 * bad.card ≤ Fintype.card (Words (S h) (s^4)) ∧
      ∀ u P x, Witness wt h S s M u P x → u ∈ bad := by
  let B := (univ : Finset (Words (S h) (s^4))).filter fun u => ∃ P x, Witness wt h S s M u P x
  refine ⟨B, ?_, fun u P x H => mem_filter.mpr ⟨mem_univ _, P, x, H⟩⟩
  have p : ∀ u ∈ B, ∃ P x, Witness wt h S s M u P x := fun _ hu => (mem_filter.mp hu).2
  have : Nonempty (Batch k (s^4)) := ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩
  choose! P x ok using p
  have v : (4:ℝ) * B.card ≤ (Fintype.card (Words (S h) (s^4)) : ℝ) := by
    refine charge_codes (kraft_bill h S (s^4) ht) B (fun z => encode (P z) h S (x z))
      (allowance s δ M) ?_ (by positivity) ?_
    · intro u hu
      exact (bill_le (ok u hu).valid hm ht size (ok u hu).few (ok u hu).close).trans cap
    · intro u hu
      have bound := ticket_fiber hm hd (le_of_mul_le_mul_right (size h) (by positivity))
        extract space P x B ok u hu
      refine le_trans (le_of_eq ?_) bound
      congr 4
  exact_mod_cast v

end Uniform774

namespace Uniform774

variable {G : Type u} [AddCancelCommMonoid G] {wt : ℕ → G} {k b : ℕ}

theorem cancel_collision (X Y : Finset ℕ) (hne : X ≠ Y)
    (heq : ∑ x ∈ X, wt x = ∑ y ∈ Y, wt y) :
    ∃ U W : Finset ℕ, U ⊆ X ∧ W ⊆ Y ∧ Disjoint U W ∧
        (U ∪ W).Nonempty ∧ (∑ u ∈ U, wt u) = ∑ w ∈ W, wt w := by
  refine ⟨X \ (X ∩ Y), Y \ (X ∩ Y), sdiff_subset, sdiff_subset,
    disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hu hw
    exact (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(mem_sdiff.mp hu).1, (mem_sdiff.mp hw).1⟩)
  · by_contra h
    apply hne
    ext v
    constructor
    · intro hx
      by_contra hy
      exact h ⟨v, mem_union_left _ (mem_sdiff.mpr
        ⟨hx, fun hi => hy (mem_inter.mp hi).2⟩)⟩
    · intro hy
      by_contra hx
      exact h ⟨v, mem_union_right _ (mem_sdiff.mpr
        ⟨hy, fun hi => hx (mem_inter.mp hi).1⟩)⟩
  · exact add_right_cancel ((sum_sdiff (f := wt) (inter_subset_left (s₁ := X)
      (s₂ := Y))).trans (heq.trans
        (sum_sdiff (f := wt) (inter_subset_right (s₁ := X) (s₂ := Y))).symm))

/-- A color stores the level modulo b and the b label bits. -/
abbrev Palette (s : ℕ) := Fin (s^4) × (Fin (s^4) → Bool)

theorem palette_size (s : ℕ) : Fintype.card (Palette s) = s^4 * 2^(s^4) := by
  simp [Palette]

/-- Sufficient inequalities on the two parameters of the counting argument. -/
structure Prices (δ : ℝ) (s : ℕ) (t : ℝ) : Prop where
  large : 8 ≤ s
  positive : 0 ≤ t
  cap : ∀ M : ℝ, 0 ≤ M → totalBill s t M ≤ allowance s δ M
  space : ∀ M : ℝ, 1 ≤ 16*M → 2 ≤ allowance s δ M

/-- An arbitrary finite list of weights. Only the indices are natural numbers. -/
theorem finite_word {δ t : ℝ} {s : ℕ} (hd : 0 < δ) (prices : Prices δ s t)
    (F : Finset ℕ) (extA : Extracts wt (F : Set ℕ) δ) :
    ∃ f : ℕ → Palette s, ∀ i, Independent wt {v | v ∈ F ∧ f v = i} := by
  obtain ⟨hs, ht, cap, space⟩ := prices
  let b := s ^ 4
  have hb : 0 < b := Nat.pow_pos (by omega : 0 < s)
  by_cases ne : F.Nonempty
  case neg =>
    refine ⟨fun _ => (⟨0, hb⟩, fun _ => false), ?_⟩
    intro i X hX Y hY _
    exact (eq_empty_of_forall_notMem (fun v hv => ne ⟨v, (hX hv).1⟩)).trans
      (eq_empty_of_forall_notMem (fun v hv => ne ⟨v, (hY hv).1⟩)).symm
  obtain ⟨k, chooseLayers⟩ := OddDegree.selection s hs F ne
  let R := fun (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (E : Finset ℕ) =>
    E.Nonempty ∧
    ∃ U W : Fin (k + 1) → Finset ℕ,
      E = U h ∪ W h ∧
      (∀ j, U j ⊆ S j ∧ W j ⊆ S j ∧ Disjoint (U j) (W j) ∧
        (U j ∪ W j).card * 2 ^ h.val ≤ E.card * 2 ^ j.val ∧
        ((U j ∪ W j).Nonempty → j.val % b = h.val % b)) ∧
      (∑ j, ∑ v ∈ U j, wt v) = ∑ j, ∑ v ∈ W j, wt v
  have support : ∀ h S E, R h S E → E.Nonempty ∧ E ⊆ S h := by
    rintro h S E ⟨ha, U, W, e, incl, _⟩
    exact ⟨ha, e.symm ▸ union_subset (incl h).1 (incl h).2.1⟩
  have grow : ∀ h S T E, (∀ i, S i ⊆ T i) → R h S E → R h T E := by
    rintro h S T E sub ⟨ha, U, W, e, incl, eq⟩
    refine ⟨ha, U, W, e, ?_, eq⟩
    intro j
    exact ⟨(incl j).1.trans (sub j), (incl j).2.1.trans (sub j), (incl j).2.2⟩
  obtain ⟨u, f, good⟩ := chooseLayers R support grow (by
    intro h S M hM sub size

    have extract : ∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
        Independent wt (D : Set ℕ) := fun B hB => extA B (fun _ hv => sub h (hB hv))
    obtain ⟨bad, small, put⟩ := forbid_tickets S h hM hd ht size extract (cap M hM.le) (space M)
    refine ⟨bad, small, ?_⟩
    intro f m B c witness many few close
    choose U W props using fun a => (witness a).2
    let P : Batch k b := ⟨m, c, U, W⟩
    have e (a : Fin m) : B a = P.edge a h := (props a).1
    have valid : Balanced wt P h S := by
      constructor
      · intro a j
        exact union_subset ((props a).2.1 j).1 ((props a).2.1 j).2.1
      · intro a j
        exact ((props a).2.1 j).2.2.1
      · intro a j
        have eq : P.edge a h = B a := (e a).symm
        rw [eq]
        exact ((props a).2.1 j).2.2.2.1
      · exact fun a j => ((props a).2.1 j).2.2.2.2
      · exact fun a => (props a).2.2
    apply put _ P f
    refine ⟨valid, fun _ => rfl, ?_, ?_, ?_⟩
    · have e' : P.singles h S = (S h).filter (fun v =>
          (univ.filter fun a : Fin m => v ∈ B a).card = 1) := by
        ext v
        simp only [Batch.singles, Batch.single, mem_filter, e]
        rfl
      rw [e']
      exact many
    · simpa only [Batch.volume, e] using few
    · simpa only [Batch.errors, e, OddDegree.diffBits] using close)
  let color (v : ℕ) : Fin b × (Fin b → Bool) :=
    (⟨(u v).val % b, Nat.mod_lt _ hb⟩, f v)
  refine ⟨color, ?_⟩
  intro i X hX Y hY heq
  by_contra hne
  obtain ⟨U, W, sU, sW, disj, nonempty, equal⟩ := cancel_collision (wt := wt) X Y hne heq
  let P (j : Fin (k + 1)) := U.filter fun v => u v = j
  let N (j : Fin (k + 1)) := W.filter fun v => u v = j
  let E (j : Fin (k + 1)) := P j ∪ N j
  have info (j) (v : ℕ) (hv : v ∈ E j) : v ∈ F ∧ u v = j ∧ color v = i := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨hv', lev⟩ := mem_filter.mp h
      exact ⟨(hX (sU hv')).1, lev, (hX (sU hv')).2⟩
    · obtain ⟨hv', lev⟩ := mem_filter.mp h
      exact ⟨(hY (sW hv')).1, lev, (hY (sW hv')).2⟩
  have live : ∃ j, (E j).Nonempty := by
    obtain ⟨v, hv⟩ := nonempty
    refine ⟨u v, v, ?_⟩
    rcases mem_union.mp hv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h, rfl⟩)
  obtain ⟨h, alive, dom⟩ := OMA.R_Erdos774_erdos_774_R2.dominant E live
  have residue (j) (hj : (E j).Nonempty) : j.val % b = i.1.val := by
    obtain ⟨v, hv⟩ := hj
    obtain ⟨_, lev, col⟩ := info j v hv
    rw [← lev, ← col]
  apply good h (E h) _ i.2 (fun v hv => congrArg Prod.snd (info h v hv).2.2)
  refine ⟨alive, P, N, rfl, ?_, ?_⟩
  · intro j
    have incl : E j ⊆ F.filter (fun v => u v = j) :=
      fun v hv => mem_filter.mpr ⟨(info j v hv).1, (info j v hv).2.1⟩
    exact ⟨subset_union_left.trans incl, subset_union_right.trans incl,
      disj.mono (filter_subset _ _) (filter_subset _ _), dom j,
      fun hj => (residue j hj).trans (residue h alive).symm⟩
  · exact (sum_fiberwise U u wt).trans (equal.trans (sum_fiberwise W u wt).symm)

end Uniform774

namespace Uniform774

variable {G : Type u} [AddCancelCommMonoid G] {ι : Type v} {κ : Type w}

/-- Pull a dissociated family back along a map that is injective on
the specified finite sample. Only weights on the sample matter. -/
theorem pull {v : ι → G} {z : κ → G} {e : ι → κ} {F : Finset ι}
    {A : Set ι} {B : Set κ} (h : Independent z B)
    (inj : Set.InjOn e (F : Set ι)) (sub : A ⊆ F)
    (toB : ∀ x ∈ A, e x ∈ B) (agree : ∀ x ∈ A, z (e x) = v x) :
    Independent v A := by
  intro X hx Y hy eq
  have hX : X ⊆ F := fun _ hx' => sub (hx hx')
  have hY : Y ⊆ F := fun _ hy' => sub (hy hy')
  have transfer (S : Finset ι) (hs : (S : Set ι) ⊆ A) :
      (↑(S.image e) : Set κ) ⊆ B ∧ (∑ x ∈ S.image e, z x) = ∑ x ∈ S, v x := by
    constructor
    · intro y hmem
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hmem
      exact toB x (hs hx')
    · rw [sum_image (inj.mono (hs.trans sub))]
      exact sum_congr rfl fun x ha => agree x (hs ha)
  obtain ⟨x,ex⟩ := transfer X hx
  obtain ⟨y,ey⟩ := transfer Y hy
  exact (image_eq_image_iff_of_injOn inj hX hY).mp (h x y (ex.trans (eq.trans ey.symm)))

theorem extract_sample {v : ι → G} {e : κ → ι} {A : Set ι} {F : Finset κ}
    {δ : ℝ} (ex : Extracts v A δ) (inj : Set.InjOn e (F : Set κ))
    (sub : ∀ i ∈ F, e i ∈ A) : Extracts (v ∘ e) (F : Set κ) δ := by
  intro B hb
  have hB : (↑(B.image e) : Set ι) ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact sub i (hb hi)
  obtain ⟨D,hd,sz,ok⟩ := ex (B.image e) hB
  obtain ⟨T,ht,rfl⟩ := subset_image_iff.mp hd
  have hT : (T : Set κ) ⊆ F := fun _ h => hb (ht h)
  rw [card_image_of_injOn (inj.mono hb), card_image_of_injOn (inj.mono hT)] at sz
  refine ⟨T,ht,sz,pull ok inj hT ?_ (fun _ _ => rfl)⟩
  exact fun x hx => mem_image.mpr ⟨x,hx,rfl⟩

/-- Enumerate the indices in one finite sample. No global countability
assumption or embedding of the ambient group is used. -/
theorem finite_palette {v : ι → G} {δ t : ℝ} {s : ℕ} (hd : 0 < δ)
    (prices : Prices δ s t) {A : Set ι} (ex : Extracts v A δ)
    (F : Finset ι) (sub : (F : Set ι) ⊆ A) :
    ∃ g : ι → Palette s, ∀ i, Independent v {x | x ∈ F ∧ g x = i} := by
  by_cases live : F.Nonempty
  case neg =>
    have pos : 0 < s^4 := Nat.pow_pos (lt_of_lt_of_le (by decide : (0:ℕ) < 8) prices.large)
    refine ⟨fun _ => (⟨0,pos⟩, fun _ => false), ?_⟩
    intro i X hX Y hY _
    exact (eq_empty_of_forall_notMem (fun x hx => live ⟨x,(hX hx).1⟩)).trans
      (eq_empty_of_forall_notMem (fun x hx => live ⟨x,(hY hx).1⟩)).symm
  obtain ⟨x₀,_⟩ := live
  let e : ι → ℕ := fun x => if h : x ∈ F then (F.equivFin ⟨x,h⟩).val else 0
  let d : ℕ → ι := fun n => if h : n < F.card then (F.equivFin.symm ⟨n,h⟩).val else x₀
  have inv (x : ι) (hx : x ∈ F) : d (e x) = x := by
    dsimp only [e,d]
    rw [dif_pos hx, dif_pos (F.equivFin ⟨x,hx⟩).isLt]
    exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨x,hx⟩)
  have inj : Set.InjOn e (F : Set ι) := by
    intro x hx y hy h
    exact (inv x hx).symm.trans ((congrArg d h).trans (inv y hy))
  have dinj : Set.InjOn d (↑(F.image e) : Set ℕ) := by
    intro m hm n hn h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    rw [inv x hx, inv y hy] at h
    exact congrArg e h
  have inside : ∀ i ∈ F.image e, d i ∈ A := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [inv x hx]
    exact sub hx
  obtain ⟨f,hf⟩ := finite_word hd prices (F.image e) (extract_sample ex dinj inside)
  refine ⟨f ∘ e,fun i => pull (hf i) inj (fun _ hx => hx.1) ?_ ?_⟩
  · exact fun x hx => ⟨mem_image.mpr ⟨x,hx.1,rfl⟩,hx.2⟩
  · exact fun x hx => congrArg v (inv x hx.1)

/-- Compactness produces a single coloring for arbitrary index sets. -/
theorem color {δ t : ℝ} {s : ℕ} (hd : 0 < δ) (prices : Prices δ s t)
    {v : ι → G} {A : Set ι} (ex : Extracts v A δ) :
    ∃ f : ι → Palette s, ∀ i, Independent v {x | x ∈ A ∧ f x = i} := by
  choose g hg using fun F : Finset ι =>
    finite_palette hd prices ex (F.filter (· ∈ A)) (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨f,hf⟩ := Finset.rado_selection (β := fun _ => Palette s) g
  refine ⟨f,?_⟩
  intro i X hx Y hy eq
  obtain ⟨T,hT,agree⟩ := hf (X ∪ Y)
  have full : ∀ x ∈ X ∪ Y, x ∈ T.filter (· ∈ A) ∧ g T x = i := by
    intro x h
    have a : x ∈ A ∧ f x = i := (mem_union.mp h).elim (fun m => hx m) (fun m => hy m)
    exact ⟨mem_filter.mpr ⟨hT h,a.1⟩,(agree x h).symm.trans a.2⟩
  exact hg T i (fun x h => full x (mem_union_left _ h))
    (fun x h => full x (mem_union_right _ h)) eq

end Uniform774

namespace Uniform774

variable {G : Type u} [AddCancelCommMonoid G] {ι : Type v}

/-- A convenient sufficient condition for the counting budget.
The error price t can be chosen independently of the available sets. -/
theorem budget {δ t : ℝ} {s : ℕ} (hs : 8 ≤ s) (ht : 0 ≤ t)
    (expcost : 8192 * Real.exp (-t) ≤ δ)
    (size : 33554432 * (t+1) ≤ (s:ℝ) * δ) : Prices δ s t := by
  have big : (8:ℝ) ≤ s := by exact_mod_cast hs
  have unit : (1:ℝ) ≤ (s:ℝ)^3 := one_le_pow₀ (by linarith)
  have high := mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ (s:ℝ)^3)
  have part : 65536 + 524288 * t * (s:ℝ)^3 ≤ δ * (s:ℝ)^4 / 64 := by
    linarith only [high,unit]
  have reserve : 1024 ≤ δ * (s:ℝ)^4 := by
    linarith only [part, mul_nonneg ht (by positivity : 0 ≤ (s:ℝ)^3)]
  refine ⟨hs,ht,?_,?_⟩
  · intro M hm
    unfold totalBill allowance
    linarith only [mul_le_mul_of_nonneg_right part hm,
      mul_le_mul_of_nonneg_right expcost (by positivity : 0 ≤ M * (s:ℝ)^4)]
  · intro M hm
    unfold allowance
    have pos : 0 ≤ M := by linarith
    linarith only [mul_le_mul_of_nonneg_right reserve pos,hm]

/-- One may choose a freely specified palette scale s and a separate
accuracy parameter n representing a dyadic lower bound on the proportion. -/
theorem dyadic_prices {δ : ℝ} {n s : ℕ} (hs : 8 ≤ s)
    (hd : 1 ≤ δ * 2^n)
    (size : 33554432 * ((n:ℝ)+14) ≤ (s:ℝ) * δ) :
    Prices δ s ((n:ℝ)+13) := by
  have pos : 0 < δ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hd) (by positivity)
  apply budget hs (by positivity)
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have lo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have bound : (2:ℝ)^(n+13) ≤ Real.exp ((n:ℝ)+13) := by
      have e := pow_le_pow_left₀ (by norm_num) lo (n+13)
      rw [← Real.exp_nat_mul, mul_one] at e
      push_cast at e
      exact e
    calc
      (8192:ℝ) ≤ 8192 * (δ * 2^n) := by linarith only [hd]
      _ = δ * 2^(n+13) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound pos.le
  · linarith only [size]

/-- Exponential growth from the first admissible scale. -/
theorem exponential_bound {n : ℕ} (hn : 64 ≤ n) :
    (33554432 * ((n:ℝ)+14))^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    push_cast
    rw [pow_succ (2:ℝ) i]
    have lo : (64:ℝ) ≤ i := by exact_mod_cast hi
    nlinarith only [sq_nonneg (i:ℝ),lo,ih]

/-- If n ≥ 64 and δ ≥ 2^(-n/2), the palette promised in the manuscript
is admissible. The assumption on δ uses a square to avoid real powers. -/
theorem manuscript_prices {δ : ℝ} {n : ℕ} (hd : 0 < δ)
    (hn : 64 ≤ n) (frac : 1 ≤ δ^2 * 2^n) : Prices δ (2^n) ((n:ℝ)+13) := by
  have aux : 33554432 * ((n:ℝ)+14) ≤ (2:ℝ)^n * δ := by
    have sq : (33554432 * ((n:ℝ)+14))^2 ≤ ((2:ℝ)^n * δ)^2 := by
      refine (exponential_bound hn).trans ?_
      have a := mul_le_mul_of_nonneg_left frac (show 0 ≤ (2:ℝ)^n by positivity)
      linarith only [a]
    exact le_of_sq_le_sq sq (by positivity)
  apply dyadic_prices
  · exact le_trans (by norm_num : (8:ℕ) ≤ 2^3)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · linarith only [aux, Nat.cast_nonneg (α := ℝ) n]
  · push_cast
    exact aux

/-- Uniform quantitative form, valid also for any indexed family of
weights in a cancellative commutative monoid. -/
theorem quantitative {δ : ℝ} {n s : ℕ} (hs : 8 ≤ s)
    (hd : 1 ≤ δ * 2^n)
    (size : 33554432 * ((n:ℝ)+14) ≤ (s:ℝ) * δ)
    {v : ι → G} {A : Set ι} (ex : Extracts v A δ) :
    ∃ f : ι → Palette s, ∀ i, Independent v {x | x ∈ A ∧ f x = i} := by
  have pos : 0 < δ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hd) (by positivity)
  exact color pos (dyadic_prices hs hd size) ex

theorem manuscript {δ : ℝ} {n : ℕ} (hd : 0 < δ)
    (hn : 64 ≤ n) (frac : 1 ≤ δ^2 * 2^n) {A : Set G} (ex : Extracts id A δ) :
    ∃ f : G → Palette (2^n), ∀ i, Independent id {x | x ∈ A ∧ f x = i} :=
  color hd (manuscript_prices hd hn frac) ex

/-- A single palette depending only on δ, chosen before the family,
its cardinality or even the additive structure is specified. -/
theorem uniform (δ : ℝ) (hd : 0 < δ) :
    ∃ s : ℕ, 8 ≤ s ∧ ∀ {M : Type u} [AddCancelCommMonoid M]
      {J : Type v} {v : J → M} {A : Set J}, Extracts v A δ →
      ∃ f : J → Palette s, ∀ i, Independent v {x | x ∈ A ∧ f x = i} := by
  obtain ⟨s,t,hs,ht,cap,space⟩ := choose_prices δ hd
  refine ⟨s,hs,?_⟩
  intro M _ J v A ex
  exact color hd (t := t) ⟨hs,ht,cap,space⟩ ex

end Uniform774

namespace Uniform774

/-- The partition conclusion with the stated number of colors, written
without the auxiliary definitions from the argument. -/
theorem abelian_group {G : Type u} [AddCommGroup G] {A : Set G}
    {δ : ℝ} {n : ℕ} (hd : 0 < δ) (hn : 64 ≤ n) (frac : 1 ≤ δ^2 * 2^n)
    (ex : ∀ B : Finset G, (B : Set G) ⊆ A → ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      ∀ X : Finset G, X ⊆ D → ∀ Y : Finset G, Y ⊆ D →
        (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = Y) :
    let b : ℕ := 2^(4*n)
    ∃ f : G → Fin (b * 2^b), ∀ i, ∀ X : Finset G, (∀ x ∈ X, x ∈ A ∧ f x = i) →
      ∀ Y : Finset G, (∀ y ∈ Y, y ∈ A ∧ f y = i) →
        (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = Y := by
  intro b
  have property : Extracts id A δ := by
    intro B hB
    obtain ⟨D,sub,big,good⟩ := ex B hB
    exact ⟨D,sub,big,fun X hx Y hy => good X hx Y hy⟩
  obtain ⟨g,hg⟩ := manuscript hd hn frac property
  have num : Fintype.card (Palette (2^n)) = b * 2^b := by
    rw [palette_size]
    dsimp only [b]
    rw [Nat.mul_comm 4 n, pow_mul]
  let e := Fintype.equivFinOfCardEq num
  refine ⟨e ∘ g,?_⟩
  intro i X hx Y hy eq
  have transfer (S : Finset G) (h : ∀ x ∈ S, x ∈ A ∧ (e ∘ g) x = i) :
      (S : Set G) ⊆ {x | x ∈ A ∧ g x = e.symm i} := by
    intro x hx'
    refine ⟨(h x hx').1,?_⟩
    exact e.eq_symm_apply.mpr (h x hx').2
  exact hg (e.symm i) (transfer X hx) (transfer Y hy) eq

end Uniform774
