import OMAReductions.R_Erdos774_erdos_774_R2
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq

-- Credit: @TanmayPatil-1
-- SPDX-License-Identifier: Apache-2.0

/-
Erdős 774. Counting for a fixed availability profile.

Tanmay Patil with OpenAI Codex. The account holder directed the project.
OpenAI Codex developed the argument and Lean formalization.

An earlier proof of the original Erdős problem by JenW1N was approved on
15 December 2026. We claim no priority for that result.
https://conjectures.io/problems/erdos774-erdos-774

The following finite lemma is part of our independent approach.
https://github.com/TanmayPatil-1/math-research-records/tree/e991b2c661fb9720bde980c49e805ea547a5e820/records/erdos-774-complete

Here is a direct weighted count. A word is an assignment of bit strings
at the primary level. For each bad word, retain one list witnessing failure.
Store the counts at each level, vertex, sign and proposed label. At the
primary level store each label relative to the word at the given vertex.
The resulting histogram determines which vertices occur exactly once.

Choose a dissociated subset D of these singleton vertices. Two words in the
same fiber that agree off D agree everywhere. To prove this, read the
equalities from the common record one proposed label at a time. All other
levels and all terms outside D cancel. Since each remaining row records one
occurrence with a fixed sign, we obtain an equality of two subset sums in D.
Dissociation forces the matching coefficients to coincide. This recovers
all bits of the words on D, without needing the grouping of witnesses.

For the count, give each possible histogram an exponential weight. Kraft
inequalities apply to every finite set of histograms. On the primary level
a mask with many flips costs more. At remote levels, trade off the cost per
bin against the cost per occurrence using the opposite geometric bounds on
the two quantities. The parameters leave enough room for a factor of four.
The proof is uniform in the profile, list length and number of levels.
-/

open Finset Function
open scoped Classical
noncomputable section

/- Partial Kraft sums and the cost of a fiber. -/

namespace DissPart

/-- A code may have a countable or even larger alphabet.
Only the partial sums on finite sets of words will be needed. -/
def Kraft {α : Type} (cost : α → ℝ) : Prop :=
  ∀ F : Finset α, ∑ a ∈ F, Real.exp (-cost a) ≤ 1

theorem kraft_pi {ι : Type} [Fintype ι] {A : ι → Type}
    (c : ∀ i, A i → ℝ) (hc : ∀ i, Kraft (c i)) :
    Kraft (fun x : ∀ i, A i => ∑ i, c i (x i)) := by
  intro F
  let t := fun i => F.image (fun x => x i)
  have sub : F ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun y => y i) hx)
  calc
    ∑ x ∈ F, Real.exp (-(∑ i, c i (x i))) =
        ∑ x ∈ F, ∏ i, Real.exp (-c i (x i)) := by
          apply sum_congr rfl
          intro x _
          rw [← Real.exp_sum, sum_neg_distrib]
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, Real.exp (-c i (x i)) :=
        sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => prod_nonneg
          (fun i _ => (Real.exp_pos _).le))
    _ = ∏ i, ∑ a ∈ t i, Real.exp (-c i a) :=
        (prod_univ_sum t (fun i a => Real.exp (-c i a))).symm
    _ ≤ 1 := prod_le_one (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (fun i _ => hc i (t i))

theorem kraft_count {a b : ℝ} (h : Real.exp (-a) + Real.exp (-b) ≤ 1) :
    Kraft (fun n : ℕ => b + (n : ℝ)*a) := by
  intro F
  obtain ⟨n, hn⟩ := exists_nat_subset_range F
  calc
    ∑ m ∈ F, Real.exp (-(b + (m : ℝ)*a))
        ≤ ∑ m ∈ range n, Real.exp (-(b + (m : ℝ)*a)) :=
            sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => (Real.exp_pos _).le)
    _ = (∑ m ∈ range n, Real.exp (-a) ^ m) * Real.exp (-b) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro m _
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
    _ ≤ (∑ m ∈ range n, Real.exp (-a) ^ m) * (1 - Real.exp (-a)) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (sum_nonneg fun m _ => pow_nonneg (Real.exp_pos _).le _)
    _ = 1 - Real.exp (-a) ^ n := geom_sum_mul_neg _ _
    _ ≤ 1 := sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)

theorem exp_two_le_one {a : ℝ} (ha : 1 ≤ a) :
    Real.exp (-a) + Real.exp (-(2 * Real.exp (-a))) ≤ 1 := by
  let p := Real.exp (-a)
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hq : p ≤ 1/2 := by
    unfold p
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp a])
  have hh : Real.exp (-(2*p)) ≤ 1/(1+2*p) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (2*p)])
  have hw : 1/(1+2*p) ≤ 1-p := by
    apply (div_le_iff₀ (by positivity : 0 < 1+2*p)).mpr
    nlinarith
  change p + Real.exp (-(2*p)) ≤ 1
  linarith

end DissPart

namespace DissPart

theorem exp_half_le_two : Real.exp (1/2) ≤ 2 :=
  (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).trans (by norm_num)

theorem two_le_exp_one : (2:ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp 1]

theorem exp_small_mul (a : ℝ) (n : ℕ) (h : (n : ℝ) ≤ a) :
    Real.exp (-a) * 2 ^ n ≤ 1 := by
  have hd : (2:ℝ)^n ≤ Real.exp a := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two_le_exp_one n
    rw [← Real.exp_nat_mul, mul_one] at hh
    exact hh.trans (Real.exp_le_exp.mpr h)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact hd

theorem exp_bound_of_bits {d b : ℕ} {L : ℝ} (h : 2*L ≤ (d:ℝ)*b/2) (hl : 2 ≤ L) :
    4 * Real.exp L ≤ ((2:ℝ)^b)^d := by
  calc
    _ ≤ Real.exp 2 * Real.exp L := by
      have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two_le_exp_one 2
      have sk : (4:ℝ) ≤ Real.exp 2 := by
        rw [← Real.exp_nat_mul] at a
        norm_num at a
        exact a
      exact mul_le_mul_of_nonneg_right sk (Real.exp_pos _).le
    _ = Real.exp (2+L) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (↑(b*d)*(1/2)) := by
      rw [Real.exp_le_exp, Nat.cast_mul]
      nlinarith
    _ = Real.exp (1/2) ^ (b*d) := Real.exp_nat_mul _ _
    _ ≤ 2^(b*d) := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _
    _ = _ := pow_mul 2 b d

/-- One code suffices per bad coloring. Small weight fibers give a global count. -/
theorem charge_codes {α β : Type} {W : β → ℝ} (H : Kraft W)
    (S : Finset α) (encode : α → β) (cap : ℝ)
    (hcost : ∀ a ∈ S, W (encode a) ≤ cap)
    {N : ℝ} (hn : 0 ≤ N)
    (hfiber : ∀ a ∈ S, 4 * Real.exp cap *
      ((S.filter (fun y => encode y = encode a)).card : ℝ) ≤ N) :
    4 * (S.card : ℝ) ≤ N := by
  let t := S.image encode
  have hh (w : β) (hw : w ∈ t) :
      4 * ((S.filter (fun y => encode y = w)).card : ℝ) ≤ Real.exp (-W w) * N := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hcost a ha))) hn)
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
    linarith only [hfiber a ha]
  have e : ∑ w ∈ t, ((S.filter fun y => encode y = w).card : ℝ) = (S.card : ℝ) := by
    simpa using (sum_fiberwise_of_maps_to (g := encode) (s := S) (t := t)
      (fun y hy => mem_image_of_mem encode hy) (fun _ => (1:ℝ)))
  rw [← e, mul_sum]
  exact (sum_le_sum hh).trans (by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (H t) hn).trans_eq (one_mul _))

theorem fiber_projection {V : Type} [Fintype V] {b : ℕ} (X : Finset V)
    (T : Finset (V → Fin b → Bool))
    (inj : ∀ f ∈ T, ∀ g ∈ T, (∀ v ∉ X, f v = g v) → f = g) :
    T.card * (2^b)^X.card ≤ Fintype.card (V → Fin b → Bool) := by
  let proj : (V → Fin b → Bool) → (↥(univ \ X : Finset V) → Fin b → Bool) :=
    fun f v => f v.val
  have P : Set.InjOn proj (T : Set (V → Fin b → Bool)) := by
    intro f hf g hg eq
    exact inj f hf g hg fun v hv => congrFun eq ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩
  have U := card_le_card_of_injOn (s := T) (t := univ) proj
    (fun _ _ => mem_univ _) P
  have e : (univ \ X : Finset V).card + X.card = Fintype.card V := by
    simpa using (card_sdiff_add_card_eq_card (subset_univ X))
  have u : T.card ≤ (2^b)^(univ \ X : Finset V).card := by
    simpa [card_sdiff_of_subset (subset_univ X)] using U
  apply le_trans (Nat.mul_le_mul_right _ u)
  rw [← pow_add, e]
  simp

end DissPart

/- Mask costs, prices at other levels and a summable tail. -/

namespace DissPart

abbrev Label (b : ℕ) := Fin b → Bool

def flipBits {b : ℕ} (x y : Label b) : Label b := fun i => decide (x i ≠ y i)

theorem unflip {b : ℕ} (x y : Label b) : flipBits x (flipBits x y) = y := by
  funext i
  simp only [flipBits]
  exact (show ∀ a b : Bool, decide (a ≠ decide (a ≠ b)) = b from by decide) (x i) (y i)

theorem flip_swap {b : ℕ} (x y : Label b) : flipBits x y = flipBits y x := by
  funext i
  simp only [flipBits, ne_comm]

theorem flip_cancel {b : ℕ} (x y z : Label b)
    (h : flipBits x z = flipBits y z) : x = y := by
  rw [flip_swap x z, flip_swap y z] at h
  exact (unflip z x).symm.trans ((congrArg (flipBits z) h).trans (unflip z y))

def bitPrice {b : ℕ} (t : ℝ) (x : Label b) :=
  1 + (b : ℝ) * Real.exp (-t) + ∑ i, if x i then t else 0

theorem bitPrice_formula {b : ℕ} (t : ℝ) (x y : Label b) :
    bitPrice t (flipBits x y) =
    1 + b * Real.exp (-t) + ((univ.filter fun i => x i ≠ y i).card : ℝ) * t := by
  simp only [bitPrice, flipBits, decide_eq_true_eq, ← sum_filter, sum_const, nsmul_eq_mul]

theorem bitPrice_one {b : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Label b) :
    1 ≤ bitPrice t x := by
  have H : 0 ≤ ∑ i, if x i then t else (0:ℝ) := by
    apply sum_nonneg
    intro i _
    split <;> first | exact ht | exact le_rfl
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) H

theorem bitPrice_sum (b : ℕ) (t : ℝ) :
    (∑ x : Label b, Real.exp (-bitPrice t x)) ≤ 1 := by
  let w : Bool → ℝ := fun i => if i then t else 0
  have e : ∑ x : Label b, ∏ i, Real.exp (-w (x i)) = (1 + Real.exp (-t)) ^ b := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) (a : Bool) => Real.exp (-w a))]
    simp [w, add_comm]
  calc
    ∑ x : Label b, Real.exp (-bitPrice t x) =
        Real.exp (-(1+b*Real.exp (-t))) * (1 + Real.exp (-t)) ^ b := by
      rw [← e, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib, ← neg_add]
      rfl
    _ ≤ Real.exp (-(1+b*Real.exp (-t))) * Real.exp (Real.exp (-t)) ^ b := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp (Real.exp (-t))
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      linarith

def overhead (a : ℝ) : ℝ := 2 * Real.exp (-a)

theorem bit_overhead (b : ℕ) (t : ℝ) :
    (∑ x : Label b, overhead (bitPrice t x)) ≤ 2 := by
  unfold overhead
  rw [← mul_sum]
  linarith [bitPrice_sum b t]

end DissPart

namespace DissPart

def spend (u : ℕ) : ℝ := (u + 1 : ℝ) / 2 ^ u

theorem spend_pos (u : ℕ) : 0 < spend u := by unfold spend; positivity

theorem spend_sum (s : Finset ℕ) : ∑ u ∈ s, spend u ≤ 4 := by
  have telescopes (n : ℕ) :
      ∑ u ∈ range n, spend u = 4 - (2 * (n:ℝ) + 4) / 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, spend, Nat.cast_succ, pow_succ]
      field_simp
      ring
  obtain ⟨n, sub⟩ := exists_nat_subset_range s
  apply (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => (spend_pos u).le)).trans
  rw [telescopes]
  exact sub_le_self _ (by positivity)

theorem spend_all {k : ℕ} (h : Fin (k+1)) :
    (∑ j : Fin (k+1), spend (Nat.dist j.val h.val)) ≤ 8 := by
  let a (j : Fin (k+1)) := j.val ≤ h.val
  let d (j : Fin (k+1)) := Nat.dist j.val h.val
  have step (t : Finset (Fin (k+1))) (inj : Set.InjOn d t) :
      ∑ j ∈ t, spend (d j) ≤ 4 := by
    simpa only [sum_image inj] using spend_sum (t.image d)
  have lower := step (univ.filter a) (by
    intro i hi j hj eq
    have ha : i.val ≤ h.val := (mem_filter.mp hi).2
    have hb : j.val ≤ h.val := (mem_filter.mp hj).2
    unfold d Nat.dist at eq
    exact Fin.ext (by omega))
  have upper := step (univ.filter fun j => ¬ a j) (by
    intro i hi j hj eq
    have ha : ¬ i.val ≤ h.val := (mem_filter.mp hi).2
    have hb : ¬ j.val ≤ h.val := (mem_filter.mp hj).2
    unfold d Nat.dist at eq
    exact Fin.ext (by omega))
  rw [← sum_filter_add_sum_filter_not univ a]
  exact (add_le_add lower upper).trans (by norm_num)

theorem level_gap {j h b : ℕ} (hne : j ≠ h) (hm : j % b = h % b) :
    b ≤ Nat.dist j h := by
  rcases lt_or_gt_of_ne hne with low | high
  · rw [Nat.dist_eq_sub_of_le low.le]
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' low.le).mp hm)
  · rw [Nat.dist_eq_sub_of_le_right high.le]
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' high.le).mp hm.symm)

def highPrice (b u : ℕ) : ℝ := 6 * (1 + (b:ℝ) + u)

theorem highPrice_one (b u : ℕ) : 1 ≤ highPrice b u := by
  unfold highPrice
  linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) u]

theorem highPrice_le {b u : ℕ} (h : b ≤ u) :
    highPrice b u ≤ 18 * ((u:ℝ) + 1) := by
  unfold highPrice
  linarith [show (b:ℝ) ≤ u by exact_mod_cast h, Nat.cast_nonneg (α := ℝ) u]

theorem lowPrice_bound (b u : ℕ) :
    2 * Real.exp (-highPrice b u) * (2:ℝ) ^ b * 4 ^ u * 2 ^ u ≤ 1 := by
  have h := exp_small_mul (highPrice b u) (b + u + u + u + 1) (by
    unfold highPrice
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) u])
  simp only [pow_add, pow_one] at h
  rw [show (4:ℝ) ^ u = (2:ℝ) ^ u * 2 ^ u by rw [← mul_pow]; norm_num]
  linarith only [h]

end DissPart

namespace DissPart

/-- The lower levels have many bins but few entries. The upper levels
at distance at least b have few bins but may have many entries. -/
def swapFees (j h b : ℕ) : Prop := h < j ∧ b ≤ Nat.dist j h

def startFee (j h b : ℕ) : ℝ :=
  let L := highPrice b (Nat.dist j h)
  if swapFees j h b then L else overhead L

def itemFee (j h b : ℕ) : ℝ :=
  let L := highPrice b (Nat.dist j h)
  if swapFees j h b then overhead L else L

theorem kraft_fees (j h b : ℕ) :
    Real.exp (-itemFee j h b) + Real.exp (-startFee j h b) ≤ 1 := by
  unfold itemFee startFee
  by_cases h' : swapFees j h b
  · simp only [if_pos h']
    rw [add_comm]
    exact exp_two_le_one (highPrice_one _ _)
  · simp only [if_neg h']
    exact exp_two_le_one (highPrice_one _ _)

theorem shrink_slots {j h : ℕ} {V M : ℝ} (size : V * 4 ^ j ≤ 16 * M * 4 ^ h)
    (lo : j ≤ h) : V ≤ 16 * M * 4 ^ Nat.dist j h := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4:ℝ)^j)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le lo, Nat.sub_add_cancel lo]
  exact size

theorem grow_slots {j h : ℕ} {V M : ℝ} (size : V * 4 ^ j ≤ 16 * M * 4 ^ h)
    (hi : h ≤ j) : V * 4 ^ Nat.dist j h ≤ 16 * M := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4:ℝ)^h)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le_right hi, Nat.sub_add_cancel hi]
  exact size

theorem slot_control {j h : ℕ} {V M : ℝ} (hm : 0 ≤ M)
    (size : V * 4 ^ j ≤ 16 * M * 4 ^ h) : V ≤ 16 * M * 4 ^ Nat.dist j h := by
  rcases le_total j h with lo | hi
  · exact shrink_slots size lo
  have p : (1:ℝ) ≤ 4 ^ Nat.dist j h := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 16 * M := by
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4:ℝ)^(Nat.dist j h))).mp
      exact (grow_slots size hi).trans (le_mul_of_one_le_right (by positivity) p)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) p

theorem shrink_entries {j h : ℕ} {R M : ℝ} (cnt : R * 2 ^ h ≤ 128 * M * 2 ^ j)
    (lo : j ≤ h) : R * 2 ^ Nat.dist j h ≤ 128 * M := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^j)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le lo, Nat.sub_add_cancel lo]
  exact cnt

theorem grow_entries {j h : ℕ} {R M : ℝ} (cnt : R * 2 ^ h ≤ 128 * M * 2 ^ j)
    (hi : h ≤ j) : R ≤ 128 * M * 2 ^ Nat.dist j h := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^h)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le_right hi, Nat.sub_add_cancel hi]
  exact cnt

end DissPart

namespace DissPart

theorem fee_slots_small {V M : ℝ} {b u : ℕ} (hm : 0 ≤ M)
    (size : V ≤ 16 * M * 4 ^ u) :
    2 * V * (2:ℝ) ^ b * overhead (highPrice b u) ≤ 32 * M * spend u := by
  have h := lowPrice_bound b u
  unfold overhead spend
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)).mpr
  have pos := Real.exp_pos (-highPrice b u)
  calc
    _ ≤ 2 * (16 * M * 4 ^ u) * (2:ℝ)^b * (2 * Real.exp (-highPrice b u)) * 2^u := by
      gcongr
    _ = 32 * M * (2 * Real.exp (-highPrice b u) * 2 ^ b * 4 ^ u * 2 ^ u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_left (by positivity)))
      (by positivity)

theorem fee_items_large {R M : ℝ} {b u : ℕ} (hm : 0 ≤ M)
    (cnt : R * 2 ^ u ≤ 128 * M) (far : b ≤ u) :
    R * highPrice b u ≤ 2304 * M * spend u := by
  unfold spend
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)]
  calc
    _ = R * 2 ^ u * highPrice b u := by ring
    _ ≤ 128 * M * (18 * ((u:ℝ) + 1)) :=
      mul_le_mul cnt (highPrice_le far) (by linarith [highPrice_one b u]) (by positivity)
    _ = _ := by ring

theorem fee_slots_large {V M : ℝ} {b u : ℕ} (hv : 0 ≤ V)
    (size : V * 4 ^ u ≤ 16 * M) (far : b ≤ u) :
    2 * V * (2:ℝ) ^ b * highPrice b u ≤ 576 * M * spend u := by
  unfold spend
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)]
  have p : (2:ℝ) ^ b ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) far
  have pair : (2:ℝ) ^ u * 2 ^ u = 4 ^ u := by rw [← mul_pow]; norm_num
  calc
    _ ≤ 2 * V * (2:ℝ)^u * (18 * ((u:ℝ)+1)) * 2 ^ u := by
      gcongr
      · linarith [highPrice_one b u]
      · exact highPrice_le far
    _ = 2 * (V * 4 ^ u) * (18 * ((u:ℝ)+1)) := by rw [← pair]; ring
    _ ≤ 2 * (16 * M) * (18 * ((u:ℝ)+1)) := by gcongr
    _ = _ := by ring

theorem fee_items_small {R M : ℝ} {b u : ℕ} (hm : 0 ≤ M)
    (cnt : R ≤ 128 * M * 2 ^ u) :
    R * overhead (highPrice b u) ≤ 128 * M * spend u := by
  have hh : 2 * Real.exp (-highPrice b u) * 2 ^ u * 2 ^ u ≤ 1 := by
    apply le_trans _ (lowPrice_bound b u)
    have p : (1:ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have q : (2:ℝ) ^ u ≤ 4 ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hz : 2 * Real.exp (-highPrice b u) ≤ 2 * Real.exp (-highPrice b u) * 2 ^ b :=
      le_mul_of_one_le_right (by positivity) p
    exact mul_le_mul_of_nonneg_right (mul_le_mul hz q (by positivity) (by positivity))
      (by positivity)
  unfold overhead spend
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)]
  calc
    _ ≤ 128 * M * 2 ^ u * (2 * Real.exp (-highPrice b u)) * 2 ^ u := by gcongr
    _ = 128 * M * (2 * Real.exp (-highPrice b u) * 2 ^ u * 2 ^ u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_left (by positivity)))
      (by positivity)

theorem fee_side {j h b : ℕ} {V R M : ℝ} (hm : 0 ≤ M) (hv : 0 ≤ V) (hr : 0 ≤ R)
    (size : V * 4 ^ j ≤ 16 * M * 4 ^ h) (cnt : R * 2 ^ h ≤ 128 * M * 2 ^ j)
    (hne : j ≠ h) (res : 0 < R → j % b = h % b) :
    2 * V * (2:ℝ)^b * startFee j h b + R * itemFee j h b ≤
    4096 * M * spend (Nat.dist j h) := by
  have pp := mul_nonneg hm (spend_pos (Nat.dist j h)).le
  unfold startFee itemFee
  by_cases swap : swapFees j h b
  · simp only [if_pos swap]
    have a := fee_slots_large hv (grow_slots size swap.1.le) swap.2
    have c := fee_items_small (b := b) hm (grow_entries cnt swap.1.le)
    linarith only [pp, a, c]
  · simp only [if_neg swap]
    have a := fee_slots_small (b := b) hm (slot_control hm size)
    rcases hr.eq_or_lt with rfl | pos
    · linarith only [pp, a]
    have far := level_gap hne (res pos)
    have low : j ≤ h := le_of_not_gt fun hh => swap ⟨hh, far⟩
    have c := fee_items_large hm (shrink_entries cnt low) far
    linarith only [pp, a, c]

end DissPart

namespace DissPart

def totalBill (s : ℕ) (t M : ℝ) :=
  65536 * M + 128 * M * (s:ℝ)^4 * Real.exp (-t) + 524288 * t * (s:ℝ)^3 * M

def allowance (s : ℕ) (δ M : ℝ) := δ * (s:ℝ)^4 * M / 32

/-- The parameters are chosen before the sets, number of levels or list length. -/
theorem choose_prices (δ : ℝ) (hd : 0 < δ) :
    ∃ (s : ℕ) (t : ℝ), 8 ≤ s ∧ 0 ≤ t ∧
      (∀ M : ℝ, 0 ≤ M → totalBill s t M ≤ allowance s δ M) ∧
      (∀ M : ℝ, 1 ≤ 16*M → 2 ≤ allowance s δ M) := by
  let t := 8192 / δ
  have ht : 0 < t := by unfold t; positivity
  have ht' : 8192 ≤ δ * Real.exp t := by
    have e : 8192 = δ * t := by unfold t; field_simp
    calc
      _ = _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) hd.le
  have ht'' : 8192 * Real.exp (-t) ≤ δ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact ht'
  obtain ⟨s, hs⟩ := exists_nat_gt (8 + 268435456 * (t + 1) / δ)
  have big : (8:ℝ) ≤ s :=
    (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 268435456 * (t + 1) / δ)).trans hs.le
  have h1 : (1:ℝ) ≤ (s:ℝ)^3 := one_le_pow₀ (by linarith)
  have h2 : 268435456 * (t + 1) ≤ (s:ℝ)*δ :=
    (div_le_iff₀ hd).mp (by linarith only [hs])
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (s:ℝ)^3)
  have h4 : 65536 + 524288 * t * (s:ℝ)^3 ≤ δ * (s:ℝ)^4 / 64 := by
    linarith only [h3, h1, mul_nonneg ht.le (by positivity : 0 ≤ (s:ℝ)^3)]
  have h5 : 1024 ≤ δ * (s:ℝ)^4 := by
    linarith only [h4, mul_nonneg ht.le (by positivity : 0 ≤ (s:ℝ)^3)]
  refine ⟨s, t, by exact_mod_cast big, ht.le, ?_, ?_⟩
  · intro M hm
    unfold totalBill allowance
    linarith only [mul_le_mul_of_nonneg_right h4 hm,
      mul_le_mul_of_nonneg_right ht'' (by positivity : 0 ≤ M * (s:ℝ)^4)]
  · intro M hm
    unfold allowance
    have pos : 0 ≤ M := by linarith
    linarith only [mul_le_mul_of_nonneg_right h5 pos, hm]

theorem room_in_bits {d b s : ℕ} {δ M : ℝ}
    (eb : b = s^4) (h : δ*M ≤ 8*(d:ℝ)) (hh : 2 ≤ allowance s δ M) :
    4 * Real.exp (allowance s δ M) ≤ ((2:ℝ)^b)^d := by
  apply exp_bound_of_bits _ hh
  rw [eb, Nat.cast_pow]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (s:ℝ)^4)]

end DissPart

/- What is recorded and what can be recovered. -/

namespace DissPart

abbrev Lv (k : ℕ) := Fin (k+1)

/-- A chosen list of equalities of subset sums. Each side is sorted by level. -/
structure Batch (k b : ℕ) where
  m : ℕ
  c : Fin m → Label b
  U : Fin m → Lv k → Finset ℕ
  W : Fin m → Lv k → Finset ℕ

variable {k b : ℕ}

def Batch.edge (P : Batch k b) (a : Fin P.m) (j : Lv k) : Finset ℕ := P.U a j ∪ P.W a j

def Batch.side (P : Batch k b) (a : Fin P.m) (j : Lv k) (σ : Bool) : Finset ℕ :=
  if σ then P.U a j else P.W a j

structure Valid (P : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ) : Prop where
  sub : ∀ a j, P.edge a j ⊆ S j
  disj : ∀ a j, Disjoint (P.U a j) (P.W a j)
  dominant : ∀ a j, (P.edge a j).card * 2 ^ h.val ≤ (P.edge a h).card * 2 ^ j.val
  residue : ∀ a j, (P.edge a j).Nonempty → j.val % b = h.val % b
  balanced : ∀ a, (∑ j, ∑ v ∈ P.U a j, v) = ∑ j, ∑ v ∈ P.W a j, v

theorem Valid.side_sub {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) (a : Fin P.m) (j : Lv k) (σ : Bool) : P.side a j σ ⊆ S j := by
  apply Subset.trans _ (H.sub a j)
  cases σ
  · exact subset_union_right
  · exact subset_union_left

/-- The mask is stored only at the distinguished level. Elsewhere we store
a label directly, which makes the secondary rows independent of the input bits. -/
def key (h j : Lv k) (x : ℕ → Label b) (v : ℕ) (r : Label b) :=
  if j = h then flipBits (x v) r else r

theorem key_inj (h j : Lv k) (x : ℕ → Label b) (v : ℕ) :
    Injective (key h j x v) := by
  intro r s eq
  by_cases hj : j = h
  · simp only [key, if_pos hj] at eq
    exact (unflip (x v) r).symm.trans ((congrArg (flipBits (x v)) eq).trans (unflip (x v) s))
  · simpa only [key, if_neg hj] using eq

abbrev Code (S : Lv k → Finset ℕ) (b : ℕ) :=
  (j : Lv k) → ↥(S j) → Bool → Label b → ℕ

def row (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (r : Label b) : ℕ :=
  (univ.filter fun a : Fin P.m => v ∈ P.side a j σ ∧ key h j x v (P.c a) = r).card

def encode (P : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ)
    (x : ℕ → Label b) : Code S b := fun j v => row P h x j v.val

def EqualRows (P Q : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ)
    (x y : ℕ → Label b) : Prop :=
  ∀ j, ∀ v ∈ S j, row P h x j v = row Q h y j v

theorem equal_rows {P Q : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    {x y : ℕ → Label b} (e : encode P h S x = encode Q h S y) : EqualRows P Q h S x y :=
  fun j v hv => congrFun (congrFun e j) ⟨v,hv⟩

def Batch.single (P : Batch k b) (h : Lv k) (v : ℕ) : Prop :=
  (univ.filter fun a : Fin P.m => v ∈ P.edge a h).card = 1

def Batch.singles (P : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ) : Finset ℕ :=
  (S h).filter (P.single h)

def Batch.volume (P : Batch k b) (j : Lv k) : ℝ :=
  ∑ a, ((P.edge a j).card : ℝ)

def Batch.errors (P : Batch k b) (h : Lv k) (x : ℕ → Label b) : ℝ :=
  ∑ a, ∑ v ∈ P.edge a h, ((univ.filter fun l : Fin b => x v l ≠ P.c a l).card : ℝ)

end DissPart

namespace DissPart

variable {k b : ℕ}

/-- Use a proposed common label to read a row back, one sign at a time. -/
def readCount (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (r : Label b) :=
  row P h x j v σ (key h j x v r)

theorem readCount_eq (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (r : Label b) :
    readCount P h x j v σ r =
      ∑ a : Fin P.m, if P.c a = r then if v ∈ P.side a j σ then 1 else 0 else 0 := by
  unfold readCount row
  rw [card_filter]
  apply sum_congr rfl
  intro a _
  simp only [(key_inj h j x v).eq_iff]
  by_cases he : P.c a = r <;> simp [he]

theorem read_level (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (j : Lv k) (σ : Bool) (r : Label b) :
    (∑ v ∈ S j, v * readCount P h x j v σ r) =
      ∑ a : Fin P.m, if P.c a = r then ∑ v ∈ P.side a j σ, v else 0 := by
  simp only [readCount_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ee : P.c a = r
  · have sub : (S j).filter (· ∈ P.side a j σ) = P.side a j σ := by
      ext v
      exact mem_filter.trans (and_iff_right_of_imp (fun hmem => H.side_sub a j σ hmem))
    simp only [if_pos ee, mul_ite, mul_one, mul_zero, ← sum_filter, sub]
  · simp [ee]

theorem read_balanced (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (r : Label b) :
    (∑ j, ∑ v ∈ S j, v * readCount P h x j v true r) =
    (∑ j, ∑ v ∈ S j, v * readCount P h x j v false r) := by
  simp only [read_level P h x H]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j a =>
    if P.c a = r then ∑ v ∈ P.side a j false, v else 0)]
  apply sum_congr rfl
  intro a _
  by_cases he : P.c a = r
  · simpa [he, Batch.side] using H.balanced a
  · simp [he]

theorem equal_cross {P Q : Batch k b} {h : Lv k} {x y : ℕ → Label b}
    {S : Lv k → Finset ℕ} (HP : Valid P h S) (HQ : Valid Q h S)
    (eq : EqualRows P Q h S x y) (D : Finset ℕ) (sub : D ⊆ S h)
    (out : ∀ v ∈ S h, v ∉ D → x v = y v) (r : Label b) :
    (∑ v ∈ D, v * (readCount P h x h v true r + readCount Q h y h v false r)) =
    (∑ v ∈ D, v * (readCount P h x h v false r + readCount Q h y h v true r)) := by
  let A (j : Lv k) (v : ℕ) := v * (readCount P h x j v true r + readCount Q h y j v false r)
  let B (j : Lv k) (v : ℕ) := v * (readCount P h x j v false r + readCount Q h y j v true r)
  have e : (∑ j, ∑ v ∈ S j, A j v) = ∑ j, ∑ v ∈ S j, B j v := by
    simp only [A, B, mul_add, sum_add_distrib]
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
    exact Nat.add_right_cancel e
  have rem : (∑ v ∈ S h \ D, A h v) = ∑ v ∈ S h \ D, B h v := by
    refine sum_congr rfl fun v hv => same h v (mem_sdiff.mp hv).1 ?_
    funext z
    simp only [key, out v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2]
  rw [← sum_sdiff sub (f := A h), ← sum_sdiff sub (f := B h), rem] at mid
  exact Nat.add_left_cancel mid

end DissPart

namespace DissPart

variable {k b : ℕ}

def Atomic (t : Bool → Label b → ℕ) : Prop :=
  ∃ (σ : Bool) (z : Label b), ∀ τ w, t τ w = if σ = τ ∧ z = w then 1 else 0

theorem single_atomic {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) {v : ℕ} (hv : P.single h v) (x : ℕ → Label b) :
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

end DissPart

namespace DissPart

/-- The result is also valid for the empty set, and does not presume
that every element carries a nonzero coefficient. -/
theorem diss_weights {D : Finset ℕ} (hd : Set.IsDissociated (D : Set ℕ))
    (a c : ℕ → ℕ) (ha : ∀ v ∈ D, a v ≤ 1) (hc : ∀ v ∈ D, c v ≤ 1)
    (eq : ∑ v ∈ D, v * a v = ∑ v ∈ D, v * c v) : ∀ v ∈ D, a v = c v := by
  have part (f : ℕ → ℕ) (hf : ∀ v ∈ D, f v ≤ 1) :
      ∑ v ∈ D, v * f v = ∑ v ∈ D.filter (fun v => f v = 1), v := by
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

end DissPart

namespace DissPart

variable {k b : ℕ}

theorem atomic_cross {t : Bool → Label b → ℕ} (ht : Atomic t) (a c : Label b) :
    t true a + t false c ≤ 1 ∧ t false a + t true c ≤ 1 := by
  obtain ⟨σ, z, e⟩ := ht
  simp only [e]
  cases σ <;> simp <;> split_ifs <;> decide

theorem atomic_identifies {t : Bool → Label b → ℕ} (ht : Atomic t)
    (u w : Label b) (h : ∀ r : Label b, t true (flipBits u r) + t false (flipBits w r) =
      t false (flipBits u r) + t true (flipBits w r)) : u = w := by
  obtain ⟨σ, z, e⟩ := ht
  let r := flipBits u z
  have he : flipBits u r = z := unflip u z
  have hh := h r
  by_contra hw
  have ne : z ≠ flipBits w r := fun h' => hw (flip_cancel u w r (he.trans h'))
  cases σ <;> simp [e, he, ne] at hh

/-- In a fixed fiber, the labels off D determine the remaining labels.
At a singleton the row is a unit vector, so the two crossed coefficients
belong to {0,1}. A repeated occurrence could invalidate that step. -/
theorem recover {P Q : Batch k b} {h : Lv k} {x y : ℕ → Label b}
    {S : Lv k → Finset ℕ} (HP : Valid P h S) (HQ : Valid Q h S)
    (eq : EqualRows P Q h S x y) (D : Finset ℕ) (sub : D ⊆ S h)
    (hd : Set.IsDissociated (D : Set ℕ)) (atD : ∀ v ∈ D, Atomic (row P h x h v))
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

end DissPart

/- Total cost, including repeated uses of the same vertex. -/

namespace DissPart

variable {k b : ℕ}

theorem row_eval (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (w : Label b → ℝ) :
    ∑ r, (row P h x j v σ r : ℝ) * w r =
    ∑ a : Fin P.m, if v ∈ P.side a j σ then w (key h j x v (P.c a)) else 0 := by
  unfold row
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases hv : v ∈ P.side a j σ
  · simp only [hv, true_and, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, if_true]
  · simp [hv]

theorem row_both (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (j : Lv k) (v : ℕ) (w : Label b → ℝ) :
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
    {S : Lv k → Finset ℕ} (H : Valid P h S) (j : Lv k) (w : Label b → ℝ) :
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

end DissPart

namespace DissPart

variable {k b : ℕ}

def start (h j : Lv k) (t : ℝ) (r : Label b) : ℝ :=
  if j = h then overhead (bitPrice t r) else startFee j.val h.val b

def price (h j : Lv k) (t : ℝ) (r : Label b) : ℝ :=
  if j = h then bitPrice t r else itemFee j.val h.val b

def billAt {S : Lv k → Finset ℕ} (h j : Lv k) (t : ℝ) (c : Code S b) :=
  ∑ v : ↥(S j), ∑ σ : Bool, ∑ r : Label b,
    (start h j t r + (c j v σ r : ℝ) * price h j t r)

def bill {S : Lv k → Finset ℕ} (h : Lv k) (t : ℝ) (c : Code S b) :=
  ∑ j, billAt h j t c

theorem kraft_bill (h : Lv k) (S : Lv k → Finset ℕ) (b : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : Kraft (bill (S := S) (b := b) h t) := by
  apply kraft_pi (fun j (c : ↥(S j) → Bool → Label b → ℕ) =>
    ∑ v, ∑ σ, ∑ r, (start h j t r + (c v σ r : ℝ) * price h j t r))
  intro j
  apply kraft_pi (fun (_ : ↥(S j)) (c : Bool → Label b → ℕ) =>
    ∑ σ, ∑ r, (start h j t r + (c σ r : ℝ) * price h j t r))
  intro _
  apply kraft_pi (fun (_ : Bool) (c : Label b → ℕ) =>
    ∑ r, (start h j t r + (c r : ℝ) * price h j t r))
  intro _
  apply kraft_pi (fun (r : Label b) (n : ℕ) => start h j t r + (n:ℝ) * price h j t r)
  intro r
  apply kraft_count
  by_cases eq : j = h
  · simp only [price, start, if_pos eq]
    exact exp_two_le_one (bitPrice_one ht r)
  · simp only [price, start, if_neg eq]
    exact kraft_fees _ _ _

theorem billAt_formula (P : Batch k b) (h j : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (t : ℝ) :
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
    {S : Lv k → Finset ℕ} (H : Valid P h S) (t : ℝ) (ne : j ≠ h) :
    billAt h j t (encode P h S x) =
    2 * ((S j).card : ℝ) * (2:ℝ)^b * startFee j.val h.val b +
    P.volume j * itemFee j.val h.val b := by
  rw [billAt_formula P h j x H t]
  simp only [start, price, if_neg ne, sum_const, card_univ, nsmul_eq_mul,
    Batch.volume, ← sum_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

end DissPart

namespace DissPart

variable {k b : ℕ}

theorem bill_primary (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (t : ℝ) :
    billAt h h t (encode P h S x) =
    2 * ((S h).card : ℝ) * (∑ r : Label b, overhead (bitPrice t r)) +
    (P.volume h * (1 + b * Real.exp (-t)) + P.errors h x * t) := by
  rw [billAt_formula P h h x H t]
  simp only [start, price, key, if_true, bitPrice_formula, sum_add_distrib, sum_const,
    nsmul_eq_mul, Batch.volume, Batch.errors, ← sum_mul]
  ring

theorem volume_bound {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) {M : ℝ} (hi : P.volume h ≤ 128 * M) (j : Lv k) :
    P.volume j * 2 ^ h.val ≤ 128 * M * 2 ^ j.val := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^j.val))
  unfold Batch.volume
  rw [sum_mul, sum_mul]
  exact sum_le_sum fun a _ => by exact_mod_cast H.dominant a j

theorem volume_residue {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) (j : Lv k) (pos : 0 < P.volume j) : j.val % b = h.val % b := by
  by_contra ne
  have e : P.volume j = 0 := by
    unfold Batch.volume
    apply sum_eq_zero
    intro a _
    have hh : P.edge a j = ∅ := not_nonempty_iff_eq_empty.mp fun ex => ne (H.residue a j ex)
    simp [hh]
  exact (lt_irrefl 0) (e ▸ pos)

theorem bill_main_le {s : ℕ} {P : Batch k (s ^ 4)} {h : Lv k}
    {S : Lv k → Finset ℕ} {x : ℕ → Label (s^4)} (H : Valid P h S)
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
    {S : Lv k → Finset ℕ} {x : ℕ → Label (s^4)} (H : Valid P h S)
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

end DissPart

/- Projection of each fiber and the bad set. -/

namespace DissPart

variable {k b : ℕ}

abbrev Words (T : Finset ℕ) (b : ℕ) := ↥T → Label b

structure Ticket (h : Lv k) (S : Lv k → Finset ℕ) (s : ℕ) (M : ℝ)
    (u : Words (S h) (s^4)) (P : Batch k (s^4)) (x : ℕ → Label (s^4)) : Prop where
  valid : Valid P h S
  equal : ∀ v : ↥(S h), x v.val = u v
  many : M ≤ 8 * ((P.singles h S).card : ℝ)
  few : P.volume h ≤ 128 * M
  close : P.errors h x ≤ 524288 * (s:ℝ)^3 * M

theorem projection_bound {S : Lv k → Finset ℕ} {h : Lv k}
    (P : Words (S h) b → Batch k b) (x : Words (S h) b → ℕ → Label b)
    (T : Finset (Words (S h) b)) (D : Finset ℕ) (sub : D ⊆ S h)
    (hd : Set.IsDissociated (D : Set ℕ))
    (hp : ∀ u ∈ T, Valid (P u) h S)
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
      Set.IsDissociated (D : Set ℕ))
    (space : 1 ≤ 16*M → 2 ≤ allowance s δ M)
    (P : Words (S h) (s^4) → Batch k (s^4)) (x : Words (S h) (s^4) → ℕ → Label (s^4))
    (B : Finset (Words (S h) (s^4))) (ok : ∀ u ∈ B, Ticket h S s M u (P u) (x u))
    (u : Words (S h) (s^4)) (hu : u ∈ B) :
    4 * Real.exp (allowance s δ M) *
      ((B.filter (fun y => encode (P y) h S (x y) = encode (P u) h S (x u))).card : ℝ) ≤
    (Fintype.card (Words (S h) (s^4)) : ℝ) := by
  let T := B.filter fun y => encode (P y) h S (x y) = encode (P u) h S (x u)
  have ot : ∀ z ∈ T, Ticket h S s M z (P z) (x z) :=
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

end DissPart

namespace DissPart

theorem forbid_tickets {k s : ℕ} (S : Lv k → Finset ℕ) (h : Lv k) {δ t M : ℝ}
    (hm : 0 < M) (hd : 0 < δ) (ht : 0 ≤ t)
    (size : ∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val)
    (extract : ∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      Set.IsDissociated (D : Set ℕ))
    (cap : totalBill s t M ≤ allowance s δ M) (space : 1 ≤ 16*M → 2 ≤ allowance s δ M) :
    ∃ bad : Finset (Words (S h) (s^4)),
      4 * bad.card ≤ Fintype.card (Words (S h) (s^4)) ∧
      ∀ u P x, Ticket h S s M u P x → u ∈ bad := by
  let B := (univ : Finset (Words (S h) (s^4))).filter fun u => ∃ P x, Ticket h S s M u P x
  refine ⟨B, ?_, fun u P x H => mem_filter.mpr ⟨mem_univ _, P, x, H⟩⟩
  have p : ∀ u ∈ B, ∃ P x, Ticket h S s M u P x := fun _ hu => (mem_filter.mp hu).2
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

theorem complete_count : OMA.R_Erdos774_erdos_774_R2.H2 := by
  intro δ hd
  obtain ⟨s, t, hs, ht, cap, space⟩ := choose_prices δ hd
  refine ⟨s, hs, ?_⟩
  intro b k R h S M hm size extract
  obtain ⟨bad, small, put⟩ := forbid_tickets S h hm hd ht size extract (cap M hm.le) (space M)
  refine ⟨bad, small, ?_⟩
  intro f m B c witness many few close
  choose U W props using fun a => (witness a).2
  let P : Batch k b := ⟨m, c, U, W⟩
  have e (a : Fin m) : B a = P.edge a h := (props a).1
  have valid : Valid P h S := by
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
  · simpa only [Batch.errors, e] using close

end DissPart

theorem OMA.solution : OMA.R_Erdos774_erdos_774_R2.H2 := DissPart.complete_count
