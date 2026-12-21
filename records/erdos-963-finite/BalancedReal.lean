import Forty
/- A self-contained passage from finite sets of reals to integers.
Round two simultaneous dilations in the same thirds of all fractional parts,
including the fractional parts of subset sums. -/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
namespace Small963

noncomputable def third (x : ℝ) : Fin 3 :=
  ⟨⌊3 * (x - ⌊x⌋)⌋.toNat, by
    have h : ⌊3 * (x - ⌊x⌋)⌋ < 3 := Int.floor_lt.mpr (by
      norm_num
      exact Int.fract_lt_one x)
    omega⟩

private theorem third_bounds (x : ℝ) :
    (third x).val ≤ 3 * (x - ⌊x⌋) ∧ 3 * (x - ⌊x⌋) < (third x).val + 1 := by
  let v : ℝ := 3 * (x - ⌊x⌋)
  have n : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr (by unfold v; linarith [Int.floor_le x])
  have e : ((third x).val : ℝ) = (⌊v⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg n
  rw [e]
  exact ⟨Int.floor_le v, Int.lt_floor_add_one v⟩

/-- Choose a scale large enough to separate all distinct points of S. -/
private theorem gap (S : Finset ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → 1 ≤ M * (y - x) := by
  classical
  let T := (S ×ˢ S).image (fun p : ℝ × ℝ => 1 / (p.2 - p.1))
  let b := (insert 1 T).max' (insert_nonempty _ _)
  have hb : ∀ {x}, x ∈ T → x ≤ b := fun {x} hx => le_max' _ _ (mem_insert_of_mem hx)
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx y hy h
  apply (div_le_iff₀ (sub_pos.mpr h)).mp
  exact le_trans (hb (show 1 / (y - x) ∈ T from
    mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩)) (le_max_right _ _)

theorem local_integer_map (S : Finset ℝ) :
    ∃ f : ℝ → ℤ, (∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y) ∧
      ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → f (x + y) = f x + f y := by
  classical
  obtain ⟨M, mp, g⟩ := gap S
  let n := 3 ^ S.card
  let code : Fin (n + 1) → (↥S → Fin 3) := fun i x => third (i.val * M * x.val)
  obtain ⟨u, v, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp [n])
  have ord : ∃ i j : Fin (n+1), j < i ∧ code i = code j := by
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨v, u, l, eq.symm⟩
    · exact ⟨u, v, l, eq⟩
  obtain ⟨i, j, ji, same⟩ := ord
  let t := i.val * M - j.val * M
  let f := fun x : ℝ => ⌊i.val * M * x⌋ - ⌊j.val * M * x⌋
  have e (x : ℝ) (hx : x ∈ S) : -1 < 3 * (t * x - f x) ∧ 3 * (t * x - f x) < 1 := by
    have h : third (i.val * M * x) = third (j.val * M * x) := congrFun same ⟨x, hx⟩
    have hi := third_bounds (i.val * M * x)
    have hj := third_bounds (j.val * M * x)
    rw [h] at hi
    unfold f t
    rw [Int.cast_sub]
    constructor <;> linarith
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy h
    have val : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from ji)
    have mb : M ≤ t := by
      unfold t
      linarith [mul_le_mul_of_nonneg_right val mp.le]
    have lb := (g x hx y hy h).trans (mul_le_mul_of_nonneg_right mb (sub_pos.mpr h).le)
    have le : (f x : ℝ) < f y := by linarith [(e x hx).1, (e y hy).2]
    exact_mod_cast le
  · intro x hx y hy hxy
    have xi := e x hx
    have yi := e y hy
    have si := e _ hxy
    have a : (f (x+y) : ℝ) < f x + f y + 1 := by linarith
    have b : (f x : ℝ) + f y < f (x+y) + 1 := by linarith
    have aa : f (x+y) < f x + f y + 1 := by exact_mod_cast a
    have bb : f x + f y < f (x+y) + 1 := by exact_mod_cast b
    omega

end Small963
#print axioms Small963.local_integer_map

/-! Transfer for all finite cardinalities, and a formulation using the middle layer. -/
namespace Balanced
open Small963

def FreeReal (A : Finset ℝ) : Prop :=
  ∀ P ⊆ A, ∀ Q ⊆ A, P.card = Q.card → (∑ x ∈ P, x) = (∑ x ∈ Q, x) → P = Q

/-- For eight entries this asks for distinctness of the 70 four-term sums. -/
def Layer (A : Finset ℝ) (k : ℕ) : Prop :=
  ∀ P ⊆ A, ∀ Q ⊆ A, P.card = k → Q.card = k →
    (∑ x ∈ P, x) = (∑ x ∈ Q, x) → P = Q

theorem middle {A : Finset ℝ} {k : ℕ} (size : A.card / 2 = k) :
    Layer A k ↔ FreeReal A := by
  classical
  refine ⟨fun h => ?_, fun h P p Q q a b => h P p Q q (a.trans b.symm)⟩
  have small (P : Finset ℝ) (p : P ⊆ A) (Q : Finset ℝ) (q : Q ⊆ A)
      (c : P.card = Q.card) (l : P.card ≤ k)
      (e : (∑ x ∈ P, x) = ∑ x ∈ Q, x) : P = Q := by
    have space : k - P.card ≤ (A \ (P ∪ Q)).card := by
      rw [card_sdiff_of_subset (union_subset p q)]
      have := card_union_le P Q
      omega
    obtain ⟨R, r, rc⟩ := exists_subset_card_eq space
    have rA : R ⊆ A := r.trans sdiff_subset
    have a : Disjoint P R := disjoint_left.mpr fun _ u v =>
      (mem_sdiff.mp (r v)).2 (mem_union.mpr (Or.inl u))
    have b : Disjoint Q R := disjoint_left.mpr fun _ u v =>
      (mem_sdiff.mp (r v)).2 (mem_union.mpr (Or.inr u))
    have u := h (P ∪ R) (union_subset p rA) (Q ∪ R) (union_subset q rA)
      (by rw [card_union_of_disjoint a]; omega)
      (by rw [card_union_of_disjoint b]; omega)
      (by rw [sum_union a, sum_union b, e])
    rw [← union_sdiff_cancel_right a, u, union_sdiff_cancel_right b]
  intro P p Q q c e
  by_cases l : P.card ≤ k
  · exact small P p Q q c l e
  · have y := small (A \ P) sdiff_subset (A \ Q) sdiff_subset
      (by rw [card_sdiff_of_subset p, card_sdiff_of_subset q, c])
      (by rw [card_sdiff_of_subset p]; omega)
      (by rw [sum_sdiff_eq_sub p, sum_sdiff_eq_sub q, e])
    rw [← Finset.sdiff_sdiff_eq_self p, y, Finset.sdiff_sdiff_eq_self q]

/-- No sign or ordering assumption on the initial set is needed. -/
theorem realize (A : Finset ℝ) :
    ∃ B : Finset ℤ, B.card = A.card ∧
      ∀ E ⊆ B, Free E → ∃ D ⊆ A, D.card = E.card ∧ FreeReal D := by
  classical
  let S := A.powerset.image (fun D => ∑ x ∈ D, x)
  have sm (D : Finset ℝ) (d : D ⊆ A) : ∑ x ∈ D, x ∈ S := by
    exact mem_image.mpr ⟨D, mem_powerset.mpr d, rfl⟩
  have zero : (0 : ℝ) ∈ S := by simpa using sm ∅ (empty_subset _)
  have sub : A ⊆ S := fun x hx => by simpa using sm {x} (singleton_subset_iff.mpr hx)
  obtain ⟨f, lt, add⟩ := local_integer_map S
  have z : f 0 = 0 := by
    have := add 0 zero 0 zero (by simpa using zero)
    rw [add_zero] at this
    omega
  have mono : StrictMonoOn f (A : Set ℝ) :=
    fun _ hx _ hy h => lt _ (sub hx) _ (sub hy) h
  have trans (D : Finset ℝ) (d : D ⊆ A) :
      (∑ y ∈ D.image f, y) = f (∑ x ∈ D, x) := by
    rw [sum_image (mono.injOn.mono (show (D : Set ℝ) ⊆ A from d))]
    induction D using Finset.induction_on with
    | empty => simp [z]
    | @insert x D h ih =>
      obtain ⟨mem, ds⟩ := insert_subset_iff.mp d
      have sx := sm _ d
      rw [sum_insert h] at sx
      rw [sum_insert h, sum_insert h, ih ds, add x (sub mem) _ (sm D ds) sx]
  refine ⟨A.image f, card_image_of_injOn mono.injOn, ?_⟩
  intro E he dis
  obtain ⟨D, d, rfl⟩ := subset_image_iff.mp he
  have inj := mono.injOn.mono (show (D : Set ℝ) ⊆ A from d)
  refine ⟨D, d, (card_image_of_injOn inj).symm, ?_⟩
  intro P p N n c eq
  have ep : P.image f = N.image f := by
    refine dis _ (image_subset_image p) _ (image_subset_image n) ?_ ?_
    · rw [card_image_of_injOn (inj.mono (show (P : Set ℝ) ⊆ D from p)),
        card_image_of_injOn (inj.mono (show (N : Set ℝ) ⊆ D from n)), c]
    · rw [trans P (p.trans d), trans N (n.trans d)]
      exact congrArg f eq
  exact Subset.antisymm ((image_subset_image_iff_of_injOn inj p n).mp ep.subset)
    ((image_subset_image_iff_of_injOn inj n p).mp ep.symm.subset)

theorem reflect_cast (A : Finset ℤ) (E : Finset ℝ) (he : E ⊆ A.image (Int.cast : ℤ → ℝ))
    (dis : FreeReal E) : ∃ D ⊆ A, D.card = E.card ∧ Free D := by
  classical
  obtain ⟨D, d, rfl⟩ := subset_image_iff.mp he
  have inj : Function.Injective (Int.cast : ℤ → ℝ) := Int.cast_injective
  refine ⟨D, d, (card_image_of_injective _ inj).symm, ?_⟩
  intro P p N n c eq
  have ep : P.image (Int.cast : ℤ → ℝ) = N.image (Int.cast : ℤ → ℝ) := by
    refine dis _ (image_subset_image p) _ (image_subset_image n) ?_ ?_
    · rw [card_image_of_injective _ inj, card_image_of_injective _ inj, c]
    · rw [sum_image inj.injOn, sum_image inj.injOn]
      simpa only [Int.cast_sum] using congrArg (Int.cast : ℤ → ℝ) eq
  exact image_injective inj ep

def RealForces (n k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = n → ∃ S ⊆ A, S.card = k ∧ Layer S (k / 2)

def IntForces (n k : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = n → ∃ S ⊆ A, S.card = k ∧ Free S

/-- In particular, at n=41 and k=8 only the integer enumeration remains. -/
theorem real_iff_integer (n k : ℕ) : RealForces n k ↔ IntForces n k := by
  classical
  constructor
  · intro r A a
    have inj : Function.Injective (Int.cast : ℤ → ℝ) := Int.cast_injective
    obtain ⟨S, s, c, h⟩ := r (A.image (Int.cast : ℤ → ℝ))
      ((card_image_of_injective _ inj).trans a)
    obtain ⟨D, d, b, f⟩ := reflect_cast A S s ((middle (A := S) (k := k / 2) (by rw [c])).mp h)
    exact ⟨D, d, b.trans c, f⟩
  · intro z A a
    obtain ⟨B, b, lift⟩ := realize A
    obtain ⟨S, s, c, h⟩ := z B (b.trans a)
    obtain ⟨D, d, e, f⟩ := lift S s h
    exact ⟨D, d, e.trans c, (middle (A := D) (k := k / 2) (by rw [e, c])).mpr f⟩

theorem real_lower : ¬ RealForces 40 8 := by
  intro h
  obtain ⟨A, a, obs⟩ := Forty.lower
  obtain ⟨S, s, c, f⟩ := (real_iff_integer 40 8).mp h A a
  exact obs S s c f

theorem real_lower_seven : ¬ RealForces 22 7 := by
  intro h
  obtain ⟨A, _, a, obs⟩ := sharp
  obtain ⟨S, s, c, f⟩ := (real_iff_integer 22 7).mp h A a
  exact obs S s c f

#print axioms real_lower_seven
#print axioms middle
#print axioms real_iff_integer
#print axioms real_lower
end Balanced
