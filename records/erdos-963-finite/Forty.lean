import Balanced
import FortyCertificate

/-!
# The sharp integer interval for equal-size sums on eight entries

Translate the maximum to 199. The interval [160,199] is narrow enough
that for a set of size eight, equal sums must have the same cardinality.
We exclude a dissociated eight-set containing 199 by a kernel certificate.
An explicit free eight with diameter 40 proves sharpness.
-/

open Finset Function
namespace Balanced
namespace Forty
open Check
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

theorem translate {S : Finset ℤ} (h : Free S) (t : ℤ) :
    Free (S.image (fun z => z + t)) := by
  let f : ℤ → ℤ := fun z => z + t
  have inj : Injective f := fun _ _ e => add_right_cancel e
  intro P p Q q c eq
  obtain ⟨U, u, rfl⟩ := subset_image_iff.mp (show P ⊆ S.image f from p)
  obtain ⟨V, v, rfl⟩ := subset_image_iff.mp (show Q ⊆ S.image f from q)
  rw [card_image_of_injective _ inj, card_image_of_injective _ inj] at c
  rw [sum_image inj.injOn, sum_image inj.injOn] at eq
  simp only [f, sum_add_distrib, sum_const, c] at eq
  exact congrArg (fun W : Finset ℤ => W.image f) (h U u V v c (add_right_cancel eq))

private theorem interval_bounds (A : Finset ℤ) (h : A ⊆ Icc 160 199) :
    160 * (A.card : ℤ) ≤ (∑ z ∈ A, z) ∧ (∑ z ∈ A, z) ≤ 199 * (A.card : ℤ) := by
  have lo : (∑ _z ∈ A, (160 : ℤ)) ≤ ∑ z ∈ A, z :=
    sum_le_sum (fun z m => (mem_Icc.mp (h m)).1)
  have hi : (∑ z ∈ A, z) ≤ ∑ _z ∈ A, (199 : ℤ) :=
    sum_le_sum (fun z m => (mem_Icc.mp (h m)).2)
  simp only [sum_const, nsmul_eq_mul] at lo hi
  omega

private theorem ordinary {S : Finset ℤ} (h : S ⊆ Icc 160 199)
    (c : S.card = 8) (t : Free S) : AddDissociated (S : Set ℤ) := by
  intro P p Q q e
  change (∑ z ∈ P, z) = ∑ z ∈ Q, z at e
  change P ⊆ S at p
  change Q ⊆ S at q
  apply t P p Q q _ e
  have cp := card_le_card p
  have cq := card_le_card q
  have b := interval_bounds P (p.trans h)
  have d := interval_bounds Q (q.trans h)
  have x := interval_bounds (S \ P) (sdiff_subset.trans h)
  have y := interval_bounds (S \ Q) (sdiff_subset.trans h)
  have g : (∑ z ∈ S \ P, z) = ∑ z ∈ S \ Q, z := by
    rw [sum_sdiff_eq_sub p, sum_sdiff_eq_sub q, e]
  rw [card_sdiff_of_subset p] at x
  rw [card_sdiff_of_subset q] at y
  omega

private def mask : ℕ := 803469022128033636133650143252377616428385213871740485107712
private theorem bits : ∀ z ∈ Icc (160 : ℤ) 198, mask.testBit z.toNat = true := by
  decide +kernel

private theorem at_top (D : Finset ℤ) (h : D ⊆ Icc 160 199) (c : D.card = 8)
    (m : 199 ∈ D) : ¬ Free D := by
  intro t
  have d := ordinary h c t
  have p : Tracks D D (1 <<< 1024) := by
    intro i hi
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    exact ⟨∅,∅,empty_subset _,empty_subset _,by simp⟩
  have r := track_step (x := 199) p (Subset.refl _) m
  have b : Covers (D.erase 199) mask := by
    intro z hz
    obtain ⟨ne, a⟩ := mem_erase.mp hz
    have y := mem_Icc.mp (h a)
    exact ⟨z.toNat, by omega, bits z (mem_Icc.mpr (by omega))⟩
  have k := forty_certificate
  rw [scan_eq] at k
  have e := search_sound d 39 7 mask _ k (D.erase 199) (erase_subset _ _) r b
  rw [card_erase_of_mem m] at e
  omega

theorem narrow (D : Finset ℤ) (c : D.card = 8) (a : ℤ)
    (h : D ⊆ Icc a (a+39)) : ¬ Free D := by
  intro t
  have ne : D.Nonempty := card_pos.mp (by omega)
  let m := D.max' ne
  let f : ℤ → ℤ := fun z => z + (199 - m)
  have inj : Injective f := fun _ _ e => add_right_cancel e
  have hm : m ∈ D := max'_mem D ne
  have bound := mem_Icc.mp (h hm)
  have top : 199 ∈ D.image f := mem_image.mpr ⟨m,hm,by dsimp [f]; omega⟩
  have sub : D.image f ⊆ Icc (160 : ℤ) 199 := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have b := mem_Icc.mp (h hz)
    have upper : z ≤ m := le_max' D z hz
    apply mem_Icc.mpr
    dsimp [f]
    omega
  apply at_top _ sub ((card_image_of_injective _ inj).trans c) top
  exact translate t _

theorem lower : ∃ A : Finset ℤ, A.card = 40 ∧
    ∀ S ⊆ A, S.card = 8 → ¬ Free S := by
  refine ⟨Icc 0 39, by decide +kernel, ?_⟩
  intro S h c
  exact narrow S c 0 h

private def row : List ℕ → Finset ℤ
  | [] => ∅
  | x :: xs => insert (x : ℤ) (row xs)

private def sums : List ℕ → ℕ
  | [] => 1
  | x :: xs => sums xs ||| (sums xs <<< x)

private def separate : List ℕ → Bool
  | [] => true
  | x :: xs => (sums xs &&& (sums xs <<< x) == 0) && separate xs

private theorem represents (xs : List ℕ) (S : Finset ℤ) (h : S ⊆ row xs) :
    ∃ n : ℕ, (∑ z ∈ S, z) = (n : ℤ) ∧ (sums xs).testBit n = true := by
  induction xs generalizing S with
  | nil =>
    have e : S = ∅ := subset_empty.mp h
    subst S
    exact ⟨0, by simp, by decide⟩
  | cons x xs ih =>
    rw [row] at h
    by_cases m : (x : ℤ) ∈ S
    · have sub : S.erase (x : ℤ) ⊆ row xs := by
        intro a ha
        exact (mem_insert.mp (h (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
      obtain ⟨n,e,r⟩ := ih _ sub
      refine ⟨n+x,?_,?_⟩
      · rw [← sum_erase_add _ _ m,e]
        simp
      · simp [sums,Nat.testBit_or,Nat.testBit_shiftLeft,r]
    · have sub : S ⊆ row xs := by
        intro a ha
        exact (mem_insert.mp (h ha)).resolve_left (fun e => m (e ▸ ha))
      obtain ⟨n,e,r⟩ := ih _ sub
      exact ⟨n,e,by simp [sums,Nat.testBit_or,r]⟩

private theorem different (xs : List ℕ) (x : ℕ) (zero : sums xs &&& (sums xs <<< x) = 0)
    (P Q : Finset ℤ) (p : P ⊆ row xs) (q : Q ⊆ row xs) :
    (∑ z ∈ P, z) ≠ (∑ z ∈ Q, z) + x := by
  obtain ⟨m,a,b⟩ := represents xs P p
  obtain ⟨n,c,d⟩ := represents xs Q q
  intro eq
  have e : m = n+x := by omega
  subst m
  have z := congrArg (fun u : ℕ => u.testBit (n+x)) zero
  simp [Nat.testBit_and,Nat.testBit_shiftLeft,b,d] at z

private theorem independent (xs : List ℕ) (h : separate xs = true) :
    AddDissociated (row xs : Set ℤ) := by
  induction xs with
  | nil =>
    intro P p Q q _
    have a : P = ∅ := subset_empty.mp p
    have b : Q = ∅ := subset_empty.mp q
    exact a.trans b.symm
  | cons x xs ih =>
    rw [separate, Bool.and_eq_true, beq_iff_eq] at h
    intro P p Q q eq
    change P ⊆ row (x :: xs) at p
    change Q ⊆ row (x :: xs) at q
    rw [row] at p q
    change (∑ z ∈ P, z) = ∑ z ∈ Q, z at eq
    have del : ∀ S : Finset ℤ, S ⊆ insert (x : ℤ) (row xs) → S.erase (x : ℤ) ⊆ row xs := by
      intro S b y m
      exact (mem_insert.mp (b (mem_of_mem_erase m))).resolve_left (mem_erase.mp m).1
    have keep : ∀ S : Finset ℤ, S ⊆ insert (x : ℤ) (row xs) → (x : ℤ) ∉ S → S ⊆ row xs := by
      intro S b m y n
      exact (mem_insert.mp (b n)).resolve_left (fun e => m (e ▸ n))
    by_cases a : (x : ℤ) ∈ P <;> by_cases b : (x : ℤ) ∈ Q
    · rw [← sum_erase_add _ _ a, ← sum_erase_add _ _ b] at eq
      have e := ih h.2 (x₁ := P.erase (x : ℤ)) (x₂ := Q.erase (x : ℤ))
        (del P p) (del Q q) (add_right_cancel eq)
      exact (insert_erase a).symm.trans ((congrArg (insert (x : ℤ)) e).trans (insert_erase b))
    · rw [← sum_erase_add _ _ a] at eq
      exact (different xs x h.1 Q _ (keep Q q b) (del P p) eq.symm).elim
    · rw [← sum_erase_add _ _ b] at eq
      exact (different xs x h.1 P _ (keep P p a) (del Q q) eq).elim
    · exact ih h.2 (x₁ := P) (x₂ := Q) (keep P p a) (keep Q q b) eq

/-- The subset 0, 1, 2, 10, 19, 34, 37, 40, translated by 160. -/
theorem upper : ∃ S : Finset ℤ, S ⊆ Icc 0 40 ∧ S.card = 8 ∧ Free S := by
  let xs := [160,161,162,170,179,194,197,200]
  have d : Free (row xs) := of_dissociated (independent xs (by decide +kernel))
  refine ⟨(row xs).image (fun z => z + (-160)), ?_, ?_, translate d _⟩
  · decide +kernel
  · decide +kernel

#print axioms narrow
#print axioms lower
#print axioms upper
end Forty
end Balanced
