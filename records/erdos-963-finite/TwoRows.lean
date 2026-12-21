import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! The two-row exclusion for the four residue classes in Erdős problem 963. -/

namespace TwoRows
open Finset

def total (Q : Finset ℤ) := ∑ x ∈ Q, x

def fours (Q : Finset ℤ) := Q.image (fun x => total Q - x)

def threes (Q : Finset ℤ) :=
  (Q ×ˢ Q).image (fun p => total Q - p.1 - p.2)

def Own (r g : ℤ) (Q : Finset ℤ) : Prop :=
  ∀ x ∈ Q, ∃ k : ℤ, x = r + 2*g*k

def Other (r g : ℤ) (V : Finset ℤ) : Prop :=
  ∀ x ∈ V, ∃ k : ℤ, x = r + g + 2*g*k

/-- The two alternatives z ∈ D₄(Q ∪ {t}) or w = total Q + t,
expanded according to the coefficient of t. -/
def Allowed (Q : Finset ℤ) (t z w : ℤ) : Prop :=
  z ∈ fours Q ∨ z - t ∈ threes Q ∨ t = total Q - z ∨ t = w - total Q

private theorem residue {r g : ℤ} {Q : Finset ℤ} (h : Own r g Q) :
    ∃ k : ℤ, total Q = Q.card * r + 2*g*k := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨0,by simp [total]⟩
  | @insert x Q m ih =>
    obtain ⟨a,e⟩ := h x (mem_insert_self ..)
    obtain ⟨b,f⟩ := ih (fun y u => h y (mem_insert_of_mem u))
    refine ⟨a+b,?_⟩
    rw [show total (insert x Q) = x + total Q from sum_insert m,card_insert_of_notMem m,e,f]
    push_cast
    ring

private theorem separated {r g z t : ℤ} (ng : g ≠ 0) {Q R : Finset ℤ}
    (q : Own r g Q) (u : Own r g R) (l : Q.card = 5) (m : R.card = 5)
    (o : ∃ k : ℤ, t = r + g + 2*g*k) (p : z ∈ fours Q) (a : z-t ∈ threes R) : False := by
  obtain ⟨x,xm,xe⟩ := mem_image.mp p
  obtain ⟨⟨y,w⟩,ym,ye⟩ := mem_image.mp a
  change total Q - x = z at xe
  change total R - y - w = z - t at ye
  obtain ⟨b,c⟩ := mem_product.mp ym
  obtain ⟨i,hi⟩ := q x xm
  obtain ⟨j,hj⟩ := u y b
  obtain ⟨k,hk⟩ := u w c
  obtain ⟨f,hf⟩ := o
  obtain ⟨s,hs⟩ := residue q
  obtain ⟨v,hv⟩ := residue u
  rw [l] at hs
  rw [m] at hv
  have eq : g * (2*(s-i-f-v+j+k)-1) = 0 := by
    calc
      _ = (total Q - x - t) - (total R - y - w) := by
        rw [hs,hv,hi,hj,hk,hf]
        ring
      _ = 0 := by rw [xe,ye,sub_self]
  have h := (mul_eq_zero.mp eq).resolve_left ng
  omega

/-- Two free fives with disjoint four-sum lists and a small degree-three
intersection rule out a large opposite parity side. No exchange is needed. -/
theorem pair_bound {r g z w : ℤ} (ng : g ≠ 0) {Q R V : Finset ℤ}
    (q : Own r g Q) (u : Own r g R) (l : Q.card = 5) (m : R.card = 5)
    (o : Other r g V) (dis : Disjoint (fours Q) (fours R))
    (cover : ∀ t ∈ V, Allowed Q t z w ∧ Allowed R t z w) :
    V.card ≤ (threes Q ∩ threes R).card + 4 := by
  let X := threes Q ∩ threes R
  let Y : Finset ℤ := {total Q - z, w - total Q, total R - z, w - total R}
  have sub : V ⊆ X.image (fun c => z-c) ∪ Y := by
    intro t ht
    obtain ⟨a,b⟩ := cover t ht
    by_cases e : t ∈ Y
    · exact mem_union_right _ e
    simp only [Y, mem_insert, mem_singleton] at e
    have d : z ∈ fours Q ∨ z-t ∈ threes Q := by
      rcases a with h|h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (e (Or.inl h)).elim
      · exact (e (Or.inr (Or.inl h))).elim
    have j : z ∈ fours R ∨ z-t ∈ threes R := by
      rcases b with h|h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (e (Or.inr (Or.inr (Or.inl h)))).elim
      · exact (e (Or.inr (Or.inr (Or.inr h)))).elim
    rcases d with h|h <;> rcases j with k|k
    · exact (disjoint_left.mp dis h k).elim
    · exact (separated ng q u l m (o t ht) h k).elim
    · exact (separated ng u q m l (o t ht) k h).elim
    · exact mem_union_left _ (mem_image.mpr ⟨z-t,mem_inter.mpr ⟨h,k⟩,by omega⟩)
  have s : Y.card ≤ 4 := by
    have h1 := card_insert_le (total Q - z) ({w - total Q,total R - z,w - total R} : Finset ℤ)
    have h2 := card_insert_le (w - total Q) ({total R - z,w - total R} : Finset ℤ)
    have h3 := card_insert_le (total R - z) ({w - total R} : Finset ℤ)
    rw [card_singleton] at h3
    dsimp [Y]
    omega
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le s))

theorem exclude {r g z w : ℤ} (ng : g ≠ 0) {Q R V : Finset ℤ}
    (q : Own r g Q) (u : Own r g R) (l : Q.card = 5) (m : R.card = 5)
    (o : Other r g V) (dis : Disjoint (fours Q) (fours R))
    (small : (V.card ≥ 9 ∧ (threes Q ∩ threes R).card ≤ 4) ∨
      (V.card ≥ 6 ∧ (threes Q ∩ threes R).card ≤ 1)) :
    ¬ ∀ t ∈ V, Allowed Q t z w ∧ Allowed R t z w := by
  intro cover
  have := pair_bound ng q u l m o dis cover
  omega

#print axioms pair_bound
#print axioms exclude
end TwoRows
