import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Common degree-three values in the parity split for Erdős 963.
The input bounds on the lists are checked by a separate enumeration. -/
namespace Degree
open Finset
open scoped Pointwise

structure Row where
  A : Finset ℤ
  B : Finset ℤ

/-- A value must occur in one of the two degree-two lists whenever the
degree-four lists are disjoint. -/
def test (R : Set Row) (s : ℤ) : Prop :=
  ∀ q ∈ R, ∀ r ∈ R, Disjoint q.B r.B → s ∈ q.A ∪ r.A

theorem count (K I J W : Finset ℤ) (R : Set Row) (nw : W.Nonempty)
    (incl : ∀ s, test R s → s ∈ J)
    (cover : ∀ n ∈ K, n ∈ I ∨ ∀ t ∈ W, ∀ q ∈ R, n - t ∈ q.A ∨ n + t ∈ q.B) :
    K.card ≤ I.card + (J.card + 1 - W.card) := by
  have sub : (K \ I) + (-W) ⊆ J := by
    intro x hx
    obtain ⟨n,hn,m,hm,rfl⟩ := mem_add.mp hx
    obtain ⟨hn,hi⟩ := mem_sdiff.mp hn
    obtain ⟨u,hu,eu⟩ := mem_neg.mp hm
    have hw : -m ∈ W := by simpa only [← eu, neg_neg] using hu
    have e := (cover n hn).resolve_left hi (-m) hw
    simp only [sub_neg_eq_add] at e
    refine incl _ ?_
    intro q hq r hr h
    rcases e q hq with u | u
    · exact mem_union_left _ u
    rcases e r hr with v | v
    · exact mem_union_right _ v
    · exact (disjoint_left.mp h u v).elim
  have k := card_le_card (show K ⊆ I ∪ (K \ I) by
    intro x hx
    by_cases m : x ∈ I
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,m⟩))
  have a := k.trans (card_union_le _ _)
  by_cases p : (K \ I).Nonempty
  · have b := (cauchy_davenport_add_of_linearOrder_isCancelAdd p
        (show (-W).Nonempty from nw.neg)).trans (card_le_card sub)
    rw [card_neg] at b
    omega
  · rw [not_nonempty_iff_eq_empty.mp p,card_empty] at a
    omega

/-- Consequences of the joint list bounds for increasing sizes of the larger side. -/
def Bound (f i j : ℕ) : Prop :=
  (f = 8 ∧ i ≤ 9) ∨
  (f = 9 ∧ i ≤ 5 ∧ j ≤ 19) ∨
  (f = 10 ∧ i ≤ 4 ∧ i + j ≤ 13) ∨
  (f = 11 ∧ i = 0 ∧ j ≤ 11) ∨
  (f = 12 ∧ i = 0 ∧ j ≤ 7) ∨
  (f = 13 ∧ i = 0 ∧ j ≤ 3)

def Reverse (w i k : ℕ) : Prop :=
  (w = 8 → k ≤ i+9) ∧ (w = 9 → k ≤ i+5) ∧
  (w = 10 → k ≤ i+4) ∧ (11 ≤ w → k ≤ i)

set_option maxHeartbeats 2000000 in
theorem table {f w i j k : ℕ} (o : w ≤ f) (b : Bound f i j) (r : Reverse w i k)
    (c : 9 ≤ f → k ≤ i + (j+1-w)) :
    (f+w=16 → k≤18) ∧ (f+w=17 → k≤14) ∧ (f+w=18 → k≤10) ∧
    (f+w=19 → k≤5) ∧ (f+w=20 → k≤4) ∧ (f+w=21 → k≤2) ∧ (f+w=22 → k=0) := by
  unfold Reverse at r
  rcases b with h|h|h|h|h|h <;> omega

theorem residue {a b c d : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (orient : b = 1 ∨ (b = 0 ∧ c = 1))
    (hd : -6 ≤ d ∧ d ≤ 6) (e : (d+17*a-3*b+25*c)%32=0) :
    (a=0 ∧ b=1 ∧ c=0 ∧ d=3) ∨ (a=0 ∧ b=1 ∧ c= -1 ∧ d= -4) ∨
    (a= -1 ∧ b=1 ∧ c=1 ∧ d= -5) := by
  have z : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  have y : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have x : b = 0 ∨ b = 1 := by omega
  rcases z with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> rcases x with rfl|rfl <;> omega

#print axioms count
#print axioms table
#print axioms residue
end Degree
