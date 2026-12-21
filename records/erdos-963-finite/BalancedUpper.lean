import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval

/-!
# Seven elements with distinct sums for subsets of each given size

We use the integer interval [256,281]. The offset makes arbitrary and
equal-size subset-sum collisions equivalent for sets of seven. The shift
cancels in any comparison of equal-size subsets.
-/

open Finset
namespace Balanced
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def Free (A : Finset ℤ) : Prop :=
  ∀ P ⊆ A, ∀ Q ⊆ A, P.card = Q.card → (∑ z ∈ P, z) = (∑ z ∈ Q, z) → P = Q

def Obstruction (A : Finset ℤ) : Prop :=
  ∀ S ⊆ A, S.card = 7 → ¬ Free S

theorem of_dissociated {S : Finset ℤ} (d : AddDissociated (S : Set ℤ)) : Free S := by
  intro P p Q q _ e
  exact d (show (P : Set ℤ) ⊆ S from p) (show (Q : Set ℤ) ⊆ S from q) e

private theorem bounds {A S : Finset ℤ} (h : A ⊆ Icc 256 281) (k : A.card = 7)
    (s : S ⊆ A) : 256 * (S.card : ℤ) ≤ (∑ z ∈ S, z) ∧
      (∑ z ∈ S, z) ≤ 256 * (S.card : ℤ) + 175 := by
  have lo : (∑ _z ∈ S, (256 : ℤ)) ≤ ∑ z ∈ S, z :=
    sum_le_sum (fun z m => (mem_Icc.mp (h (s m))).1)
  have hi : (∑ z ∈ S, z) ≤ ∑ _z ∈ S, (281 : ℤ) :=
    sum_le_sum (fun z m => (mem_Icc.mp (h (s m))).2)
  simp only [sum_const, nsmul_eq_mul] at lo hi
  have := card_le_card s
  omega

theorem to_dissociated {S : Finset ℤ} (h : S ⊆ Icc 256 281) (k : S.card = 7) (f : Free S) :
    AddDissociated (S : Set ℤ) := by
  intro P p Q q e
  change (∑ z ∈ P, z) = (∑ z ∈ Q, z) at e
  apply f P p Q q _ e
  have b := bounds h k (show P ⊆ S from p)
  have c := bounds h k (show Q ⊆ S from q)
  omega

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

private def valid (A : Finset ℤ) : Prop :=
  A ⊆ Icc 256 281 ∧ A.card = 7 ∧ AddDissociated (A : Set ℤ)

private theorem row_ok (xs : List ℕ)
    (h : row xs ⊆ Icc 256 281 ∧ (row xs).card = 7 ∧ separate xs = true) : valid (row xs) :=
  ⟨h.1,h.2.1,independent xs h.2.2⟩

/-- All possible complements of 22-point examples in this interval. -/
def options : List (Finset ℤ) :=
  [{256,257,258,259},
   {256,257,260,279},
   {256,259,260,279},
   {256,259,269,279},
   {257,259,275,279},
   {256,259,278,279},
   {258,259,278,279},
   {256,258,260,280},
   {256,258,269,280},
   {256,258,278,280},
   {258,262,278,280},
   {256,257,258,281},
   {256,259,278,281},
   {258,259,278,281},
   {258,268,278,281},
   {258,277,278,281},
   {257,259,279,281},
   {257,268,279,281},
   {257,277,279,281},
   {256,257,280,281},
   {258,277,280,281},
   {256,279,280,281},
   {278,279,280,281}]

private def Goal (I P : Finset ℤ) : Prop :=
  ∀ B : Finset ℤ, (∀ T, valid T → ∃ x ∈ T, x ∈ B) → B.card ≤ 4 →
    Disjoint I B → P ⊆ B → B.card = 4 ∧ B ∈ options

private theorem splitOn {I P : Finset ℤ} (x : ℤ)
    (a : Goal (insert x I) P) (b : Goal I (insert x P)) : Goal I P := by
  intro B miss k dis sub
  by_cases e : x ∈ B
  · exact b B miss k dis (insert_subset e sub)
  · exact a B miss k (disjoint_insert_left.mpr ⟨e,dis⟩) sub

private theorem full {I P : Finset ℤ} (h : P.card = 4 ∧ P ∈ options) : Goal I P := by
  intro B _ k _ sub
  have e := eq_of_subset_of_card_le sub (k.trans h.1.ge)
  exact e ▸ h

private def OK (L : List (Finset ℤ)) : Prop := ∀ T ∈ L, valid T
private theorem emptyRows : OK [] := by simp [OK]
private theorem addRow {T : Finset ℤ} {L : List (Finset ℤ)}
    (a : valid T) (b : OK L) : OK (T::L) := by
  intro S m
  rcases List.mem_cons.mp m with rfl | t
  · exact a
  · exact b _ t

private theorem counting (I B : Finset ℤ) (L : List (Finset ℤ))
    (d : Disjoint I B)
    (sep : L.Pairwise (fun T U => T ∩ U ⊆ I))
    (hit : ∀ T ∈ L, ∃ x ∈ T, x ∈ B) : L.length ≤ B.card := by
  induction L generalizing B with
  | nil => simp
  | cons T L ih =>
    obtain ⟨x,t,m⟩ := hit T (List.mem_cons_self ..)
    obtain ⟨a,b⟩ := List.pairwise_cons.mp sep
    have h : L.length ≤ (B.erase x).card := by
      apply ih _ (Disjoint.mono_right (erase_subset x B) d) b
      intro U u
      obtain ⟨y,r,s⟩ := hit U (List.mem_cons_of_mem _ u)
      refine ⟨y,r,mem_erase.mpr ⟨?_,s⟩⟩
      rintro rfl
      exact disjoint_left.mp d (a U u (mem_inter.mpr ⟨t,r⟩)) s
    rw [card_erase_of_mem m] at h
    have pos := card_pos.mpr ⟨_,m⟩
    rw [List.length_cons]
    omega

private theorem block {I P : Finset ℤ} {L : List (Finset ℤ)} (v : OK L)
    (h : 4 < L.length + P.card ∧ (∀ T ∈ L, Disjoint T P) ∧
      L.Pairwise (fun T U => T ∩ U ⊆ I)) : Goal I P := by
  intro B miss k dis sub
  have a : L.length ≤ (B \ P).card := by
    apply counting I _ _ (Disjoint.mono_right sdiff_subset dis) h.2.2
    intro T t
    obtain ⟨x,m,b⟩ := miss T (v T t)
    exact ⟨x,m,mem_sdiff.mpr ⟨b,disjoint_left.mp (h.2.1 T t) m⟩⟩
  have c := h.1
  have e := card_le_card sub
  rw [card_sdiff_of_subset sub] at a
  omega

private theorem inside {I P T : Finset ℤ} (v : valid T) (h : T ⊆ I) : Goal I P := by
  intro B miss _ d _
  obtain ⟨x,m,b⟩ := miss T v
  exact (disjoint_left.mp d (h m) b).elim

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000



private theorem v0 : valid (row [256, 257, 258, 266, 273, 276, 279]) := row_ok [256, 257, 258, 266, 273, 276, 279] (by decide +kernel)

private theorem v1 : valid (row [256, 257, 258, 260, 263, 269, 281]) := row_ok [256, 257, 258, 260, 263, 269, 281] (by decide +kernel)

private theorem v2 : valid (row [256, 257, 258, 267, 274, 277, 281]) := row_ok [256, 257, 258, 267, 274, 277, 281] (by decide +kernel)

private theorem v3 : valid (row [256, 257, 258, 268, 275, 278, 281]) := row_ok [256, 257, 258, 268, 275, 278, 281] (by decide +kernel)

private theorem v4 : valid (row [257, 258, 259, 261, 264, 270, 281]) := row_ok [257, 258, 259, 261, 264, 270, 281] (by decide +kernel)

private theorem v5 : valid (row [256, 258, 259, 260, 264, 270, 281]) := row_ok [256, 258, 259, 260, 264, 270, 281] (by decide +kernel)

private theorem v6 : valid (row [256, 259, 262, 268, 277, 279, 281]) := row_ok [256, 259, 262, 268, 277, 279, 281] (by decide +kernel)

private theorem v7 : valid (row [256, 259, 263, 269, 279, 280, 281]) := row_ok [256, 259, 263, 269, 279, 280, 281] (by decide +kernel)

private theorem v8 : valid (row [256, 267, 274, 275, 276, 278, 281]) := row_ok [256, 267, 274, 275, 276, 278, 281] (by decide +kernel)

private theorem v9 : valid (row [256, 258, 260, 267, 275, 278, 281]) := row_ok [256, 258, 260, 267, 275, 278, 281] (by decide +kernel)

private theorem v10 : valid (row [256, 262, 265, 268, 279, 280, 281]) := row_ok [256, 262, 265, 268, 279, 280, 281] (by decide +kernel)

private theorem v11 : valid (row [258, 261, 264, 270, 277, 279, 281]) := row_ok [258, 261, 264, 270, 277, 279, 281] (by decide +kernel)

private theorem v12 : valid (row [257, 260, 264, 270, 279, 280, 281]) := row_ok [257, 260, 264, 270, 279, 280, 281] (by decide +kernel)

private theorem v13 : valid (row [256, 267, 273, 276, 278, 279, 280]) := row_ok [256, 267, 273, 276, 278, 279, 280] (by decide +kernel)

private theorem v14 : valid (row [256, 259, 262, 270, 277, 279, 281]) := row_ok [256, 259, 262, 270, 277, 279, 281] (by decide +kernel)

private theorem v15 : valid (row [256, 267, 273, 277, 278, 279, 281]) := row_ok [256, 267, 273, 277, 278, 279, 281] (by decide +kernel)

private theorem v16 : valid (row [256, 257, 261, 269, 275, 278, 281]) := row_ok [256, 257, 261, 269, 275, 278, 281] (by decide +kernel)

private theorem v17 : valid (row [256, 259, 261, 262, 263, 270, 281]) := row_ok [256, 259, 261, 262, 263, 270, 281] (by decide +kernel)

private theorem v18 : valid (row [256, 267, 274, 277, 279, 280, 281]) := row_ok [256, 267, 274, 277, 279, 280, 281] (by decide +kernel)

private theorem v19 : valid (row [256, 261, 262, 268, 277, 279, 281]) := row_ok [256, 261, 262, 268, 277, 279, 281] (by decide +kernel)

private theorem v20 : valid (row [256, 259, 262, 268, 273, 277, 281]) := row_ok [256, 259, 262, 268, 273, 277, 281] (by decide +kernel)

private theorem v21 : valid (row [256, 258, 260, 269, 275, 280, 281]) := row_ok [256, 258, 260, 269, 275, 280, 281] (by decide +kernel)

private theorem v22 : valid (row [257, 259, 261, 268, 274, 277, 280]) := row_ok [257, 259, 261, 268, 274, 277, 280] (by decide +kernel)

private theorem v23 : valid (row [257, 260, 263, 269, 276, 278, 280]) := row_ok [257, 260, 263, 269, 276, 278, 280] (by decide +kernel)

private theorem v24 : valid (row [256, 257, 258, 260, 263, 269, 280]) := row_ok [256, 257, 258, 260, 263, 269, 280] (by decide +kernel)

private theorem v25 : valid (row [256, 257, 258, 267, 274, 277, 280]) := row_ok [256, 257, 258, 267, 274, 277, 280] (by decide +kernel)

private theorem v26 : valid (row [256, 259, 262, 268, 278, 279, 280]) := row_ok [256, 259, 262, 268, 278, 279, 280] (by decide +kernel)

private theorem v27 : valid (row [257, 260, 263, 269, 278, 279, 280]) := row_ok [257, 260, 263, 269, 278, 279, 280] (by decide +kernel)

private theorem v28 : valid (row [256, 259, 262, 268, 275, 277, 279]) := row_ok [256, 259, 262, 268, 275, 277, 279] (by decide +kernel)

private theorem v29 : valid (row [256, 257, 258, 267, 273, 276, 279]) := row_ok [256, 257, 258, 267, 273, 276, 279] (by decide +kernel)

private theorem v30 : valid (row [256, 259, 262, 268, 276, 277, 278]) := row_ok [256, 259, 262, 268, 276, 277, 278] (by decide +kernel)

private theorem v31 : valid (row [256, 257, 258, 266, 272, 275, 278]) := row_ok [256, 257, 258, 266, 272, 275, 278] (by decide +kernel)

private theorem v32 : valid (row [257, 260, 263, 269, 277, 278, 279]) := row_ok [257, 260, 263, 269, 277, 278, 279] (by decide +kernel)

private theorem v33 : valid (row [256, 259, 263, 269, 278, 279, 280]) := row_ok [256, 259, 263, 269, 278, 279, 280] (by decide +kernel)

private theorem v34 : valid (row [256, 259, 262, 268, 277, 278, 279]) := row_ok [256, 259, 262, 268, 277, 278, 279] (by decide +kernel)

private theorem v35 : valid (row [256, 258, 260, 267, 273, 276, 279]) := row_ok [256, 258, 260, 267, 273, 276, 279] (by decide +kernel)

private theorem v36 : valid (row [258, 261, 264, 270, 278, 279, 280]) := row_ok [258, 261, 264, 270, 278, 279, 280] (by decide +kernel)

private theorem v37 : valid (row [258, 259, 260, 268, 274, 277, 280]) := row_ok [258, 259, 260, 268, 274, 277, 280] (by decide +kernel)

private theorem v38 : valid (row [257, 258, 259, 267, 274, 277, 280]) := row_ok [257, 258, 259, 267, 274, 277, 280] (by decide +kernel)

private theorem v39 : valid (row [257, 258, 259, 268, 275, 278, 281]) := row_ok [257, 258, 259, 268, 275, 278, 281] (by decide +kernel)

private theorem v40 : valid (row [257, 260, 263, 269, 279, 280, 281]) := row_ok [257, 260, 263, 269, 279, 280, 281] (by decide +kernel)

private theorem v41 : valid (row [257, 268, 274, 277, 279, 280, 281]) := row_ok [257, 268, 274, 277, 279, 280, 281] (by decide +kernel)

private theorem v42 : valid (row [258, 261, 264, 270, 279, 280, 281]) := row_ok [258, 261, 264, 270, 279, 280, 281] (by decide +kernel)

private theorem v43 : valid (row [258, 260, 262, 269, 275, 278, 281]) := row_ok [258, 260, 262, 269, 275, 278, 281] (by decide +kernel)

private theorem v44 : valid (row [257, 258, 259, 267, 273, 276, 279]) := row_ok [257, 258, 259, 267, 273, 276, 279] (by decide +kernel)

private theorem v45 : valid (row [257, 258, 259, 268, 274, 277, 280]) := row_ok [257, 258, 259, 268, 274, 277, 280] (by decide +kernel)

private theorem v46 : valid (row [259, 262, 265, 271, 279, 280, 281]) := row_ok [259, 262, 265, 271, 279, 280, 281] (by decide +kernel)

private theorem v47 : valid (row [259, 260, 261, 269, 275, 278, 281]) := row_ok [259, 260, 261, 269, 275, 278, 281] (by decide +kernel)

private theorem v48 : valid (row [258, 259, 260, 269, 275, 278, 281]) := row_ok [258, 259, 260, 269, 275, 278, 281] (by decide +kernel)

private theorem v49 : valid (row [258, 259, 260, 268, 275, 278, 281]) := row_ok [258, 259, 260, 268, 275, 278, 281] (by decide +kernel)

private theorem case0 : Goal {257,259,258,279,281,256} ∅ := by
  apply block (addRow v4 (addRow v3 (addRow v2 (addRow v1 (addRow v0 emptyRows))))); decide +kernel

private theorem case1 : Goal {259,258,279,281,256} {257} := by
  apply block (addRow v8 (addRow v7 (addRow v6 (addRow v5 emptyRows)))); decide +kernel

private theorem case2 : Goal {259,258,279,281,256} ∅ := by
  exact splitOn 257 case0 case1

private theorem case3 : Goal {258,279,281,256} {259} := by
  apply block (addRow v11 (addRow v10 (addRow v9 (addRow v0 emptyRows)))); decide +kernel

private theorem case4 : Goal {258,279,281,256} ∅ := by
  exact splitOn 259 case2 case3

private theorem case5 : Goal {280,259,279,281,256} {258} := by
  apply block (addRow v13 (addRow v12 (addRow v6 (addRow v7 emptyRows)))); decide +kernel

private theorem case6 : Goal {262,277,259,279,281,256} {280,258} := by
  apply block (addRow v15 (addRow v14 (addRow v6 emptyRows))); decide +kernel

private theorem case7 : Goal {278,277,259,279,281,256} {262,280,258} := by
  apply block (addRow v16 (addRow v15 emptyRows)); decide +kernel

private theorem case8 : Goal {277,259,279,281,256} {278,262,280,258} := by
  apply full; decide +kernel

private theorem case9 : Goal {277,259,279,281,256} {262,280,258} := by
  exact splitOn 278 case7 case8

private theorem case10 : Goal {277,259,279,281,256} {280,258} := by
  exact splitOn 262 case6 case9

private theorem case11 : Goal {259,279,281,256} {277,280,258} := by
  apply block (addRow v8 (addRow v17 emptyRows)); decide +kernel

private theorem case12 : Goal {259,279,281,256} {280,258} := by
  exact splitOn 277 case10 case11

private theorem case13 : Goal {259,279,281,256} {258} := by
  exact splitOn 280 case5 case12

private theorem case14 : Goal {280,279,281,256} {259,258} := by
  apply block (addRow v12 (addRow v18 (addRow v10 emptyRows))); decide +kernel

private theorem case15 : Goal {279,281,256} {280,259,258} := by
  apply block (addRow v8 (addRow v19 emptyRows)); decide +kernel

private theorem case16 : Goal {279,281,256} {259,258} := by
  exact splitOn 280 case14 case15

private theorem case17 : Goal {279,281,256} {258} := by
  exact splitOn 259 case13 case16

private theorem case18 : Goal {279,281,256} ∅ := by
  exact splitOn 258 case4 case17

private theorem case19 : Goal {257,258,281,256} {279} := by
  apply block (addRow v4 (addRow v3 (addRow v2 (addRow v1 emptyRows)))); decide +kernel

private theorem case20 : Goal {259,258,281,256} {257,279} := by
  apply block (addRow v8 (addRow v20 (addRow v5 emptyRows))); decide +kernel

private theorem case21 : Goal {260,278,275,258,281,256} {259,257,279} := by
  apply block (addRow v21 (addRow v9 emptyRows)); decide +kernel

private theorem case22 : Goal {278,275,258,281,256} {260,259,257,279} := by
  apply block (addRow v8 emptyRows); decide +kernel

private theorem case23 : Goal {278,275,258,281,256} {259,257,279} := by
  exact splitOn 260 case21 case22

private theorem case24 : Goal {275,258,281,256} {278,259,257,279} := by
  apply block (addRow v21 emptyRows); decide +kernel

private theorem case25 : Goal {275,258,281,256} {259,257,279} := by
  exact splitOn 278 case23 case24

private theorem case26 : Goal {258,281,256} {275,259,257,279} := by
  apply full; decide +kernel

private theorem case27 : Goal {258,281,256} {259,257,279} := by
  exact splitOn 275 case25 case26

private theorem case28 : Goal {258,281,256} {257,279} := by
  exact splitOn 259 case20 case27

private theorem case29 : Goal {258,281,256} {279} := by
  exact splitOn 257 case19 case28

private theorem case30 : Goal {275,261,259,278,281,256} {258,279} := by
  apply block (addRow v17 (addRow v8 (addRow v16 emptyRows))); decide +kernel

private theorem case31 : Goal {261,259,278,281,256} {275,258,279} := by
  apply block (addRow v22 (addRow v17 emptyRows)); decide +kernel

private theorem case32 : Goal {261,259,278,281,256} {258,279} := by
  exact splitOn 275 case30 case31

private theorem case33 : Goal {259,278,281,256} {261,258,279} := by
  apply block (addRow v20 (addRow v8 emptyRows)); decide +kernel

private theorem case34 : Goal {259,278,281,256} {258,279} := by
  exact splitOn 261 case32 case33

private theorem case35 : Goal {275,278,281,256} {259,258,279} := by
  apply block (addRow v16 (addRow v8 emptyRows)); decide +kernel

private theorem case36 : Goal {278,281,256} {275,259,258,279} := by
  apply block (addRow v23 emptyRows); decide +kernel

private theorem case37 : Goal {278,281,256} {259,258,279} := by
  exact splitOn 275 case35 case36

private theorem case38 : Goal {278,281,256} {258,279} := by
  exact splitOn 259 case34 case37

private theorem case39 : Goal {262,259,281,256} {278,258,279} := by
  apply block (addRow v17 (addRow v20 emptyRows)); decide +kernel

private theorem case40 : Goal {259,281,256} {262,278,258,279} := by
  apply block (addRow v22 emptyRows); decide +kernel

private theorem case41 : Goal {259,281,256} {278,258,279} := by
  exact splitOn 262 case39 case40

private theorem case42 : Goal {281,256} {259,278,258,279} := by
  apply full; decide +kernel

private theorem case43 : Goal {281,256} {278,258,279} := by
  exact splitOn 259 case41 case42

private theorem case44 : Goal {281,256} {258,279} := by
  exact splitOn 278 case38 case43

private theorem case45 : Goal {281,256} {279} := by
  exact splitOn 258 case29 case44

private theorem case46 : Goal {281,256} ∅ := by
  exact splitOn 279 case18 case45

private theorem case47 : Goal {258,280,279,257,256} {281} := by
  apply block (addRow v26 (addRow v25 (addRow v24 (addRow v0 emptyRows)))); decide +kernel

private theorem case48 : Goal {278,280,279,257,256} {258,281} := by
  apply block (addRow v13 (addRow v27 (addRow v26 emptyRows))); decide +kernel

private theorem case49 : Goal {277,268,259,280,279,257,256} {278,258,281} := by
  apply block (addRow v28 (addRow v22 emptyRows)); decide +kernel

private theorem case50 : Goal {268,259,280,279,257,256} {277,278,258,281} := by
  apply full; decide +kernel

private theorem case51 : Goal {268,259,280,279,257,256} {278,258,281} := by
  exact splitOn 277 case49 case50

private theorem case52 : Goal {259,280,279,257,256} {268,278,258,281} := by
  apply full; decide +kernel

private theorem case53 : Goal {259,280,279,257,256} {278,258,281} := by
  exact splitOn 268 case51 case52

private theorem case54 : Goal {280,279,257,256} {259,278,258,281} := by
  apply full; decide +kernel

private theorem case55 : Goal {280,279,257,256} {278,258,281} := by
  exact splitOn 259 case53 case54

private theorem case56 : Goal {280,279,257,256} {258,281} := by
  exact splitOn 278 case48 case55

private theorem case57 : Goal {280,279,257,256} {281} := by
  exact splitOn 258 case47 case56

private theorem case58 : Goal {273,276,258,279,257,256} {280,281} := by
  apply block (addRow v30 (addRow v29 (addRow v0 emptyRows))); decide +kernel

private theorem case59 : Goal {278,277,276,258,279,257,256} {273,280,281} := by
  apply block (addRow v31 (addRow v30 emptyRows)); decide +kernel

private theorem case60 : Goal {277,276,258,279,257,256} {278,273,280,281} := by
  apply block (addRow v28 emptyRows); decide +kernel

private theorem case61 : Goal {277,276,258,279,257,256} {273,280,281} := by
  exact splitOn 278 case59 case60

private theorem case62 : Goal {276,258,279,257,256} {277,273,280,281} := by
  apply block (addRow v31 emptyRows); decide +kernel

private theorem case63 : Goal {276,258,279,257,256} {273,280,281} := by
  exact splitOn 277 case61 case62

private theorem case64 : Goal {276,258,279,257,256} {280,281} := by
  exact splitOn 273 case58 case63

private theorem case65 : Goal {278,258,279,257,256} {276,280,281} := by
  apply block (addRow v32 (addRow v31 emptyRows)); decide +kernel

private theorem case66 : Goal {258,279,257,256} {278,276,280,281} := by
  apply block (addRow v28 emptyRows); decide +kernel

private theorem case67 : Goal {258,279,257,256} {276,280,281} := by
  exact splitOn 278 case65 case66

private theorem case68 : Goal {258,279,257,256} {280,281} := by
  exact splitOn 276 case64 case67

private theorem case69 : Goal {277,279,257,256} {258,280,281} := by
  apply block (addRow v32 (addRow v28 emptyRows)); decide +kernel

private theorem case70 : Goal {279,257,256} {277,258,280,281} := by
  apply full; decide +kernel

private theorem case71 : Goal {279,257,256} {258,280,281} := by
  exact splitOn 277 case69 case70

private theorem case72 : Goal {279,257,256} {280,281} := by
  exact splitOn 258 case68 case71

private theorem case73 : Goal {279,257,256} {281} := by
  exact splitOn 280 case57 case72

private theorem case74 : Goal {258,277,280,257,256} {279,281} := by
  apply block (addRow v31 (addRow v24 (addRow v25 emptyRows))); decide +kernel

private theorem case75 : Goal {277,280,257,256} {258,279,281} := by
  apply block (addRow v23 (addRow v22 emptyRows)); decide +kernel

private theorem case76 : Goal {277,280,257,256} {279,281} := by
  exact splitOn 258 case74 case75

private theorem case77 : Goal {258,263,260,280,257,256} {277,279,281} := by
  apply block (addRow v31 (addRow v24 emptyRows)); decide +kernel

private theorem case78 : Goal {263,260,280,257,256} {258,277,279,281} := by
  apply block (addRow v23 emptyRows); decide +kernel

private theorem case79 : Goal {263,260,280,257,256} {277,279,281} := by
  exact splitOn 258 case77 case78

private theorem case80 : Goal {260,280,257,256} {263,277,279,281} := by
  apply block (addRow v31 emptyRows); decide +kernel

private theorem case81 : Goal {260,280,257,256} {277,279,281} := by
  exact splitOn 263 case79 case80

private theorem case82 : Goal {280,257,256} {260,277,279,281} := by
  apply block (addRow v31 emptyRows); decide +kernel

private theorem case83 : Goal {280,257,256} {277,279,281} := by
  exact splitOn 260 case81 case82

private theorem case84 : Goal {280,257,256} {279,281} := by
  exact splitOn 277 case76 case83

private theorem case85 : Goal {278,257,256} {280,279,281} := by
  apply block (addRow v30 (addRow v31 emptyRows)); decide +kernel

private theorem case86 : Goal {257,256} {278,280,279,281} := by
  apply full; decide +kernel

private theorem case87 : Goal {257,256} {280,279,281} := by
  exact splitOn 278 case85 case86

private theorem case88 : Goal {257,256} {279,281} := by
  exact splitOn 280 case84 case87

private theorem case89 : Goal {257,256} {281} := by
  exact splitOn 279 case73 case88

private theorem case90 : Goal {280,268,278,259,279,256} {257,281} := by
  apply block (addRow v13 (addRow v33 (addRow v26 emptyRows))); decide +kernel

private theorem case91 : Goal {268,278,259,279,256} {280,257,281} := by
  apply block (addRow v35 (addRow v34 emptyRows)); decide +kernel

private theorem case92 : Goal {268,278,259,279,256} {257,281} := by
  exact splitOn 280 case90 case91

private theorem case93 : Goal {278,259,279,256} {268,257,281} := by
  apply block (addRow v35 (addRow v33 emptyRows)); decide +kernel

private theorem case94 : Goal {278,259,279,256} {257,281} := by
  exact splitOn 268 case92 case93

private theorem case95 : Goal {259,279,256} {278,257,281} := by
  apply block (addRow v35 (addRow v28 emptyRows)); decide +kernel

private theorem case96 : Goal {259,279,256} {257,281} := by
  exact splitOn 278 case94 case95

private theorem case97 : Goal {276,273,267,279,256} {259,257,281} := by
  apply block (addRow v35 (addRow v13 emptyRows)); decide +kernel

private theorem case98 : Goal {273,267,279,256} {276,259,257,281} := by
  apply block (addRow v36 emptyRows); decide +kernel

private theorem case99 : Goal {273,267,279,256} {259,257,281} := by
  exact splitOn 276 case97 case98

private theorem case100 : Goal {267,279,256} {273,259,257,281} := by
  apply block (addRow v36 emptyRows); decide +kernel

private theorem case101 : Goal {267,279,256} {259,257,281} := by
  exact splitOn 273 case99 case100

private theorem case102 : Goal {279,256} {267,259,257,281} := by
  apply block (addRow v36 emptyRows); decide +kernel

private theorem case103 : Goal {279,256} {259,257,281} := by
  exact splitOn 267 case101 case102

private theorem case104 : Goal {279,256} {257,281} := by
  exact splitOn 259 case96 case103

private theorem case105 : Goal {277,268,259,256} {279,257,281} := by
  apply block (addRow v37 (addRow v30 emptyRows)); decide +kernel

private theorem case106 : Goal {268,259,256} {277,279,257,281} := by
  apply full; decide +kernel

private theorem case107 : Goal {268,259,256} {279,257,281} := by
  exact splitOn 277 case105 case106

private theorem case108 : Goal {259,256} {268,279,257,281} := by
  apply full; decide +kernel

private theorem case109 : Goal {259,256} {279,257,281} := by
  exact splitOn 268 case107 case108

private theorem case110 : Goal {256} {259,279,257,281} := by
  apply full; decide +kernel

private theorem case111 : Goal {256} {279,257,281} := by
  exact splitOn 259 case109 case110

private theorem case112 : Goal {256} {257,281} := by
  exact splitOn 279 case104 case111

private theorem case113 : Goal {256} {281} := by
  exact splitOn 257 case89 case112

private theorem case114 : Goal {256} ∅ := by
  exact splitOn 281 case46 case113

private theorem case115 : Goal {259,280,281,258,257} {256} := by
  apply block (addRow v40 (addRow v39 (addRow v38 (addRow v4 emptyRows)))); decide +kernel

private theorem case116 : Goal {260,279,280,281,258,257} {259,256} := by
  apply block (addRow v41 (addRow v40 (addRow v12 emptyRows))); decide +kernel

private theorem case117 : Goal {279,280,281,258,257} {260,259,256} := by
  apply block (addRow v41 (addRow v42 emptyRows)); decide +kernel

private theorem case118 : Goal {279,280,281,258,257} {259,256} := by
  exact splitOn 260 case116 case117

private theorem case119 : Goal {278,269,260,280,281,258,257} {279,259,256} := by
  apply block (addRow v43 (addRow v23 emptyRows)); decide +kernel

private theorem case120 : Goal {269,260,280,281,258,257} {278,279,259,256} := by
  apply full; decide +kernel

private theorem case121 : Goal {269,260,280,281,258,257} {279,259,256} := by
  exact splitOn 278 case119 case120

private theorem case122 : Goal {260,280,281,258,257} {269,279,259,256} := by
  apply full; decide +kernel

private theorem case123 : Goal {260,280,281,258,257} {279,259,256} := by
  exact splitOn 269 case121 case122

private theorem case124 : Goal {280,281,258,257} {260,279,259,256} := by
  apply full; decide +kernel

private theorem case125 : Goal {280,281,258,257} {279,259,256} := by
  exact splitOn 260 case123 case124

private theorem case126 : Goal {280,281,258,257} {259,256} := by
  exact splitOn 279 case118 case125

private theorem case127 : Goal {280,281,258,257} {256} := by
  exact splitOn 259 case115 case126

private theorem case128 : Goal {259,281,258,257} {280,256} := by
  apply block (addRow v44 (addRow v39 (addRow v4 emptyRows))); decide +kernel

private theorem case129 : Goal {281,258,257} {259,280,256} := by
  apply block (addRow v43 (addRow v11 emptyRows)); decide +kernel

private theorem case130 : Goal {281,258,257} {280,256} := by
  exact splitOn 259 case128 case129

private theorem case131 : Goal {281,258,257} {256} := by
  exact splitOn 280 case127 case130

private theorem case132 : Goal {274,277,259,280,258,257} {281,256} := by
  apply block (addRow v23 (addRow v45 (addRow v38 emptyRows))); decide +kernel

private theorem case133 : Goal {278,277,259,280,258,257} {274,281,256} := by
  apply block (addRow v36 (addRow v23 emptyRows)); decide +kernel

private theorem case134 : Goal {277,259,280,258,257} {278,274,281,256} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case135 : Goal {277,259,280,258,257} {274,281,256} := by
  exact splitOn 278 case133 case134

private theorem case136 : Goal {277,259,280,258,257} {281,256} := by
  exact splitOn 274 case132 case135

private theorem case137 : Goal {278,259,280,258,257} {277,281,256} := by
  apply block (addRow v36 (addRow v23 emptyRows)); decide +kernel

private theorem case138 : Goal {259,280,258,257} {278,277,281,256} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case139 : Goal {259,280,258,257} {277,281,256} := by
  exact splitOn 278 case137 case138

private theorem case140 : Goal {259,280,258,257} {281,256} := by
  exact splitOn 277 case136 case139

private theorem case141 : Goal {278,280,258,257} {259,281,256} := by
  apply block (addRow v36 (addRow v23 emptyRows)); decide +kernel

private theorem case142 : Goal {280,258,257} {278,259,281,256} := by
  apply full; decide +kernel

private theorem case143 : Goal {280,258,257} {259,281,256} := by
  exact splitOn 278 case141 case142

private theorem case144 : Goal {280,258,257} {281,256} := by
  exact splitOn 259 case140 case143

private theorem case145 : Goal {279,258,257} {280,281,256} := by
  apply block (addRow v32 (addRow v44 emptyRows)); decide +kernel

private theorem case146 : Goal {258,257} {279,280,281,256} := by
  apply full; decide +kernel

private theorem case147 : Goal {258,257} {280,281,256} := by
  exact splitOn 279 case145 case146

private theorem case148 : Goal {258,257} {281,256} := by
  exact splitOn 280 case144 case147

private theorem case149 : Goal {258,257} {256} := by
  exact splitOn 281 case131 case148

private theorem case150 : Goal {260,280,257} {258,256} := by
  apply block (addRow v22 (addRow v23 (addRow v12 emptyRows))); decide +kernel

private theorem case151 : Goal {259,280,257} {260,258,256} := by
  apply block (addRow v46 (addRow v22 emptyRows)); decide +kernel

private theorem case152 : Goal {280,257} {259,260,258,256} := by
  apply block (addRow v41 emptyRows); decide +kernel

private theorem case153 : Goal {280,257} {260,258,256} := by
  exact splitOn 259 case151 case152

private theorem case154 : Goal {280,257} {258,256} := by
  exact splitOn 260 case150 case153

private theorem case155 : Goal {278,269,260,257} {280,258,256} := by
  apply block (addRow v47 (addRow v32 emptyRows)); decide +kernel

private theorem case156 : Goal {269,260,257} {278,280,258,256} := by
  apply full; decide +kernel

private theorem case157 : Goal {269,260,257} {280,258,256} := by
  exact splitOn 278 case155 case156

private theorem case158 : Goal {260,257} {269,280,258,256} := by
  apply full; decide +kernel

private theorem case159 : Goal {260,257} {280,258,256} := by
  exact splitOn 269 case157 case158

private theorem case160 : Goal {257} {260,280,258,256} := by
  apply full; decide +kernel

private theorem case161 : Goal {257} {280,258,256} := by
  exact splitOn 260 case159 case160

private theorem case162 : Goal {257} {258,256} := by
  exact splitOn 280 case154 case161

private theorem case163 : Goal {257} {256} := by
  exact splitOn 258 case149 case162

private theorem case164 : Goal {275,260,259,278,281,258} {257,256} := by
  apply block (addRow v11 (addRow v49 (addRow v48 emptyRows))); decide +kernel

private theorem case165 : Goal {279,260,259,278,281,258} {275,257,256} := by
  apply block (addRow v46 (addRow v11 emptyRows)); decide +kernel

private theorem case166 : Goal {260,259,278,281,258} {279,275,257,256} := by
  apply block (addRow v37 emptyRows); decide +kernel

private theorem case167 : Goal {260,259,278,281,258} {275,257,256} := by
  exact splitOn 279 case165 case166

private theorem case168 : Goal {260,259,278,281,258} {257,256} := by
  exact splitOn 275 case164 case167

private theorem case169 : Goal {279,259,278,281,258} {260,257,256} := by
  apply block (addRow v46 (addRow v11 emptyRows)); decide +kernel

private theorem case170 : Goal {259,278,281,258} {279,260,257,256} := by
  apply full; decide +kernel

private theorem case171 : Goal {259,278,281,258} {260,257,256} := by
  exact splitOn 279 case169 case170

private theorem case172 : Goal {259,278,281,258} {257,256} := by
  exact splitOn 260 case168 case171

private theorem case173 : Goal {278,281,258} {259,257,256} := by
  apply block (addRow v11 (addRow v43 emptyRows)); decide +kernel

private theorem case174 : Goal {278,281,258} {257,256} := by
  exact splitOn 259 case172 case173

private theorem case175 : Goal {279,281,258} {278,257,256} := by
  apply block (addRow v46 (addRow v11 emptyRows)); decide +kernel

private theorem case176 : Goal {281,258} {279,278,257,256} := by
  apply block (addRow v37 emptyRows); decide +kernel

private theorem case177 : Goal {281,258} {278,257,256} := by
  exact splitOn 279 case175 case176

private theorem case178 : Goal {281,258} {257,256} := by
  exact splitOn 278 case174 case177

private theorem case179 : Goal {280,258} {281,257,256} := by
  apply block (addRow v37 (addRow v36 emptyRows)); decide +kernel

private theorem case180 : Goal {258} {280,281,257,256} := by
  apply full; decide +kernel

private theorem case181 : Goal {258} {281,257,256} := by
  exact splitOn 280 case179 case180

private theorem case182 : Goal {258} {257,256} := by
  exact splitOn 281 case178 case181

private theorem case183 : Goal {281,259} {258,257,256} := by
  apply block (addRow v47 (addRow v46 emptyRows)); decide +kernel

private theorem case184 : Goal {259} {281,258,257,256} := by
  apply full; decide +kernel

private theorem case185 : Goal {259} {258,257,256} := by
  exact splitOn 281 case183 case184

private theorem case186 : Goal ∅ {259,258,257,256} := by
  apply full; decide +kernel

private theorem case187 : Goal ∅ {258,257,256} := by
  exact splitOn 259 case185 case186

private theorem case188 : Goal ∅ {257,256} := by
  exact splitOn 258 case182 case187

private theorem case189 : Goal ∅ {256} := by
  exact splitOn 257 case163 case188

private theorem case190 : Goal ∅ ∅ := by
  exact splitOn 256 case114 case189

theorem only_possible (A : Finset ℤ) (h : A ⊆ Icc 256 281) (k : 22 ≤ A.card)
    (bad : Obstruction A) :
    A.card = 22 ∧ (Icc 256 281 \ A) ∈ options := by
  have e : (Icc 256 281 \ A).card = 4 ∧ (Icc 256 281 \ A) ∈ options := by
    apply case190
    · intro T v
      by_contra! he
      have sub : T ⊆ A := by
        intro z m
        by_contra n
        exact he z m (mem_sdiff.mpr ⟨v.1 m,n⟩)
      exact bad T sub v.2.1 (of_dissociated v.2.2)
    · rw [card_sdiff_of_subset h, Int.card_Icc]
      omega
    · simp
    · exact empty_subset _
  refine ⟨?_,e.2⟩
  rw [card_sdiff_of_subset h, Int.card_Icc] at e
  omega


theorem force_seven (A : Finset ℤ) (h : A ⊆ Icc 256 281) (k : 23 ≤ A.card) :
    ∃ T ⊆ A, T.card = 7 ∧ Free T := by
  by_contra! e
  have c := (only_possible A h (by omega) (fun S s d => e S s d)).1
  omega

#print axioms only_possible
#print axioms force_seven
end Balanced
