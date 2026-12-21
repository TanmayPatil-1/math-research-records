import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval

/-!
# A six-omission certificate for the integer interval [1,170]

A valid row has nine members with 512 distinct subset sums. Every
obstruction misses something in each such row. We branch on membership
in the omitted set B. At any node, I is known to be outside B, and P
is known to be inside B. Rows disjoint from P and disjoint from each
other outside I force as many further omissions as there are rows.
-/

open Finset
namespace Nine

def Obstruction (A : Finset ℤ) : Prop :=
  ∀ S ⊆ A, AddDissociated (S : Set ℤ) → S.card ≤ 8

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
  A ⊆ Icc 1 170 ∧ A.card = 9 ∧ AddDissociated (A : Set ℤ)

private theorem row_ok (xs : List ℕ)
    (h : row xs ⊆ Icc 1 170 ∧ (row xs).card = 9 ∧ separate xs = true) : valid (row xs) :=
  ⟨h.1,h.2.1,independent xs h.2.2⟩

/-- The five possible sets of six omissions, in the 170-point interval. -/
def options : List (Finset ℤ) :=
  [{154,158,161,162,163,164},
   {158,160,161,162,163,164},
   {156,157,161,164,165,169},
   {156,158,161,164,167,169},
   {156,160,161,166,167,169}]

private def Goal (I P : Finset ℤ) : Prop :=
  ∀ B : Finset ℤ, (∀ T, valid T → ∃ x ∈ T, x ∈ B) → B.card ≤ 6 →
    Disjoint I B → P ⊆ B → B.card = 6 ∧ B ∈ options

private theorem splitOn {I P : Finset ℤ} (x : ℤ)
    (a : Goal (insert x I) P) (b : Goal I (insert x P)) : Goal I P := by
  intro B miss k dis sub
  by_cases e : x ∈ B
  · exact b B miss k dis (insert_subset e sub)
  · exact a B miss k (disjoint_insert_left.mpr ⟨e,dis⟩) sub

private theorem full {I P : Finset ℤ} (h : P.card = 6 ∧ P ∈ options) : Goal I P := by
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
    (h : 6 < L.length + P.card ∧ (∀ T ∈ L, Disjoint T P) ∧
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


private theorem v0 : valid (row [77, 119, 140, 154, 156, 158, 161, 162, 168]) := row_ok [77, 119, 140, 154, 156, 158, 161, 162, 168] (by decide +kernel)

private theorem v1 : valid (row [41, 61, 81, 154, 161, 162, 163, 165, 168]) := row_ok [41, 61, 81, 154, 161, 162, 163, 165, 168] (by decide +kernel)

private theorem v2 : valid (row [20, 40, 80, 154, 161, 162, 163, 165, 168]) := row_ok [20, 40, 80, 154, 161, 162, 163, 165, 168] (by decide +kernel)

private theorem v3 : valid (row [82, 102, 122, 154, 161, 162, 163, 165, 168]) := row_ok [82, 102, 122, 154, 161, 162, 163, 165, 168] (by decide +kernel)

private theorem v4 : valid (row [39, 78, 143, 154, 161, 162, 163, 165, 168]) := row_ok [39, 78, 143, 154, 161, 162, 163, 165, 168] (by decide +kernel)

private theorem v5 : valid (row [42, 62, 83, 156, 163, 164, 165, 167, 170]) := row_ok [42, 62, 83, 156, 163, 164, 165, 167, 170] (by decide +kernel)

private theorem v6 : valid (row [76, 117, 139, 150, 154, 156, 158, 161, 166]) := row_ok [76, 117, 139, 150, 154, 156, 158, 161, 166] (by decide +kernel)

private theorem v7 : valid (row [78, 120, 142, 156, 158, 160, 163, 164, 170]) := row_ok [78, 120, 142, 156, 158, 160, 163, 164, 170] (by decide +kernel)

private theorem v8 : valid (row [76, 119, 141, 152, 160, 162, 163, 164, 168]) := row_ok [76, 119, 141, 152, 160, 162, 163, 164, 168] (by decide +kernel)

private theorem v9 : valid (row [20, 40, 82, 156, 162, 165, 167, 168, 169]) := row_ok [20, 40, 82, 156, 162, 165, 167, 168, 169] (by decide +kernel)

private theorem v10 : valid (row [41, 80, 100, 155, 158, 160, 161, 162, 169]) := row_ok [41, 80, 100, 155, 158, 160, 161, 162, 169] (by decide +kernel)

private theorem v11 : valid (row [59, 79, 118, 149, 156, 157, 158, 160, 163]) := row_ok [59, 79, 118, 149, 156, 157, 158, 160, 163] (by decide +kernel)

private theorem v12 : valid (row [72, 83, 122, 144, 162, 163, 164, 166, 169]) := row_ok [72, 83, 122, 144, 162, 163, 164, 166, 169] (by decide +kernel)

private theorem v13 : valid (row [51, 82, 102, 122, 160, 161, 162, 164, 167]) := row_ok [51, 82, 102, 122, 160, 161, 162, 164, 167] (by decide +kernel)

private theorem v14 : valid (row [20, 40, 80, 151, 158, 159, 160, 162, 165]) := row_ok [20, 40, 80, 151, 158, 159, 160, 162, 165] (by decide +kernel)

private theorem v15 : valid (row [78, 117, 139, 150, 156, 160, 161, 162, 164]) := row_ok [78, 117, 139, 150, 156, 160, 161, 162, 164] (by decide +kernel)

private theorem v16 : valid (row [40, 80, 144, 156, 162, 163, 166, 168, 170]) := row_ok [40, 80, 144, 156, 162, 163, 166, 168, 170] (by decide +kernel)

private theorem v17 : valid (row [79, 120, 142, 153, 155, 160, 164, 165, 168]) := row_ok [79, 120, 142, 153, 155, 160, 164, 165, 168] (by decide +kernel)

private theorem v18 : valid (row [20, 40, 80, 152, 158, 161, 163, 164, 165]) := row_ok [20, 40, 80, 152, 158, 161, 163, 164, 165] (by decide +kernel)

private theorem v19 : valid (row [77, 119, 139, 150, 156, 159, 161, 162, 163]) := row_ok [77, 119, 139, 150, 156, 159, 161, 162, 163] (by decide +kernel)

private theorem v20 : valid (row [83, 103, 124, 155, 162, 163, 164, 166, 169]) := row_ok [83, 103, 124, 155, 162, 163, 164, 166, 169] (by decide +kernel)

private theorem v21 : valid (row [77, 120, 140, 151, 157, 160, 162, 163, 164]) := row_ok [77, 120, 140, 151, 157, 160, 162, 163, 164] (by decide +kernel)

private theorem v22 : valid (row [81, 101, 121, 153, 159, 162, 164, 165, 166]) := row_ok [81, 101, 121, 153, 159, 162, 164, 165, 166] (by decide +kernel)

private theorem v23 : valid (row [76, 115, 135, 149, 152, 154, 155, 156, 163]) := row_ok [76, 115, 135, 149, 152, 154, 155, 156, 163] (by decide +kernel)

private theorem v24 : valid (row [82, 121, 143, 154, 160, 164, 165, 166, 168]) := row_ok [82, 121, 143, 154, 160, 164, 165, 166, 168] (by decide +kernel)

private theorem v25 : valid (row [80, 120, 142, 154, 160, 163, 164, 166, 168]) := row_ok [80, 120, 142, 154, 160, 163, 164, 166, 168] (by decide +kernel)

private theorem v26 : valid (row [39, 78, 140, 151, 157, 161, 162, 163, 165]) := row_ok [39, 78, 140, 151, 157, 161, 162, 163, 165] (by decide +kernel)

private theorem v27 : valid (row [76, 121, 143, 154, 162, 164, 165, 166, 170]) := row_ok [76, 121, 143, 154, 162, 164, 165, 166, 170] (by decide +kernel)

private theorem v28 : valid (row [61, 81, 122, 154, 160, 163, 165, 166, 167]) := row_ok [61, 81, 122, 154, 160, 163, 165, 166, 167] (by decide +kernel)

private theorem v29 : valid (row [77, 120, 141, 154, 155, 160, 162, 165, 169]) := row_ok [77, 120, 141, 154, 155, 160, 162, 165, 169] (by decide +kernel)

private theorem v30 : valid (row [41, 80, 143, 154, 158, 160, 162, 165, 170]) := row_ok [41, 80, 143, 154, 158, 160, 162, 165, 170] (by decide +kernel)

private theorem v31 : valid (row [81, 120, 140, 151, 158, 159, 160, 162, 165]) := row_ok [81, 120, 140, 151, 158, 159, 160, 162, 165] (by decide +kernel)

private theorem v32 : valid (row [78, 119, 141, 153, 156, 161, 163, 165, 169]) := row_ok [78, 119, 141, 153, 156, 161, 163, 165, 169] (by decide +kernel)

private theorem v33 : valid (row [77, 121, 142, 156, 157, 160, 163, 165, 170]) := row_ok [77, 121, 142, 156, 157, 160, 163, 165, 170] (by decide +kernel)

private theorem v34 : valid (row [20, 40, 80, 154, 160, 163, 165, 166, 167]) := row_ok [20, 40, 80, 154, 160, 163, 165, 166, 167] (by decide +kernel)

private theorem v35 : valid (row [41, 80, 101, 156, 159, 161, 162, 163, 170]) := row_ok [41, 80, 101, 156, 159, 161, 162, 163, 170] (by decide +kernel)

private theorem v36 : valid (row [39, 78, 141, 153, 158, 161, 163, 165, 169]) := row_ok [39, 78, 141, 153, 158, 161, 163, 165, 169] (by decide +kernel)

private theorem v37 : valid (row [60, 81, 120, 155, 158, 160, 161, 162, 169]) := row_ok [60, 81, 120, 155, 158, 160, 161, 162, 169] (by decide +kernel)

private theorem v38 : valid (row [20, 40, 80, 156, 157, 158, 160, 163, 169]) := row_ok [20, 40, 80, 156, 157, 158, 160, 163, 169] (by decide +kernel)

private theorem v39 : valid (row [84, 104, 124, 156, 162, 165, 167, 168, 169]) := row_ok [84, 104, 124, 156, 162, 165, 167, 168, 169] (by decide +kernel)

private theorem v40 : valid (row [70, 81, 118, 140, 150, 155, 160, 162, 169]) := row_ok [70, 81, 118, 140, 150, 155, 160, 162, 169] (by decide +kernel)

private theorem v41 : valid (row [39, 78, 137, 148, 155, 156, 157, 159, 162]) := row_ok [39, 78, 137, 148, 155, 156, 157, 159, 162] (by decide +kernel)

private theorem v42 : valid (row [39, 78, 132, 140, 151, 156, 161, 163, 170]) := row_ok [39, 78, 132, 140, 151, 156, 161, 163, 170] (by decide +kernel)

private theorem v43 : valid (row [79, 120, 143, 155, 158, 161, 166, 167, 168]) := row_ok [79, 120, 143, 155, 158, 161, 166, 167, 168] (by decide +kernel)

private theorem v44 : valid (row [76, 115, 142, 147, 150, 152, 154, 158, 169]) := row_ok [76, 115, 142, 147, 150, 152, 154, 158, 169] (by decide +kernel)

private theorem v45 : valid (row [76, 120, 128, 136, 149, 152, 155, 161, 170]) := row_ok [76, 120, 128, 136, 149, 152, 155, 161, 170] (by decide +kernel)

private theorem v46 : valid (row [41, 80, 100, 152, 159, 160, 161, 163, 166]) := row_ok [41, 80, 100, 152, 159, 160, 161, 163, 166] (by decide +kernel)

private theorem v47 : valid (row [52, 83, 104, 124, 162, 165, 167, 168, 169]) := row_ok [52, 83, 104, 124, 162, 165, 167, 168, 169] (by decide +kernel)

private theorem v48 : valid (row [79, 119, 141, 153, 158, 159, 163, 165, 167]) := row_ok [79, 119, 141, 153, 158, 159, 163, 165, 167] (by decide +kernel)

private theorem v49 : valid (row [76, 120, 142, 153, 161, 163, 164, 165, 169]) := row_ok [76, 120, 142, 153, 161, 163, 164, 165, 169] (by decide +kernel)

private theorem v50 : valid (row [72, 83, 122, 144, 161, 165, 166, 167, 169]) := row_ok [72, 83, 122, 144, 161, 165, 166, 167, 169] (by decide +kernel)

private theorem v51 : valid (row [51, 82, 102, 122, 159, 162, 164, 165, 166]) := row_ok [51, 82, 102, 122, 159, 162, 164, 165, 166] (by decide +kernel)

private theorem v52 : valid (row [20, 40, 81, 152, 159, 160, 161, 163, 166]) := row_ok [20, 40, 81, 152, 159, 160, 161, 163, 166] (by decide +kernel)

private theorem v53 : valid (row [39, 80, 141, 152, 156, 158, 160, 163, 168]) := row_ok [39, 80, 141, 152, 156, 158, 160, 163, 168] (by decide +kernel)

private theorem v54 : valid (row [40, 83, 144, 156, 162, 163, 166, 168, 170]) := row_ok [40, 83, 144, 156, 162, 163, 166, 168, 170] (by decide +kernel)

private theorem v55 : valid (row [79, 118, 141, 152, 158, 162, 163, 164, 166]) := row_ok [79, 118, 141, 152, 158, 162, 163, 164, 166] (by decide +kernel)

private theorem v56 : valid (row [39, 78, 139, 151, 156, 159, 161, 163, 167]) := row_ok [39, 78, 139, 151, 156, 159, 161, 163, 167] (by decide +kernel)

private theorem v57 : valid (row [78, 118, 140, 154, 156, 158, 162, 163, 168]) := row_ok [78, 118, 140, 154, 156, 158, 162, 163, 168] (by decide +kernel)

private theorem v58 : valid (row [76, 120, 142, 153, 157, 159, 161, 164, 169]) := row_ok [76, 120, 142, 153, 157, 159, 161, 164, 169] (by decide +kernel)

private theorem v59 : valid (row [78, 118, 138, 154, 155, 156, 158, 161, 167]) := row_ok [78, 118, 138, 154, 155, 156, 158, 161, 167] (by decide +kernel)

private theorem v60 : valid (row [77, 120, 141, 152, 155, 162, 163, 164, 169]) := row_ok [77, 120, 141, 152, 155, 162, 163, 164, 169] (by decide +kernel)

private theorem v61 : valid (row [42, 62, 82, 155, 161, 164, 166, 167, 168]) := row_ok [42, 62, 82, 155, 161, 164, 166, 167, 168] (by decide +kernel)

private theorem v62 : valid (row [31, 62, 82, 124, 161, 164, 166, 167, 168]) := row_ok [31, 62, 82, 124, 161, 164, 166, 167, 168] (by decide +kernel)

private theorem v63 : valid (row [20, 41, 81, 156, 159, 161, 162, 163, 170]) := row_ok [20, 41, 81, 156, 159, 161, 162, 163, 170] (by decide +kernel)

private theorem v64 : valid (row [39, 78, 145, 156, 162, 166, 167, 168, 170]) := row_ok [39, 78, 145, 156, 162, 166, 167, 168, 170] (by decide +kernel)

private theorem v65 : valid (row [77, 119, 140, 151, 154, 161, 162, 163, 168]) := row_ok [77, 119, 140, 151, 154, 161, 162, 163, 168] (by decide +kernel)

private theorem v66 : valid (row [39, 78, 139, 153, 155, 156, 157, 161, 167]) := row_ok [39, 78, 139, 153, 155, 156, 157, 161, 167] (by decide +kernel)

private theorem v67 : valid (row [77, 121, 142, 154, 156, 162, 163, 166, 170]) := row_ok [77, 121, 142, 154, 156, 162, 163, 166, 170] (by decide +kernel)

private theorem v68 : valid (row [40, 79, 99, 150, 157, 158, 159, 161, 164]) := row_ok [40, 79, 99, 150, 157, 158, 159, 161, 164] (by decide +kernel)

private theorem v69 : valid (row [80, 121, 144, 153, 157, 162, 164, 167, 170]) := row_ok [80, 121, 144, 153, 157, 162, 164, 167, 170] (by decide +kernel)

private theorem v70 : valid (row [60, 82, 120, 131, 149, 158, 164, 167, 170]) := row_ok [60, 82, 120, 131, 149, 158, 164, 167, 170] (by decide +kernel)

private theorem v71 : valid (row [78, 119, 141, 155, 157, 159, 160, 163, 169]) := row_ok [78, 119, 141, 155, 157, 159, 160, 163, 169] (by decide +kernel)

private theorem v72 : valid (row [79, 122, 145, 157, 160, 163, 168, 169, 170]) := row_ok [79, 122, 145, 157, 160, 163, 168, 169, 170] (by decide +kernel)

private theorem v73 : valid (row [77, 118, 139, 153, 154, 157, 160, 162, 167]) := row_ok [77, 118, 139, 153, 154, 157, 160, 162, 167] (by decide +kernel)

private theorem v74 : valid (row [40, 80, 141, 155, 157, 159, 162, 163, 169]) := row_ok [40, 80, 141, 155, 157, 159, 162, 163, 169] (by decide +kernel)

private theorem v75 : valid (row [81, 122, 144, 155, 157, 162, 166, 167, 170]) := row_ok [81, 122, 144, 155, 157, 162, 166, 167, 170] (by decide +kernel)

private theorem v76 : valid (row [77, 119, 140, 154, 155, 158, 161, 163, 168]) := row_ok [77, 119, 140, 154, 155, 158, 161, 163, 168] (by decide +kernel)

private theorem v77 : valid (row [62, 79, 110, 124, 147, 158, 168, 169, 170]) := row_ok [62, 79, 110, 124, 147, 158, 168, 169, 170] (by decide +kernel)

private theorem v78 : valid (row [20, 40, 80, 154, 157, 159, 160, 161, 168]) := row_ok [20, 40, 80, 154, 157, 159, 160, 161, 168] (by decide +kernel)

private theorem v79 : valid (row [77, 117, 137, 148, 154, 157, 159, 160, 161]) := row_ok [77, 117, 137, 148, 154, 157, 159, 160, 161] (by decide +kernel)

private theorem v80 : valid (row [42, 73, 84, 104, 163, 166, 168, 169, 170]) := row_ok [42, 73, 84, 104, 163, 166, 168, 169, 170] (by decide +kernel)

private theorem v81 : valid (row [20, 40, 80, 151, 157, 160, 162, 163, 164]) := row_ok [20, 40, 80, 151, 157, 160, 162, 163, 164] (by decide +kernel)

private theorem v82 : valid (row [76, 119, 139, 153, 156, 158, 159, 160, 167]) := row_ok [76, 119, 139, 153, 156, 158, 159, 160, 167] (by decide +kernel)

private theorem v83 : valid (row [78, 120, 140, 156, 157, 158, 160, 163, 169]) := row_ok [78, 120, 140, 156, 157, 158, 160, 163, 169] (by decide +kernel)

private theorem v84 : valid (row [77, 118, 139, 153, 154, 155, 160, 164, 167]) := row_ok [77, 118, 139, 153, 154, 155, 160, 164, 167] (by decide +kernel)

private theorem v85 : valid (row [39, 78, 142, 153, 159, 163, 164, 165, 167]) := row_ok [39, 78, 142, 153, 159, 163, 164, 165, 167] (by decide +kernel)

private theorem v86 : valid (row [80, 121, 142, 156, 157, 160, 163, 165, 170]) := row_ok [80, 121, 142, 156, 157, 160, 163, 165, 170] (by decide +kernel)

private theorem v87 : valid (row [77, 121, 142, 153, 156, 163, 164, 165, 170]) := row_ok [77, 121, 142, 153, 156, 163, 164, 165, 170] (by decide +kernel)

private theorem v88 : valid (row [77, 116, 137, 151, 154, 156, 157, 158, 165]) := row_ok [77, 116, 137, 151, 154, 156, 157, 158, 165] (by decide +kernel)

private theorem v89 : valid (row [81, 84, 103, 125, 156, 162, 166, 168, 170]) := row_ok [81, 84, 103, 125, 156, 162, 166, 168, 170] (by decide +kernel)

private theorem v90 : valid (row [39, 78, 143, 154, 158, 160, 162, 165, 170]) := row_ok [39, 78, 143, 154, 158, 160, 162, 165, 170] (by decide +kernel)

private theorem v91 : valid (row [80, 119, 142, 150, 151, 158, 160, 165, 170]) := row_ok [80, 119, 142, 150, 151, 158, 160, 165, 170] (by decide +kernel)

private theorem v92 : valid (row [81, 123, 143, 156, 162, 165, 167, 168, 169]) := row_ok [81, 123, 143, 156, 162, 165, 167, 168, 169] (by decide +kernel)

private theorem v93 : valid (row [80, 121, 142, 155, 160, 162, 165, 168, 169]) := row_ok [80, 121, 142, 155, 160, 162, 165, 168, 169] (by decide +kernel)

private theorem v94 : valid (row [40, 80, 141, 153, 159, 160, 163, 165, 167]) := row_ok [40, 80, 141, 153, 159, 160, 163, 165, 167] (by decide +kernel)

private theorem v95 : valid (row [78, 119, 139, 155, 156, 157, 159, 162, 168]) := row_ok [78, 119, 139, 155, 156, 157, 159, 162, 168] (by decide +kernel)

private theorem v96 : valid (row [77, 117, 138, 152, 154, 156, 159, 160, 166]) := row_ok [77, 117, 138, 152, 154, 156, 159, 160, 166] (by decide +kernel)

private theorem v97 : valid (row [40, 79, 99, 153, 156, 158, 159, 160, 167]) := row_ok [40, 79, 99, 153, 156, 158, 159, 160, 167] (by decide +kernel)

private theorem v98 : valid (row [76, 115, 137, 148, 152, 154, 156, 159, 164]) := row_ok [76, 115, 137, 148, 152, 154, 156, 159, 164] (by decide +kernel)

private theorem v99 : valid (row [41, 61, 81, 155, 162, 163, 164, 166, 169]) := row_ok [41, 61, 81, 155, 162, 163, 164, 166, 169] (by decide +kernel)

private theorem v100 : valid (row [20, 80, 123, 155, 162, 163, 164, 166, 169]) := row_ok [20, 80, 123, 155, 162, 163, 164, 166, 169] (by decide +kernel)

private theorem v101 : valid (row [31, 62, 82, 124, 162, 163, 164, 166, 169]) := row_ok [31, 62, 82, 124, 162, 163, 164, 166, 169] (by decide +kernel)

private theorem v102 : valid (row [76, 116, 136, 150, 153, 155, 156, 157, 164]) := row_ok [76, 116, 136, 150, 153, 155, 156, 157, 164] (by decide +kernel)

private theorem v103 : valid (row [79, 119, 139, 155, 156, 157, 159, 162, 168]) := row_ok [79, 119, 139, 155, 156, 157, 159, 162, 168] (by decide +kernel)

private theorem v104 : valid (row [20, 80, 122, 153, 159, 162, 164, 165, 166]) := row_ok [20, 80, 122, 153, 159, 162, 164, 165, 166] (by decide +kernel)

private theorem v105 : valid (row [20, 79, 120, 151, 158, 159, 160, 162, 165]) := row_ok [20, 79, 120, 151, 158, 159, 160, 162, 165] (by decide +kernel)

private theorem v106 : valid (row [80, 121, 144, 155, 157, 162, 166, 167, 170]) := row_ok [80, 121, 144, 155, 157, 162, 166, 167, 170] (by decide +kernel)

private theorem v107 : valid (row [39, 78, 138, 152, 155, 157, 158, 159, 166]) := row_ok [39, 78, 138, 152, 155, 157, 158, 159, 166] (by decide +kernel)

private theorem v108 : valid (row [59, 79, 118, 152, 155, 157, 158, 159, 166]) := row_ok [59, 79, 118, 152, 155, 157, 158, 159, 166] (by decide +kernel)

private theorem v109 : valid (row [79, 119, 141, 153, 154, 159, 163, 165, 167]) := row_ok [79, 119, 141, 153, 154, 159, 163, 165, 167] (by decide +kernel)

private theorem v110 : valid (row [52, 84, 104, 124, 163, 164, 165, 167, 170]) := row_ok [52, 84, 104, 124, 163, 164, 165, 167, 170] (by decide +kernel)

private theorem v111 : valid (row [79, 99, 119, 153, 156, 158, 159, 160, 167]) := row_ok [79, 99, 119, 153, 156, 158, 159, 160, 167] (by decide +kernel)

private theorem v112 : valid (row [81, 121, 143, 155, 158, 161, 165, 167, 169]) := row_ok [81, 121, 143, 155, 158, 161, 165, 167, 169] (by decide +kernel)

private theorem v113 : valid (row [80, 124, 145, 156, 163, 164, 165, 167, 170]) := row_ok [80, 124, 145, 156, 163, 164, 165, 167, 170] (by decide +kernel)

private theorem v114 : valid (row [20, 40, 81, 156, 163, 164, 165, 167, 170]) := row_ok [20, 40, 81, 156, 163, 164, 165, 167, 170] (by decide +kernel)

private theorem v115 : valid (row [77, 121, 141, 152, 158, 161, 163, 164, 165]) := row_ok [77, 121, 141, 152, 158, 161, 163, 164, 165] (by decide +kernel)

private theorem v116 : valid (row [77, 117, 139, 151, 154, 157, 161, 163, 165]) := row_ok [77, 117, 139, 151, 154, 157, 161, 163, 165] (by decide +kernel)

private theorem v117 : valid (row [40, 80, 143, 155, 160, 161, 165, 167, 169]) := row_ok [40, 80, 143, 155, 160, 161, 165, 167, 169] (by decide +kernel)

private theorem v118 : valid (row [39, 78, 141, 148, 156, 160, 164, 165, 170]) := row_ok [39, 78, 141, 148, 156, 160, 164, 165, 170] (by decide +kernel)

private theorem v119 : valid (row [77, 119, 140, 152, 154, 160, 161, 164, 168]) := row_ok [77, 119, 140, 152, 154, 160, 161, 164, 168] (by decide +kernel)

private theorem v120 : valid (row [83, 103, 123, 155, 161, 164, 166, 167, 168]) := row_ok [83, 103, 123, 155, 161, 164, 166, 167, 168] (by decide +kernel)

private theorem v121 : valid (row [39, 78, 139, 150, 157, 158, 159, 161, 164]) := row_ok [39, 78, 139, 150, 157, 158, 159, 161, 164] (by decide +kernel)

private theorem v122 : valid (row [77, 121, 142, 154, 156, 159, 163, 169, 170]) := row_ok [77, 121, 142, 154, 156, 159, 163, 169, 170] (by decide +kernel)

private theorem v123 : valid (row [77, 119, 140, 150, 154, 160, 161, 166, 168]) := row_ok [77, 119, 140, 150, 154, 160, 161, 166, 168] (by decide +kernel)

private theorem v124 : valid (row [79, 118, 141, 149, 150, 157, 159, 164, 169]) := row_ok [79, 118, 141, 149, 150, 157, 159, 164, 169] (by decide +kernel)

private theorem v125 : valid (row [20, 40, 80, 151, 154, 160, 167, 168, 169]) := row_ok [20, 40, 80, 151, 154, 160, 167, 168, 169] (by decide +kernel)

private theorem v126 : valid (row [78, 119, 141, 155, 156, 157, 159, 163, 169]) := row_ok [78, 119, 141, 155, 156, 157, 159, 163, 169] (by decide +kernel)

private theorem v127 : valid (row [39, 78, 145, 146, 147, 156, 163, 166, 170]) := row_ok [39, 78, 145, 146, 147, 156, 163, 166, 170] (by decide +kernel)

private theorem v128 : valid (row [77, 119, 140, 145, 154, 161, 164, 167, 168]) := row_ok [77, 119, 140, 145, 154, 161, 164, 167, 168] (by decide +kernel)

private theorem v129 : valid (row [40, 80, 143, 155, 161, 164, 165, 167, 169]) := row_ok [40, 80, 143, 155, 161, 164, 165, 167, 169] (by decide +kernel)

private theorem v130 : valid (row [20, 81, 121, 157, 158, 159, 161, 164, 170]) := row_ok [20, 81, 121, 157, 158, 159, 161, 164, 170] (by decide +kernel)

private theorem v131 : valid (row [77, 119, 140, 146, 154, 161, 164, 166, 168]) := row_ok [77, 119, 140, 146, 154, 161, 164, 166, 168] (by decide +kernel)

private theorem v132 : valid (row [39, 78, 139, 150, 154, 156, 158, 161, 166]) := row_ok [39, 78, 139, 150, 154, 156, 158, 161, 166] (by decide +kernel)

private theorem v133 : valid (row [39, 78, 141, 155, 157, 158, 159, 163, 169]) := row_ok [39, 78, 141, 155, 157, 158, 159, 163, 169] (by decide +kernel)

private theorem v134 : valid (row [77, 121, 142, 150, 156, 163, 165, 167, 170]) := row_ok [77, 121, 142, 150, 156, 163, 165, 167, 170] (by decide +kernel)

private theorem v135 : valid (row [39, 78, 140, 148, 149, 156, 158, 163, 168]) := row_ok [39, 78, 140, 148, 149, 156, 158, 163, 168] (by decide +kernel)

private theorem v136 : valid (row [41, 81, 142, 153, 160, 161, 162, 164, 167]) := row_ok [41, 81, 142, 153, 160, 161, 162, 164, 167] (by decide +kernel)

private theorem v137 : valid (row [61, 82, 122, 155, 161, 162, 165, 167, 169]) := row_ok [61, 82, 122, 155, 161, 162, 165, 167, 169] (by decide +kernel)

private theorem v138 : valid (row [81, 123, 144, 155, 162, 165, 167, 168, 169]) := row_ok [81, 123, 144, 155, 162, 165, 167, 168, 169] (by decide +kernel)

private theorem v139 : valid (row [77, 119, 140, 149, 154, 161, 162, 165, 168]) := row_ok [77, 119, 140, 149, 154, 161, 162, 165, 168] (by decide +kernel)

private theorem v140 : valid (row [39, 78, 141, 155, 158, 160, 161, 162, 169]) := row_ok [39, 78, 141, 155, 158, 160, 161, 162, 169] (by decide +kernel)

private theorem v141 : valid (row [79, 119, 140, 155, 158, 160, 161, 162, 169]) := row_ok [79, 119, 140, 155, 158, 160, 161, 162, 169] (by decide +kernel)

private theorem v142 : valid (row [79, 119, 140, 152, 158, 159, 162, 164, 166]) := row_ok [79, 119, 140, 152, 158, 159, 162, 164, 166] (by decide +kernel)

private theorem v143 : valid (row [39, 78, 124, 142, 156, 159, 161, 162, 170]) := row_ok [39, 78, 124, 142, 156, 159, 161, 162, 170] (by decide +kernel)

private theorem v144 : valid (row [40, 80, 144, 156, 161, 162, 166, 168, 170]) := row_ok [40, 80, 144, 156, 161, 162, 166, 168, 170] (by decide +kernel)

private theorem v145 : valid (row [39, 78, 139, 146, 156, 161, 162, 166, 170]) := row_ok [39, 78, 139, 146, 156, 161, 162, 166, 170] (by decide +kernel)

private theorem v146 : valid (row [77, 119, 140, 150, 154, 159, 161, 167, 168]) := row_ok [77, 119, 140, 150, 154, 159, 161, 167, 168] (by decide +kernel)

private theorem v147 : valid (row [77, 119, 140, 153, 154, 159, 161, 164, 168]) := row_ok [77, 119, 140, 153, 154, 159, 161, 164, 168] (by decide +kernel)

private theorem v148 : valid (row [77, 120, 141, 154, 155, 158, 162, 167, 169]) := row_ok [77, 120, 141, 154, 155, 158, 162, 167, 169] (by decide +kernel)

private theorem v149 : valid (row [77, 120, 143, 154, 162, 164, 165, 166, 170]) := row_ok [77, 120, 143, 154, 162, 164, 165, 166, 170] (by decide +kernel)

private theorem v150 : valid (row [77, 122, 142, 153, 159, 162, 164, 165, 166]) := row_ok [77, 122, 142, 153, 159, 162, 164, 165, 166] (by decide +kernel)

private theorem v151 : valid (row [79, 118, 140, 154, 156, 157, 158, 162, 168]) := row_ok [79, 118, 140, 154, 156, 157, 158, 162, 168] (by decide +kernel)

private theorem v152 : valid (row [39, 78, 137, 151, 154, 156, 157, 158, 165]) := row_ok [39, 78, 137, 151, 154, 156, 157, 158, 165] (by decide +kernel)

private theorem v153 : valid (row [39, 80, 142, 156, 158, 159, 160, 164, 170]) := row_ok [39, 80, 142, 156, 158, 159, 160, 164, 170] (by decide +kernel)

private theorem v154 : valid (row [1, 40, 80, 142, 156, 158, 160, 164, 170]) := row_ok [1, 40, 80, 142, 156, 158, 160, 164, 170] (by decide +kernel)

private theorem v155 : valid (row [77, 120, 142, 154, 157, 160, 164, 166, 168]) := row_ok [77, 120, 142, 154, 157, 160, 164, 166, 168] (by decide +kernel)

private theorem v156 : valid (row [3, 80, 120, 142, 154, 160, 164, 166, 168]) := row_ok [3, 80, 120, 142, 154, 160, 164, 166, 168] (by decide +kernel)

private theorem v157 : valid (row [60, 80, 120, 143, 154, 160, 165, 166, 167]) := row_ok [60, 80, 120, 143, 154, 160, 165, 166, 167] (by decide +kernel)

private theorem v158 : valid (row [77, 119, 140, 153, 154, 157, 161, 166, 168]) := row_ok [77, 119, 140, 153, 154, 157, 161, 166, 168] (by decide +kernel)

private theorem v159 : valid (row [77, 119, 140, 148, 154, 158, 161, 168, 170]) := row_ok [77, 119, 140, 148, 154, 158, 161, 168, 170] (by decide +kernel)

private theorem v160 : valid (row [81, 121, 143, 154, 155, 161, 165, 167, 169]) := row_ok [81, 121, 143, 154, 155, 161, 165, 167, 169] (by decide +kernel)

private theorem case0 : Goal {154,158,168,156,164,160,165,161,162,163} ∅ := by
  apply block (addRow v6 (addRow v5 (addRow v4 (addRow v3 (addRow v2 (addRow v1 (addRow v0 emptyRows))))))); decide +kernel

private theorem case1 : Goal {169,158,168,156,164,160,165,161,162,163} {154} := by
  apply block (addRow v12 (addRow v11 (addRow v10 (addRow v9 (addRow v8 (addRow v7 emptyRows)))))); decide +kernel

private theorem case2 : Goal {158,168,156,164,160,165,161,162,163} {169,154} := by
  apply block (addRow v14 (addRow v13 (addRow v11 (addRow v8 (addRow v7 emptyRows))))); decide +kernel

private theorem case3 : Goal {158,168,156,164,160,165,161,162,163} {154} := by
  exact splitOn 169 case1 case2

private theorem case4 : Goal {158,168,156,164,160,165,161,162,163} ∅ := by
  exact splitOn 154 case0 case3

private theorem case5 : Goal {168,156,164,160,165,161,162,163} {158} := by
  apply block (addRow v13 (addRow v17 (addRow v16 (addRow v15 (addRow v8 (addRow v1 emptyRows)))))); decide +kernel

private theorem case6 : Goal {168,156,164,160,165,161,162,163} ∅ := by
  exact splitOn 158 case4 case5

private theorem case7 : Goal {158,156,164,160,165,161,162,163} {168} := by
  apply block (addRow v20 (addRow v19 (addRow v13 (addRow v11 (addRow v18 (addRow v7 emptyRows)))))); decide +kernel

private theorem case8 : Goal {156,164,160,165,161,162,163} {158,168} := by
  apply block (addRow v23 (addRow v22 (addRow v21 (addRow v5 (addRow v15 emptyRows))))); decide +kernel

private theorem case9 : Goal {156,164,160,165,161,162,163} {168} := by
  exact splitOn 158 case7 case8

private theorem case10 : Goal {156,164,160,165,161,162,163} ∅ := by
  exact splitOn 168 case6 case9

private theorem case11 : Goal {168,166,154,164,160,165,161,162,163} {156} := by
  apply block (addRow v26 (addRow v20 (addRow v8 (addRow v25 (addRow v1 (addRow v24 emptyRows)))))); decide +kernel

private theorem case12 : Goal {166,154,164,160,165,161,162,163} {168,156} := by
  apply block (addRow v20 (addRow v21 (addRow v18 (addRow v28 (addRow v27 emptyRows))))); decide +kernel

private theorem case13 : Goal {166,154,164,160,165,161,162,163} {156} := by
  exact splitOn 168 case11 case12

private theorem case14 : Goal {169,154,164,160,165,161,162,163} {166,156} := by
  apply block (addRow v26 (addRow v18 (addRow v13 (addRow v29 (addRow v1 emptyRows))))); decide +kernel

private theorem case15 : Goal {154,164,160,165,161,162,163} {169,166,156} := by
  apply block (addRow v21 (addRow v18 (addRow v13 (addRow v1 emptyRows)))); decide +kernel

private theorem case16 : Goal {154,164,160,165,161,162,163} {166,156} := by
  exact splitOn 169 case14 case15

private theorem case17 : Goal {154,164,160,165,161,162,163} {156} := by
  exact splitOn 166 case13 case16

private theorem case18 : Goal {164,160,165,161,162,163} {154,156} := by
  apply block (addRow v10 (addRow v22 (addRow v21 (addRow v13 (addRow v8 emptyRows))))); decide +kernel

private theorem case19 : Goal {164,160,165,161,162,163} {156} := by
  exact splitOn 154 case17 case18

private theorem case20 : Goal {164,160,165,161,162,163} ∅ := by
  exact splitOn 156 case10 case19

private theorem case21 : Goal {168,158,154,156,160,165,161,162,163} {164} := by
  apply block (addRow v6 (addRow v4 (addRow v3 (addRow v2 (addRow v1 (addRow v0 emptyRows)))))); decide +kernel

private theorem case22 : Goal {158,154,156,160,165,161,162,163} {168,164} := by
  apply block (addRow v32 (addRow v31 (addRow v11 (addRow v6 (addRow v30 emptyRows))))); decide +kernel

private theorem case23 : Goal {158,154,156,160,165,161,162,163} {164} := by
  exact splitOn 168 case21 case22

private theorem case24 : Goal {154,156,160,165,161,162,163} {158,164} := by
  apply block (addRow v23 (addRow v32 (addRow v34 (addRow v33 (addRow v1 emptyRows))))); decide +kernel

private theorem case25 : Goal {154,156,160,165,161,162,163} {164} := by
  exact splitOn 158 case23 case24

private theorem case26 : Goal {159,158,169,156,160,165,161,162,163} {154,164} := by
  apply block (addRow v9 (addRow v36 (addRow v19 (addRow v35 (addRow v31 emptyRows))))); decide +kernel

private theorem case27 : Goal {158,169,156,160,165,161,162,163} {159,154,164} := by
  apply block (addRow v39 (addRow v38 (addRow v32 (addRow v37 emptyRows)))); decide +kernel

private theorem case28 : Goal {158,169,156,160,165,161,162,163} {154,164} := by
  exact splitOn 159 case26 case27

private theorem case29 : Goal {169,156,160,165,161,162,163} {158,154,164} := by
  apply block (addRow v40 (addRow v35 (addRow v9 (addRow v32 emptyRows)))); decide +kernel

private theorem case30 : Goal {169,156,160,165,161,162,163} {154,164} := by
  exact splitOn 158 case28 case29

private theorem case31 : Goal {159,156,160,165,161,162,163} {169,154,164} := by
  apply block (addRow v41 (addRow v31 (addRow v19 (addRow v35 emptyRows)))); decide +kernel

private theorem case32 : Goal {170,156,160,165,161,162,163} {159,169,154,164} := by
  apply block (addRow v42 (addRow v16 (addRow v33 emptyRows))); decide +kernel

private theorem case33 : Goal {156,160,165,161,162,163} {170,159,169,154,164} := by
  apply block (addRow v43 (addRow v26 emptyRows)); decide +kernel

private theorem case34 : Goal {156,160,165,161,162,163} {159,169,154,164} := by
  exact splitOn 170 case32 case33

private theorem case35 : Goal {156,160,165,161,162,163} {169,154,164} := by
  exact splitOn 159 case31 case34

private theorem case36 : Goal {156,160,165,161,162,163} {154,164} := by
  exact splitOn 169 case30 case35

private theorem case37 : Goal {156,160,165,161,162,163} {164} := by
  exact splitOn 154 case25 case36

private theorem case38 : Goal {169,154,160,165,161,162,163} {156,164} := by
  apply block (addRow v44 (addRow v34 (addRow v26 (addRow v29 (addRow v1 emptyRows))))); decide +kernel

private theorem case39 : Goal {154,160,165,161,162,163} {169,156,164} := by
  apply block (addRow v45 (addRow v34 (addRow v26 (addRow v1 emptyRows)))); decide +kernel

private theorem case40 : Goal {154,160,165,161,162,163} {156,164} := by
  exact splitOn 169 case38 case39

private theorem case41 : Goal {169,160,165,161,162,163} {154,156,164} := by
  apply block (addRow v47 (addRow v46 (addRow v26 (addRow v37 emptyRows)))); decide +kernel

private theorem case42 : Goal {158,159,160,165,161,162,163} {169,154,156,164} := by
  apply block (addRow v48 (addRow v46 (addRow v31 emptyRows))); decide +kernel

private theorem case43 : Goal {159,160,165,161,162,163} {158,169,154,156,164} := by
  apply block (addRow v26 (addRow v46 emptyRows)); decide +kernel

private theorem case44 : Goal {159,160,165,161,162,163} {169,154,156,164} := by
  exact splitOn 158 case42 case43

private theorem case45 : Goal {160,165,161,162,163} {159,169,154,156,164} := by
  apply block (addRow v45 (addRow v26 emptyRows)); decide +kernel

private theorem case46 : Goal {160,165,161,162,163} {169,154,156,164} := by
  exact splitOn 159 case44 case45

private theorem case47 : Goal {160,165,161,162,163} {154,156,164} := by
  exact splitOn 169 case41 case46

private theorem case48 : Goal {160,165,161,162,163} {156,164} := by
  exact splitOn 154 case40 case47

private theorem case49 : Goal {160,165,161,162,163} {164} := by
  exact splitOn 156 case37 case48

private theorem case50 : Goal {160,165,161,162,163} ∅ := by
  exact splitOn 164 case20 case49

private theorem case51 : Goal {164,156,165,161,162,163} {160} := by
  apply block (addRow v49 (addRow v26 (addRow v19 (addRow v18 (addRow v5 (addRow v1 emptyRows)))))); decide +kernel

private theorem case52 : Goal {156,165,161,162,163} {164,160} := by
  apply block (addRow v45 (addRow v50 (addRow v26 (addRow v19 (addRow v1 emptyRows))))); decide +kernel

private theorem case53 : Goal {156,165,161,162,163} {160} := by
  exact splitOn 164 case51 case52

private theorem case54 : Goal {164,165,161,162,163} {156,160} := by
  apply block (addRow v51 (addRow v49 (addRow v26 (addRow v18 (addRow v1 emptyRows))))); decide +kernel

private theorem case55 : Goal {165,161,162,163} {164,156,160} := by
  apply block (addRow v45 (addRow v50 (addRow v26 (addRow v1 emptyRows)))); decide +kernel

private theorem case56 : Goal {165,161,162,163} {156,160} := by
  exact splitOn 164 case54 case55

private theorem case57 : Goal {165,161,162,163} {160} := by
  exact splitOn 156 case53 case56

private theorem case58 : Goal {165,161,162,163} ∅ := by
  exact splitOn 160 case50 case57

private theorem case59 : Goal {164,160,158,156,161,162,163} {165} := by
  apply block (addRow v52 (addRow v10 (addRow v13 (addRow v11 (addRow v0 (addRow v7 emptyRows)))))); decide +kernel

private theorem case60 : Goal {168,160,158,156,161,162,163} {164,165} := by
  apply block (addRow v37 (addRow v54 (addRow v11 (addRow v53 (addRow v0 emptyRows))))); decide +kernel

private theorem case61 : Goal {160,158,156,161,162,163} {168,164,165} := by
  apply block (addRow v6 (addRow v37 (addRow v35 (addRow v11 emptyRows)))); decide +kernel

private theorem case62 : Goal {160,158,156,161,162,163} {164,165} := by
  exact splitOn 168 case60 case61

private theorem case63 : Goal {160,158,156,161,162,163} {165} := by
  exact splitOn 164 case59 case62

private theorem case64 : Goal {155,168,166,158,156,161,162,163} {160,165} := by
  apply block (addRow v41 (addRow v20 (addRow v43 (addRow v0 (addRow v16 emptyRows))))); decide +kernel

private theorem case65 : Goal {168,166,158,156,161,162,163} {155,160,165} := by
  apply block (addRow v56 (addRow v55 (addRow v0 (addRow v16 emptyRows)))); decide +kernel

private theorem case66 : Goal {168,166,158,156,161,162,163} {160,165} := by
  exact splitOn 155 case64 case65

private theorem case67 : Goal {159,166,158,156,161,162,163} {168,160,165} := by
  apply block (addRow v41 (addRow v55 (addRow v19 (addRow v35 emptyRows)))); decide +kernel

private theorem case68 : Goal {166,158,156,161,162,163} {159,168,160,165} := by
  apply block (addRow v42 (addRow v55 (addRow v6 emptyRows))); decide +kernel

private theorem case69 : Goal {166,158,156,161,162,163} {168,160,165} := by
  exact splitOn 159 case67 case68

private theorem case70 : Goal {166,158,156,161,162,163} {160,165} := by
  exact splitOn 168 case66 case69

private theorem case71 : Goal {159,158,156,161,162,163} {166,160,165} := by
  apply block (addRow v58 (addRow v57 (addRow v19 (addRow v35 emptyRows)))); decide +kernel

private theorem case72 : Goal {154,158,156,161,162,163} {159,166,160,165} := by
  apply block (addRow v44 (addRow v59 (addRow v0 emptyRows))); decide +kernel

private theorem case73 : Goal {158,156,161,162,163} {154,159,166,160,165} := by
  apply block (addRow v60 (addRow v42 emptyRows)); decide +kernel

private theorem case74 : Goal {158,156,161,162,163} {159,166,160,165} := by
  exact splitOn 154 case72 case73

private theorem case75 : Goal {158,156,161,162,163} {166,160,165} := by
  exact splitOn 159 case71 case74

private theorem case76 : Goal {158,156,161,162,163} {160,165} := by
  exact splitOn 166 case70 case75

private theorem case77 : Goal {158,156,161,162,163} {165} := by
  exact splitOn 160 case63 case76

private theorem case78 : Goal {160,164,168,166,156,161,162,163} {158,165} := by
  apply block (addRow v21 (addRow v13 (addRow v15 (addRow v8 (addRow v16 emptyRows))))); decide +kernel

private theorem case79 : Goal {155,164,168,166,156,161,162,163} {160,158,165} := by
  apply block (addRow v19 (addRow v61 (addRow v20 (addRow v16 emptyRows)))); decide +kernel

private theorem case80 : Goal {164,168,166,156,161,162,163} {155,160,158,165} := by
  apply block (addRow v62 (addRow v19 (addRow v16 emptyRows))); decide +kernel

private theorem case81 : Goal {164,168,166,156,161,162,163} {160,158,165} := by
  exact splitOn 155 case79 case80

private theorem case82 : Goal {164,168,166,156,161,162,163} {158,165} := by
  exact splitOn 160 case78 case81

private theorem case83 : Goal {170,159,168,166,156,161,162,163} {164,158,165} := by
  apply block (addRow v64 (addRow v19 (addRow v63 (addRow v16 emptyRows)))); decide +kernel

private theorem case84 : Goal {159,168,166,156,161,162,163} {170,164,158,165} := by
  apply block (addRow v41 (addRow v46 (addRow v19 emptyRows))); decide +kernel

private theorem case85 : Goal {159,168,166,156,161,162,163} {164,158,165} := by
  exact splitOn 170 case83 case84

private theorem case86 : Goal {168,166,156,161,162,163} {159,164,158,165} := by
  apply block (addRow v66 (addRow v65 (addRow v16 emptyRows))); decide +kernel

private theorem case87 : Goal {168,166,156,161,162,163} {164,158,165} := by
  exact splitOn 159 case85 case86

private theorem case88 : Goal {168,166,156,161,162,163} {158,165} := by
  exact splitOn 164 case82 case87

private theorem case89 : Goal {159,164,166,156,161,162,163} {168,158,165} := by
  apply block (addRow v52 (addRow v20 (addRow v19 (addRow v35 emptyRows)))); decide +kernel

private theorem case90 : Goal {164,166,156,161,162,163} {159,168,158,165} := by
  apply block (addRow v67 (addRow v20 (addRow v15 emptyRows))); decide +kernel

private theorem case91 : Goal {164,166,156,161,162,163} {168,158,165} := by
  exact splitOn 159 case89 case90

private theorem case92 : Goal {159,166,156,161,162,163} {164,168,158,165} := by
  apply block (addRow v52 (addRow v19 (addRow v35 emptyRows))); decide +kernel

private theorem case93 : Goal {166,156,161,162,163} {159,164,168,158,165} := by
  apply block (addRow v66 (addRow v67 emptyRows)); decide +kernel

private theorem case94 : Goal {166,156,161,162,163} {164,168,158,165} := by
  exact splitOn 159 case92 case93

private theorem case95 : Goal {166,156,161,162,163} {168,158,165} := by
  exact splitOn 164 case91 case94

private theorem case96 : Goal {166,156,161,162,163} {158,165} := by
  exact splitOn 168 case88 case95

private theorem case97 : Goal {159,156,161,162,163} {166,158,165} := by
  apply block (addRow v13 (addRow v41 (addRow v19 (addRow v35 emptyRows)))); decide +kernel

private theorem case98 : Goal {156,161,162,163} {159,166,158,165} := by
  apply block (addRow v45 (addRow v65 (addRow v15 emptyRows))); decide +kernel

private theorem case99 : Goal {156,161,162,163} {166,158,165} := by
  exact splitOn 159 case97 case98

private theorem case100 : Goal {156,161,162,163} {158,165} := by
  exact splitOn 166 case96 case99

private theorem case101 : Goal {156,161,162,163} {165} := by
  exact splitOn 158 case77 case100

private theorem case102 : Goal {160,166,168,164,161,162,163} {156,165} := by
  apply block (addRow v68 (addRow v20 (addRow v13 (addRow v25 (addRow v8 emptyRows))))); decide +kernel

private theorem case103 : Goal {166,168,164,161,162,163} {160,156,165} := by
  apply block (addRow v69 (addRow v65 (addRow v55 (addRow v20 emptyRows)))); decide +kernel

private theorem case104 : Goal {166,168,164,161,162,163} {156,165} := by
  exact splitOn 160 case102 case103

private theorem case105 : Goal {160,168,164,161,162,163} {166,156,165} := by
  apply block (addRow v10 (addRow v21 (addRow v13 (addRow v8 emptyRows)))); decide +kernel

private theorem case106 : Goal {158,168,164,161,162,163} {160,166,156,165} := by
  apply block (addRow v70 (addRow v68 (addRow v65 emptyRows))); decide +kernel

private theorem case107 : Goal {168,164,161,162,163} {158,160,166,156,165} := by
  apply block (addRow v58 (addRow v65 emptyRows)); decide +kernel

private theorem case108 : Goal {168,164,161,162,163} {160,166,156,165} := by
  exact splitOn 158 case106 case107

private theorem case109 : Goal {168,164,161,162,163} {166,156,165} := by
  exact splitOn 160 case105 case108

private theorem case110 : Goal {168,164,161,162,163} {156,165} := by
  exact splitOn 166 case104 case109

private theorem case111 : Goal {155,164,161,162,163} {168,156,165} := by
  apply block (addRow v45 (addRow v68 (addRow v13 (addRow v20 emptyRows)))); decide +kernel

private theorem case112 : Goal {164,161,162,163} {155,168,156,165} := by
  apply block (addRow v58 (addRow v55 (addRow v13 emptyRows))); decide +kernel

private theorem case113 : Goal {164,161,162,163} {168,156,165} := by
  exact splitOn 155 case111 case112

private theorem case114 : Goal {164,161,162,163} {156,165} := by
  exact splitOn 168 case110 case113

private theorem case115 : Goal {160,157,169,155,161,162,163} {164,156,165} := by
  apply block (addRow v73 (addRow v72 (addRow v71 (addRow v37 emptyRows)))); decide +kernel

private theorem case116 : Goal {157,169,155,161,162,163} {160,164,156,165} := by
  apply block (addRow v75 (addRow v65 (addRow v74 emptyRows))); decide +kernel

private theorem case117 : Goal {157,169,155,161,162,163} {164,156,165} := by
  exact splitOn 160 case115 case116

private theorem case118 : Goal {168,158,169,155,161,162,163} {157,164,156,165} := by
  apply block (addRow v77 (addRow v76 (addRow v37 emptyRows))); decide +kernel

private theorem case119 : Goal {158,169,155,161,162,163} {168,157,164,156,165} := by
  apply block (addRow v44 (addRow v37 emptyRows)); decide +kernel

private theorem case120 : Goal {158,169,155,161,162,163} {157,164,156,165} := by
  exact splitOn 168 case118 case119

private theorem case121 : Goal {169,155,161,162,163} {158,157,164,156,165} := by
  apply block (addRow v45 (addRow v40 emptyRows)); decide +kernel

private theorem case122 : Goal {169,155,161,162,163} {157,164,156,165} := by
  exact splitOn 158 case120 case121

private theorem case123 : Goal {169,155,161,162,163} {164,156,165} := by
  exact splitOn 157 case117 case122

private theorem case124 : Goal {168,157,154,155,161,162,163} {169,164,156,165} := by
  apply block (addRow v43 (addRow v78 (addRow v65 emptyRows))); decide +kernel

private theorem case125 : Goal {157,154,155,161,162,163} {168,169,164,156,165} := by
  apply block (addRow v75 (addRow v79 emptyRows)); decide +kernel

private theorem case126 : Goal {157,154,155,161,162,163} {169,164,156,165} := by
  exact splitOn 168 case124 case125

private theorem case127 : Goal {154,155,161,162,163} {157,169,164,156,165} := by
  apply block (addRow v46 (addRow v65 emptyRows)); decide +kernel

private theorem case128 : Goal {154,155,161,162,163} {169,164,156,165} := by
  exact splitOn 157 case126 case127

private theorem case129 : Goal {166,155,161,162,163} {154,169,164,156,165} := by
  apply block (addRow v43 (addRow v46 emptyRows)); decide +kernel

private theorem case130 : Goal {155,161,162,163} {166,154,169,164,156,165} := by
  apply block (addRow v45 emptyRows); decide +kernel

private theorem case131 : Goal {155,161,162,163} {154,169,164,156,165} := by
  exact splitOn 166 case129 case130

private theorem case132 : Goal {155,161,162,163} {169,164,156,165} := by
  exact splitOn 154 case128 case131

private theorem case133 : Goal {155,161,162,163} {164,156,165} := by
  exact splitOn 169 case123 case132

private theorem case134 : Goal {154,168,161,162,163} {155,164,156,165} := by
  apply block (addRow v80 (addRow v78 (addRow v65 emptyRows))); decide +kernel

private theorem case135 : Goal {170,169,168,161,162,163} {154,155,164,156,165} := by
  apply block (addRow v80 (addRow v72 emptyRows)); decide +kernel

private theorem case136 : Goal {169,168,161,162,163} {170,154,155,164,156,165} := by
  apply block (addRow v46 emptyRows); decide +kernel

private theorem case137 : Goal {169,168,161,162,163} {154,155,164,156,165} := by
  exact splitOn 170 case135 case136

private theorem case138 : Goal {168,161,162,163} {169,154,155,164,156,165} := by
  apply block (addRow v46 emptyRows); decide +kernel

private theorem case139 : Goal {168,161,162,163} {154,155,164,156,165} := by
  exact splitOn 169 case137 case138

private theorem case140 : Goal {168,161,162,163} {155,164,156,165} := by
  exact splitOn 154 case134 case139

private theorem case141 : Goal {160,161,162,163} {168,155,164,156,165} := by
  apply block (addRow v73 (addRow v46 emptyRows)); decide +kernel

private theorem case142 : Goal {161,162,163} {160,168,155,164,156,165} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case143 : Goal {161,162,163} {168,155,164,156,165} := by
  exact splitOn 160 case141 case142

private theorem case144 : Goal {161,162,163} {155,164,156,165} := by
  exact splitOn 168 case140 case143

private theorem case145 : Goal {161,162,163} {164,156,165} := by
  exact splitOn 155 case133 case144

private theorem case146 : Goal {161,162,163} {156,165} := by
  exact splitOn 164 case114 case145

private theorem case147 : Goal {161,162,163} {165} := by
  exact splitOn 156 case101 case146

private theorem case148 : Goal {161,162,163} ∅ := by
  exact splitOn 165 case58 case147

private theorem case149 : Goal {166,158,164,165,160,156,162,163} {161} := by
  apply block (addRow v82 (addRow v20 (addRow v81 (addRow v24 (addRow v55 (addRow v7 emptyRows)))))); decide +kernel

private theorem case150 : Goal {170,158,164,165,160,156,162,163} {166,161} := by
  apply block (addRow v11 (addRow v8 (addRow v30 (addRow v5 (addRow v7 emptyRows))))); decide +kernel

private theorem case151 : Goal {169,158,164,165,160,156,162,163} {170,166,161} := by
  apply block (addRow v84 (addRow v14 (addRow v8 (addRow v83 emptyRows)))); decide +kernel

private theorem case152 : Goal {158,164,165,160,156,162,163} {169,170,166,161} := by
  apply block (addRow v31 (addRow v11 (addRow v8 emptyRows))); decide +kernel

private theorem case153 : Goal {158,164,165,160,156,162,163} {170,166,161} := by
  exact splitOn 169 case151 case152

private theorem case154 : Goal {158,164,165,160,156,162,163} {166,161} := by
  exact splitOn 170 case150 case153

private theorem case155 : Goal {158,164,165,160,156,162,163} {161} := by
  exact splitOn 166 case149 case154

private theorem case156 : Goal {167,166,164,165,160,156,162,163} {158,161} := by
  apply block (addRow v85 (addRow v21 (addRow v8 (addRow v28 (addRow v5 emptyRows))))); decide +kernel

private theorem case157 : Goal {166,164,165,160,156,162,163} {167,158,161} := by
  apply block (addRow v20 (addRow v21 (addRow v22 (addRow v16 emptyRows)))); decide +kernel

private theorem case158 : Goal {166,164,165,160,156,162,163} {158,161} := by
  exact splitOn 167 case156 case157

private theorem case159 : Goal {167,164,165,160,156,162,163} {166,158,161} := by
  apply block (addRow v85 (addRow v21 (addRow v8 (addRow v5 emptyRows)))); decide +kernel

private theorem case160 : Goal {157,164,165,160,156,162,163} {167,166,158,161} := by
  apply block (addRow v8 (addRow v86 (addRow v21 emptyRows))); decide +kernel

private theorem case161 : Goal {164,165,160,156,162,163} {157,167,166,158,161} := by
  apply block (addRow v87 (addRow v8 emptyRows)); decide +kernel

private theorem case162 : Goal {164,165,160,156,162,163} {167,166,158,161} := by
  exact splitOn 157 case160 case161

private theorem case163 : Goal {164,165,160,156,162,163} {166,158,161} := by
  exact splitOn 167 case159 case162

private theorem case164 : Goal {164,165,160,156,162,163} {158,161} := by
  exact splitOn 166 case158 case163

private theorem case165 : Goal {164,165,160,156,162,163} {161} := by
  exact splitOn 158 case155 case164

private theorem case166 : Goal {157,168,169,158,165,160,156,162,163} {164,161} := by
  apply block (addRow v88 (addRow v39 (addRow v72 (addRow v38 (addRow v83 emptyRows))))); decide +kernel

private theorem case167 : Goal {168,169,158,165,160,156,162,163} {157,164,161} := by
  apply block (addRow v89 (addRow v57 (addRow v53 (addRow v9 emptyRows)))); decide +kernel

private theorem case168 : Goal {168,169,158,165,160,156,162,163} {164,161} := by
  exact splitOn 157 case166 case167

private theorem case169 : Goal {159,169,158,165,160,156,162,163} {168,164,161} := by
  apply block (addRow v90 (addRow v82 (addRow v38 (addRow v31 emptyRows)))); decide +kernel

private theorem case170 : Goal {154,169,158,165,160,156,162,163} {159,168,164,161} := by
  apply block (addRow v11 (addRow v29 (addRow v30 emptyRows))); decide +kernel

private theorem case171 : Goal {169,158,165,160,156,162,163} {154,159,168,164,161} := by
  apply block (addRow v91 (addRow v83 emptyRows)); decide +kernel

private theorem case172 : Goal {169,158,165,160,156,162,163} {159,168,164,161} := by
  exact splitOn 154 case170 case171

private theorem case173 : Goal {169,158,165,160,156,162,163} {168,164,161} := by
  exact splitOn 159 case169 case172

private theorem case174 : Goal {169,158,165,160,156,162,163} {164,161} := by
  exact splitOn 168 case168 case173

private theorem case175 : Goal {158,165,160,156,162,163} {169,164,161} := by
  apply block (addRow v67 (addRow v31 (addRow v53 (addRow v11 emptyRows)))); decide +kernel

private theorem case176 : Goal {158,165,160,156,162,163} {164,161} := by
  exact splitOn 169 case174 case175

private theorem case177 : Goal {168,169,167,165,160,156,162,163} {158,164,161} := by
  apply block (addRow v93 (addRow v92 (addRow v39 (addRow v9 emptyRows)))); decide +kernel

private theorem case178 : Goal {169,167,165,160,156,162,163} {168,158,164,161} := by
  apply block (addRow v94 (addRow v28 (addRow v33 emptyRows))); decide +kernel

private theorem case179 : Goal {169,167,165,160,156,162,163} {158,164,161} := by
  exact splitOn 168 case177 case178

private theorem case180 : Goal {167,165,160,156,162,163} {169,158,164,161} := by
  apply block (addRow v94 (addRow v28 (addRow v33 emptyRows))); decide +kernel

private theorem case181 : Goal {167,165,160,156,162,163} {158,164,161} := by
  exact splitOn 169 case179 case180

private theorem case182 : Goal {170,165,160,156,162,163} {167,158,164,161} := by
  apply block (addRow v40 (addRow v16 (addRow v33 emptyRows))); decide +kernel

private theorem case183 : Goal {155,165,160,156,162,163} {170,167,158,164,161} := by
  apply block (addRow v95 (addRow v29 emptyRows)); decide +kernel

private theorem case184 : Goal {165,160,156,162,163} {155,170,167,158,164,161} := by
  apply block (addRow v96 emptyRows); decide +kernel

private theorem case185 : Goal {165,160,156,162,163} {170,167,158,164,161} := by
  exact splitOn 155 case183 case184

private theorem case186 : Goal {165,160,156,162,163} {167,158,164,161} := by
  exact splitOn 170 case182 case185

private theorem case187 : Goal {165,160,156,162,163} {158,164,161} := by
  exact splitOn 167 case181 case186

private theorem case188 : Goal {165,160,156,162,163} {164,161} := by
  exact splitOn 158 case176 case187

private theorem case189 : Goal {165,160,156,162,163} {161} := by
  exact splitOn 164 case165 case188

private theorem case190 : Goal {157,164,158,160,156,162,163} {165,161} := by
  apply block (addRow v20 (addRow v8 (addRow v81 (addRow v11 (addRow v7 emptyRows))))); decide +kernel

private theorem case191 : Goal {164,158,160,156,162,163} {157,165,161} := by
  apply block (addRow v97 (addRow v20 (addRow v8 (addRow v7 emptyRows)))); decide +kernel

private theorem case192 : Goal {164,158,160,156,162,163} {165,161} := by
  exact splitOn 157 case190 case191

private theorem case193 : Goal {158,160,156,162,163} {164,165,161} := by
  apply block (addRow v67 (addRow v82 (addRow v53 (addRow v11 emptyRows)))); decide +kernel

private theorem case194 : Goal {158,160,156,162,163} {165,161} := by
  exact splitOn 164 case192 case193

private theorem case195 : Goal {164,166,160,156,162,163} {158,165,161} := by
  apply block (addRow v98 (addRow v20 (addRow v21 (addRow v16 emptyRows)))); decide +kernel

private theorem case196 : Goal {166,160,156,162,163} {164,158,165,161} := by
  apply block (addRow v40 (addRow v96 (addRow v16 emptyRows))); decide +kernel

private theorem case197 : Goal {166,160,156,162,163} {158,165,161} := by
  exact splitOn 164 case195 case196

private theorem case198 : Goal {157,160,156,162,163} {166,158,165,161} := by
  apply block (addRow v41 (addRow v72 (addRow v21 emptyRows))); decide +kernel

private theorem case199 : Goal {160,156,162,163} {157,166,158,165,161} := by
  apply block (addRow v40 (addRow v8 emptyRows)); decide +kernel

private theorem case200 : Goal {160,156,162,163} {166,158,165,161} := by
  exact splitOn 157 case198 case199

private theorem case201 : Goal {160,156,162,163} {158,165,161} := by
  exact splitOn 166 case197 case200

private theorem case202 : Goal {160,156,162,163} {165,161} := by
  exact splitOn 158 case194 case201

private theorem case203 : Goal {160,156,162,163} {161} := by
  exact splitOn 165 case189 case202

private theorem case204 : Goal {170,166,164,156,162,163} {160,161} := by
  apply block (addRow v99 (addRow v55 (addRow v5 (addRow v67 (addRow v16 emptyRows))))); decide +kernel

private theorem case205 : Goal {155,169,159,166,164,156,162,163} {170,160,161} := by
  apply block (addRow v60 (addRow v100 (addRow v99 (addRow v20 emptyRows)))); decide +kernel

private theorem case206 : Goal {169,159,166,164,156,162,163} {155,170,160,161} := by
  apply block (addRow v22 (addRow v12 (addRow v101 emptyRows))); decide +kernel

private theorem case207 : Goal {169,159,166,164,156,162,163} {170,160,161} := by
  exact splitOn 155 case205 case206

private theorem case208 : Goal {159,166,164,156,162,163} {169,170,160,161} := by
  apply block (addRow v95 (addRow v55 (addRow v22 emptyRows))); decide +kernel

private theorem case209 : Goal {159,166,164,156,162,163} {170,160,161} := by
  exact splitOn 169 case207 case208

private theorem case210 : Goal {169,166,164,156,162,163} {159,170,160,161} := by
  apply block (addRow v9 (addRow v55 (addRow v20 emptyRows))); decide +kernel

private theorem case211 : Goal {166,164,156,162,163} {169,159,170,160,161} := by
  apply block (addRow v102 (addRow v55 emptyRows)); decide +kernel

private theorem case212 : Goal {166,164,156,162,163} {159,170,160,161} := by
  exact splitOn 169 case210 case211

private theorem case213 : Goal {166,164,156,162,163} {170,160,161} := by
  exact splitOn 159 case209 case212

private theorem case214 : Goal {166,164,156,162,163} {160,161} := by
  exact splitOn 170 case204 case213

private theorem case215 : Goal {167,165,164,156,162,163} {166,160,161} := by
  apply block (addRow v23 (addRow v85 (addRow v9 (addRow v5 emptyRows)))); decide +kernel

private theorem case216 : Goal {165,164,156,162,163} {167,166,160,161} := by
  apply block (addRow v74 (addRow v57 (addRow v87 emptyRows))); decide +kernel

private theorem case217 : Goal {165,164,156,162,163} {166,160,161} := by
  exact splitOn 167 case215 case216

private theorem case218 : Goal {164,156,162,163} {165,166,160,161} := by
  apply block (addRow v69 (addRow v60 (addRow v57 emptyRows))); decide +kernel

private theorem case219 : Goal {164,156,162,163} {166,160,161} := by
  exact splitOn 165 case217 case218

private theorem case220 : Goal {164,156,162,163} {160,161} := by
  exact splitOn 166 case214 case219

private theorem case221 : Goal {168,156,162,163} {164,160,161} := by
  apply block (addRow v103 (addRow v39 (addRow v57 (addRow v16 emptyRows)))); decide +kernel

private theorem case222 : Goal {159,157,155,156,162,163} {168,164,160,161} := by
  apply block (addRow v67 (addRow v74 (addRow v41 emptyRows))); decide +kernel

private theorem case223 : Goal {154,157,155,156,162,163} {159,168,164,160,161} := by
  apply block (addRow v23 (addRow v67 emptyRows)); decide +kernel

private theorem case224 : Goal {157,155,156,162,163} {154,159,168,164,160,161} := by
  apply block (addRow v75 emptyRows); decide +kernel

private theorem case225 : Goal {157,155,156,162,163} {159,168,164,160,161} := by
  exact splitOn 154 case223 case224

private theorem case226 : Goal {157,155,156,162,163} {168,164,160,161} := by
  exact splitOn 159 case222 case225

private theorem case227 : Goal {155,156,162,163} {157,168,164,160,161} := by
  apply block (addRow v48 (addRow v67 emptyRows)); decide +kernel

private theorem case228 : Goal {155,156,162,163} {168,164,160,161} := by
  exact splitOn 157 case226 case227

private theorem case229 : Goal {156,162,163} {155,168,164,160,161} := by
  apply block (addRow v48 (addRow v67 emptyRows)); decide +kernel

private theorem case230 : Goal {156,162,163} {168,164,160,161} := by
  exact splitOn 155 case228 case229

private theorem case231 : Goal {156,162,163} {164,160,161} := by
  exact splitOn 168 case221 case230

private theorem case232 : Goal {156,162,163} {160,161} := by
  exact splitOn 164 case220 case231

private theorem case233 : Goal {156,162,163} {161} := by
  exact splitOn 160 case203 case232

private theorem case234 : Goal {164,166,165,160,162,163} {156,161} := by
  apply block (addRow v104 (addRow v55 (addRow v20 (addRow v21 (addRow v24 emptyRows))))); decide +kernel

private theorem case235 : Goal {159,167,158,169,166,165,160,162,163} {164,156,161} := by
  apply block (addRow v47 (addRow v48 (addRow v34 (addRow v31 emptyRows)))); decide +kernel

private theorem case236 : Goal {154,167,158,169,166,165,160,162,163} {159,164,156,161} := by
  apply block (addRow v29 (addRow v34 (addRow v28 emptyRows))); decide +kernel

private theorem case237 : Goal {168,167,158,169,166,165,160,162,163} {154,159,164,156,161} := by
  apply block (addRow v47 (addRow v93 emptyRows)); decide +kernel

private theorem case238 : Goal {167,158,169,166,165,160,162,163} {168,154,159,164,156,161} := by
  apply block (addRow v40 emptyRows); decide +kernel

private theorem case239 : Goal {167,158,169,166,165,160,162,163} {154,159,164,156,161} := by
  exact splitOn 168 case237 case238

private theorem case240 : Goal {167,158,169,166,165,160,162,163} {159,164,156,161} := by
  exact splitOn 154 case236 case239

private theorem case241 : Goal {167,158,169,166,165,160,162,163} {164,156,161} := by
  exact splitOn 159 case235 case240

private theorem case242 : Goal {159,158,169,166,165,160,162,163} {167,164,156,161} := by
  apply block (addRow v71 (addRow v30 (addRow v31 emptyRows))); decide +kernel

private theorem case243 : Goal {158,169,166,165,160,162,163} {159,167,164,156,161} := by
  apply block (addRow v40 (addRow v30 emptyRows)); decide +kernel

private theorem case244 : Goal {158,169,166,165,160,162,163} {167,164,156,161} := by
  exact splitOn 159 case242 case243

private theorem case245 : Goal {158,169,166,165,160,162,163} {164,156,161} := by
  exact splitOn 167 case241 case244

private theorem case246 : Goal {155,167,169,166,165,160,162,163} {158,164,156,161} := by
  apply block (addRow v71 (addRow v93 (addRow v28 emptyRows))); decide +kernel

private theorem case247 : Goal {167,169,166,165,160,162,163} {155,158,164,156,161} := by
  apply block (addRow v47 (addRow v28 emptyRows)); decide +kernel

private theorem case248 : Goal {167,169,166,165,160,162,163} {158,164,156,161} := by
  exact splitOn 155 case246 case247

private theorem case249 : Goal {169,166,165,160,162,163} {167,158,164,156,161} := by
  apply block (addRow v72 (addRow v29 emptyRows)); decide +kernel

private theorem case250 : Goal {169,166,165,160,162,163} {158,164,156,161} := by
  exact splitOn 167 case248 case249

private theorem case251 : Goal {169,166,165,160,162,163} {164,156,161} := by
  exact splitOn 158 case245 case250

private theorem case252 : Goal {167,158,166,165,160,162,163} {169,164,156,161} := by
  apply block (addRow v106 (addRow v105 (addRow v28 emptyRows))); decide +kernel

private theorem case253 : Goal {158,166,165,160,162,163} {167,169,164,156,161} := by
  apply block (addRow v30 (addRow v31 emptyRows)); decide +kernel

private theorem case254 : Goal {158,166,165,160,162,163} {169,164,156,161} := by
  exact splitOn 167 case252 case253

private theorem case255 : Goal {167,166,165,160,162,163} {158,169,164,156,161} := by
  apply block (addRow v94 (addRow v28 emptyRows)); decide +kernel

private theorem case256 : Goal {166,165,160,162,163} {167,158,169,164,156,161} := by
  apply full; decide +kernel

private theorem case257 : Goal {166,165,160,162,163} {158,169,164,156,161} := by
  exact splitOn 167 case255 case256

private theorem case258 : Goal {166,165,160,162,163} {169,164,156,161} := by
  exact splitOn 158 case254 case257

private theorem case259 : Goal {166,165,160,162,163} {164,156,161} := by
  exact splitOn 169 case251 case258

private theorem case260 : Goal {166,165,160,162,163} {156,161} := by
  exact splitOn 164 case234 case259

private theorem case261 : Goal {159,141,158,169,165,160,162,163} {166,156,161} := by
  apply block (addRow v90 (addRow v74 (addRow v48 (addRow v31 emptyRows)))); decide +kernel

private theorem case262 : Goal {164,141,158,169,165,160,162,163} {159,166,156,161} := by
  apply block (addRow v81 (addRow v29 (addRow v8 emptyRows))); decide +kernel

private theorem case263 : Goal {141,158,169,165,160,162,163} {164,159,166,156,161} := by
  apply block (addRow v72 (addRow v29 emptyRows)); decide +kernel

private theorem case264 : Goal {141,158,169,165,160,162,163} {159,166,156,161} := by
  exact splitOn 164 case262 case263

private theorem case265 : Goal {141,158,169,165,160,162,163} {166,156,161} := by
  exact splitOn 159 case261 case264

private theorem case266 : Goal {158,169,165,160,162,163} {141,166,156,161} := by
  apply block (addRow v47 (addRow v30 (addRow v31 emptyRows))); decide +kernel

private theorem case267 : Goal {158,169,165,160,162,163} {166,156,161} := by
  exact splitOn 141 case265 case266

private theorem case268 : Goal {169,165,160,162,163} {158,166,156,161} := by
  apply block (addRow v85 (addRow v72 (addRow v29 emptyRows))); decide +kernel

private theorem case269 : Goal {169,165,160,162,163} {166,156,161} := by
  exact splitOn 158 case267 case268

private theorem case270 : Goal {165,160,162,163} {169,166,156,161} := by
  apply block (addRow v73 (addRow v31 (addRow v8 emptyRows))); decide +kernel

private theorem case271 : Goal {165,160,162,163} {166,156,161} := by
  exact splitOn 169 case269 case270

private theorem case272 : Goal {165,160,162,163} {156,161} := by
  exact splitOn 166 case260 case271

private theorem case273 : Goal {157,166,164,169,160,162,163} {165,156,161} := by
  apply block (addRow v69 (addRow v8 (addRow v20 (addRow v21 emptyRows)))); decide +kernel

private theorem case274 : Goal {166,164,169,160,162,163} {157,165,156,161} := by
  apply block (addRow v70 (addRow v8 (addRow v20 emptyRows))); decide +kernel

private theorem case275 : Goal {166,164,169,160,162,163} {165,156,161} := by
  exact splitOn 157 case273 case274

private theorem case276 : Goal {157,164,169,160,162,163} {166,165,156,161} := by
  apply block (addRow v69 (addRow v8 (addRow v21 emptyRows))); decide +kernel

private theorem case277 : Goal {164,169,160,162,163} {157,166,165,156,161} := by
  apply block (addRow v40 (addRow v8 emptyRows)); decide +kernel

private theorem case278 : Goal {164,169,160,162,163} {166,165,156,161} := by
  exact splitOn 157 case276 case277

private theorem case279 : Goal {164,169,160,162,163} {165,156,161} := by
  exact splitOn 166 case275 case278

private theorem case280 : Goal {157,169,160,162,163} {164,165,156,161} := by
  apply block (addRow v73 (addRow v71 (addRow v72 emptyRows))); decide +kernel

private theorem case281 : Goal {169,160,162,163} {157,164,165,156,161} := by
  apply block (addRow v80 (addRow v40 emptyRows)); decide +kernel

private theorem case282 : Goal {169,160,162,163} {164,165,156,161} := by
  exact splitOn 157 case280 case281

private theorem case283 : Goal {169,160,162,163} {165,156,161} := by
  exact splitOn 164 case279 case282

private theorem case284 : Goal {157,166,164,160,162,163} {169,165,156,161} := by
  apply block (addRow v69 (addRow v8 (addRow v21 emptyRows))); decide +kernel

private theorem case285 : Goal {166,164,160,162,163} {157,169,165,156,161} := by
  apply block (addRow v84 (addRow v8 emptyRows)); decide +kernel

private theorem case286 : Goal {166,164,160,162,163} {169,165,156,161} := by
  exact splitOn 157 case284 case285

private theorem case287 : Goal {164,160,162,163} {166,169,165,156,161} := by
  apply block (addRow v21 (addRow v8 emptyRows)); decide +kernel

private theorem case288 : Goal {164,160,162,163} {169,165,156,161} := by
  exact splitOn 166 case286 case287

private theorem case289 : Goal {157,160,162,163} {164,169,165,156,161} := by
  apply block (addRow v107 (addRow v73 emptyRows)); decide +kernel

private theorem case290 : Goal {160,162,163} {157,164,169,165,156,161} := by
  apply full; decide +kernel

private theorem case291 : Goal {160,162,163} {164,169,165,156,161} := by
  exact splitOn 157 case289 case290

private theorem case292 : Goal {160,162,163} {169,165,156,161} := by
  exact splitOn 164 case288 case291

private theorem case293 : Goal {160,162,163} {165,156,161} := by
  exact splitOn 169 case283 case292

private theorem case294 : Goal {160,162,163} {156,161} := by
  exact splitOn 165 case272 case293

private theorem case295 : Goal {169,164,166,162,163} {160,156,161} := by
  apply block (addRow v80 (addRow v22 (addRow v55 (addRow v20 emptyRows)))); decide +kernel

private theorem case296 : Goal {165,159,164,166,162,163} {169,160,156,161} := by
  apply block (addRow v55 (addRow v51 (addRow v22 emptyRows))); decide +kernel

private theorem case297 : Goal {159,164,166,162,163} {165,169,160,156,161} := by
  apply block (addRow v69 (addRow v55 emptyRows)); decide +kernel

private theorem case298 : Goal {159,164,166,162,163} {169,160,156,161} := by
  exact splitOn 165 case296 case297

private theorem case299 : Goal {164,166,162,163} {159,169,160,156,161} := by
  apply block (addRow v27 (addRow v55 emptyRows)); decide +kernel

private theorem case300 : Goal {164,166,162,163} {169,160,156,161} := by
  exact splitOn 159 case298 case299

private theorem case301 : Goal {164,166,162,163} {160,156,161} := by
  exact splitOn 169 case295 case300

private theorem case302 : Goal {169,166,162,163} {164,160,156,161} := by
  apply block (addRow v44 (addRow v74 (addRow v80 emptyRows))); decide +kernel

private theorem case303 : Goal {157,155,166,162,163} {169,164,160,156,161} := by
  apply block (addRow v108 (addRow v75 emptyRows)); decide +kernel

private theorem case304 : Goal {155,166,162,163} {157,169,164,160,156,161} := by
  apply block (addRow v48 emptyRows); decide +kernel

private theorem case305 : Goal {155,166,162,163} {169,164,160,156,161} := by
  exact splitOn 157 case303 case304

private theorem case306 : Goal {166,162,163} {155,169,164,160,156,161} := by
  apply block (addRow v48 emptyRows); decide +kernel

private theorem case307 : Goal {166,162,163} {169,164,160,156,161} := by
  exact splitOn 155 case305 case306

private theorem case308 : Goal {166,162,163} {164,160,156,161} := by
  exact splitOn 169 case302 case307

private theorem case309 : Goal {166,162,163} {160,156,161} := by
  exact splitOn 164 case301 case308

private theorem case310 : Goal {158,159,141,167,169,162,163} {166,160,156,161} := by
  apply block (addRow v44 (addRow v74 (addRow v48 emptyRows))); decide +kernel

private theorem case311 : Goal {159,141,167,169,162,163} {158,166,160,156,161} := by
  apply block (addRow v109 (addRow v74 emptyRows)); decide +kernel

private theorem case312 : Goal {159,141,167,169,162,163} {166,160,156,161} := by
  exact splitOn 158 case310 case311

private theorem case313 : Goal {141,167,169,162,163} {159,166,160,156,161} := by
  apply block (addRow v47 (addRow v60 emptyRows)); decide +kernel

private theorem case314 : Goal {141,167,169,162,163} {166,160,156,161} := by
  exact splitOn 159 case312 case313

private theorem case315 : Goal {167,169,162,163} {141,166,160,156,161} := by
  apply block (addRow v69 (addRow v47 emptyRows)); decide +kernel

private theorem case316 : Goal {167,169,162,163} {166,160,156,161} := by
  exact splitOn 141 case314 case315

private theorem case317 : Goal {169,162,163} {167,166,160,156,161} := by
  apply block (addRow v77 (addRow v60 emptyRows)); decide +kernel

private theorem case318 : Goal {169,162,163} {166,160,156,161} := by
  exact splitOn 167 case316 case317

private theorem case319 : Goal {164,153,167,162,163} {169,166,160,156,161} := by
  apply block (addRow v69 (addRow v85 emptyRows)); decide +kernel

private theorem case320 : Goal {153,167,162,163} {164,169,166,160,156,161} := by
  apply block (addRow v48 emptyRows); decide +kernel

private theorem case321 : Goal {153,167,162,163} {169,166,160,156,161} := by
  exact splitOn 164 case319 case320

private theorem case322 : Goal {167,162,163} {153,169,166,160,156,161} := by
  apply block (addRow v110 emptyRows); decide +kernel

private theorem case323 : Goal {167,162,163} {169,166,160,156,161} := by
  exact splitOn 153 case321 case322

private theorem case324 : Goal {162,163} {167,169,166,160,156,161} := by
  apply full; decide +kernel

private theorem case325 : Goal {162,163} {169,166,160,156,161} := by
  exact splitOn 167 case323 case324

private theorem case326 : Goal {162,163} {166,160,156,161} := by
  exact splitOn 169 case318 case325

private theorem case327 : Goal {162,163} {160,156,161} := by
  exact splitOn 166 case309 case326

private theorem case328 : Goal {162,163} {156,161} := by
  exact splitOn 160 case294 case327

private theorem case329 : Goal {162,163} {161} := by
  exact splitOn 156 case233 case328

private theorem case330 : Goal {162,163} ∅ := by
  exact splitOn 161 case148 case329

private theorem case331 : Goal {166,159,168,167,165,154,158,156,164,161,160,163} {162} := by
  apply block (addRow v111 (addRow v6 (addRow v5 (addRow v28 (addRow v25 (addRow v24 emptyRows)))))); decide +kernel

private theorem case332 : Goal {159,168,167,165,154,158,156,164,161,160,163} {166,162} := by
  apply block (addRow v112 (addRow v11 (addRow v82 (addRow v53 (addRow v7 emptyRows))))); decide +kernel

private theorem case333 : Goal {159,168,167,165,154,158,156,164,161,160,163} {162} := by
  exact splitOn 166 case331 case332

private theorem case334 : Goal {168,167,165,154,158,156,164,161,160,163} {159,162} := by
  apply block (addRow v11 (addRow v76 (addRow v53 (addRow v24 (addRow v7 emptyRows))))); decide +kernel

private theorem case335 : Goal {168,167,165,154,158,156,164,161,160,163} {162} := by
  exact splitOn 159 case333 case334

private theorem case336 : Goal {167,165,154,158,156,164,161,160,163} {168,162} := by
  apply block (addRow v82 (addRow v11 (addRow v28 (addRow v18 (addRow v7 emptyRows))))); decide +kernel

private theorem case337 : Goal {167,165,154,158,156,164,161,160,163} {162} := by
  exact splitOn 168 case335 case336

private theorem case338 : Goal {157,165,154,158,156,164,161,160,163} {167,162} := by
  apply block (addRow v24 (addRow v88 (addRow v18 (addRow v11 (addRow v7 emptyRows))))); decide +kernel

private theorem case339 : Goal {168,170,165,154,158,156,164,161,160,163} {157,167,162} := by
  apply block (addRow v76 (addRow v53 (addRow v24 (addRow v7 emptyRows)))); decide +kernel

private theorem case340 : Goal {170,165,154,158,156,164,161,160,163} {168,157,167,162} := by
  apply block (addRow v6 (addRow v18 (addRow v7 emptyRows))); decide +kernel

private theorem case341 : Goal {170,165,154,158,156,164,161,160,163} {157,167,162} := by
  exact splitOn 168 case339 case340

private theorem case342 : Goal {165,154,158,156,164,161,160,163} {170,157,167,162} := by
  apply block (addRow v32 (addRow v24 (addRow v18 emptyRows))); decide +kernel

private theorem case343 : Goal {165,154,158,156,164,161,160,163} {157,167,162} := by
  exact splitOn 170 case341 case342

private theorem case344 : Goal {165,154,158,156,164,161,160,163} {167,162} := by
  exact splitOn 157 case338 case343

private theorem case345 : Goal {165,154,158,156,164,161,160,163} {162} := by
  exact splitOn 167 case337 case344

private theorem case346 : Goal {168,154,158,156,164,161,160,163} {165,162} := by
  apply block (addRow v11 (addRow v6 (addRow v76 (addRow v53 (addRow v7 emptyRows))))); decide +kernel

private theorem case347 : Goal {157,159,154,158,156,164,161,160,163} {168,165,162} := by
  apply block (addRow v38 (addRow v79 (addRow v11 (addRow v7 emptyRows)))); decide +kernel

private theorem case348 : Goal {159,154,158,156,164,161,160,163} {157,168,165,162} := by
  apply block (addRow v111 (addRow v6 (addRow v7 emptyRows))); decide +kernel

private theorem case349 : Goal {159,154,158,156,164,161,160,163} {168,165,162} := by
  exact splitOn 157 case347 case348

private theorem case350 : Goal {154,158,156,164,161,160,163} {159,168,165,162} := by
  apply block (addRow v11 (addRow v6 (addRow v7 emptyRows))); decide +kernel

private theorem case351 : Goal {154,158,156,164,161,160,163} {168,165,162} := by
  exact splitOn 159 case349 case350

private theorem case352 : Goal {154,158,156,164,161,160,163} {165,162} := by
  exact splitOn 168 case346 case351

private theorem case353 : Goal {154,158,156,164,161,160,163} {162} := by
  exact splitOn 165 case345 case352

private theorem case354 : Goal {167,165,170,158,156,164,161,160,163} {154,162} := by
  apply block (addRow v115 (addRow v114 (addRow v113 (addRow v5 (addRow v7 emptyRows))))); decide +kernel

private theorem case355 : Goal {165,170,158,156,164,161,160,163} {167,154,162} := by
  apply block (addRow v80 (addRow v11 (addRow v18 (addRow v7 emptyRows)))); decide +kernel

private theorem case356 : Goal {165,170,158,156,164,161,160,163} {154,162} := by
  exact splitOn 167 case354 case355

private theorem case357 : Goal {170,158,156,164,161,160,163} {165,154,162} := by
  apply block (addRow v82 (addRow v53 (addRow v11 (addRow v7 emptyRows)))); decide +kernel

private theorem case358 : Goal {170,158,156,164,161,160,163} {154,162} := by
  exact splitOn 165 case356 case357

private theorem case359 : Goal {167,155,159,158,156,164,161,160,163} {170,154,162} := by
  apply block (addRow v112 (addRow v53 (addRow v11 (addRow v82 emptyRows)))); decide +kernel

private theorem case360 : Goal {155,159,158,156,164,161,160,163} {167,170,154,162} := by
  apply block (addRow v49 (addRow v53 (addRow v11 emptyRows))); decide +kernel

private theorem case361 : Goal {155,159,158,156,164,161,160,163} {170,154,162} := by
  exact splitOn 167 case359 case360

private theorem case362 : Goal {159,158,156,164,161,160,163} {155,170,154,162} := by
  apply block (addRow v82 (addRow v53 (addRow v11 emptyRows))); decide +kernel

private theorem case363 : Goal {159,158,156,164,161,160,163} {170,154,162} := by
  exact splitOn 155 case361 case362

private theorem case364 : Goal {158,156,164,161,160,163} {159,170,154,162} := by
  apply block (addRow v49 (addRow v53 (addRow v11 emptyRows))); decide +kernel

private theorem case365 : Goal {158,156,164,161,160,163} {170,154,162} := by
  exact splitOn 159 case363 case364

private theorem case366 : Goal {158,156,164,161,160,163} {154,162} := by
  exact splitOn 170 case358 case365

private theorem case367 : Goal {158,156,164,161,160,163} {162} := by
  exact splitOn 154 case353 case366

private theorem case368 : Goal {165,154,156,164,161,160,163} {158,162} := by
  apply block (addRow v98 (addRow v116 (addRow v32 (addRow v5 (addRow v24 emptyRows))))); decide +kernel

private theorem case369 : Goal {154,156,164,161,160,163} {165,158,162} := by
  apply block (addRow v84 (addRow v42 (addRow v98 (addRow v25 emptyRows)))); decide +kernel

private theorem case370 : Goal {154,156,164,161,160,163} {158,162} := by
  exact splitOn 165 case368 case369

private theorem case371 : Goal {170,167,165,156,164,161,160,163} {154,158,162} := by
  apply block (addRow v87 (addRow v114 (addRow v113 (addRow v5 emptyRows)))); decide +kernel

private theorem case372 : Goal {167,165,156,164,161,160,163} {170,154,158,162} := by
  apply block (addRow v62 (addRow v117 (addRow v85 emptyRows))); decide +kernel

private theorem case373 : Goal {167,165,156,164,161,160,163} {154,158,162} := by
  exact splitOn 170 case371 case372

private theorem case374 : Goal {170,165,156,164,161,160,163} {167,154,158,162} := by
  apply block (addRow v72 (addRow v118 (addRow v87 emptyRows))); decide +kernel

private theorem case375 : Goal {165,156,164,161,160,163} {170,167,154,158,162} := by
  apply block (addRow v46 (addRow v32 emptyRows)); decide +kernel

private theorem case376 : Goal {165,156,164,161,160,163} {167,154,158,162} := by
  exact splitOn 170 case374 case375

private theorem case377 : Goal {165,156,164,161,160,163} {154,158,162} := by
  exact splitOn 167 case373 case376

private theorem case378 : Goal {156,164,161,160,163} {165,154,158,162} := by
  apply block (addRow v102 (addRow v42 (addRow v46 emptyRows))); decide +kernel

private theorem case379 : Goal {156,164,161,160,163} {154,158,162} := by
  exact splitOn 165 case377 case378

private theorem case380 : Goal {156,164,161,160,163} {158,162} := by
  exact splitOn 154 case370 case379

private theorem case381 : Goal {156,164,161,160,163} {162} := by
  exact splitOn 158 case367 case380

private theorem case382 : Goal {166,154,168,164,161,160,163} {156,162} := by
  apply block (addRow v72 (addRow v120 (addRow v119 (addRow v24 (addRow v25 emptyRows))))); decide +kernel

private theorem case383 : Goal {165,154,168,164,161,160,163} {166,156,162} := by
  apply block (addRow v110 (addRow v78 (addRow v17 (addRow v119 emptyRows)))); decide +kernel

private theorem case384 : Goal {154,168,164,161,160,163} {165,166,156,162} := by
  apply block (addRow v77 (addRow v78 (addRow v119 emptyRows))); decide +kernel

private theorem case385 : Goal {154,168,164,161,160,163} {166,156,162} := by
  exact splitOn 165 case383 case384

private theorem case386 : Goal {154,168,164,161,160,163} {156,162} := by
  exact splitOn 166 case382 case385

private theorem case387 : Goal {167,159,155,169,158,168,164,161,160,163} {154,156,162} := by
  apply block (addRow v45 (addRow v112 (addRow v71 (addRow v61 emptyRows)))); decide +kernel

private theorem case388 : Goal {159,155,169,158,168,164,161,160,163} {167,154,156,162} := by
  apply block (addRow v46 (addRow v17 (addRow v71 emptyRows))); decide +kernel

private theorem case389 : Goal {159,155,169,158,168,164,161,160,163} {154,156,162} := by
  exact splitOn 167 case387 case388

private theorem case390 : Goal {155,169,158,168,164,161,160,163} {159,154,156,162} := by
  apply block (addRow v61 (addRow v18 (addRow v72 emptyRows))); decide +kernel

private theorem case391 : Goal {155,169,158,168,164,161,160,163} {154,156,162} := by
  exact splitOn 159 case389 case390

private theorem case392 : Goal {169,158,168,164,161,160,163} {155,154,156,162} := by
  apply block (addRow v62 (addRow v18 (addRow v72 emptyRows))); decide +kernel

private theorem case393 : Goal {169,158,168,164,161,160,163} {154,156,162} := by
  exact splitOn 155 case391 case392

private theorem case394 : Goal {158,168,164,161,160,163} {169,154,156,162} := by
  apply block (addRow v121 (addRow v62 (addRow v18 emptyRows))); decide +kernel

private theorem case395 : Goal {158,168,164,161,160,163} {154,156,162} := by
  exact splitOn 169 case393 case394

private theorem case396 : Goal {169,168,164,161,160,163} {158,154,156,162} := by
  apply block (addRow v46 (addRow v49 (addRow v72 emptyRows))); decide +kernel

private theorem case397 : Goal {168,164,161,160,163} {169,158,154,156,162} := by
  apply block (addRow v46 (addRow v17 emptyRows)); decide +kernel

private theorem case398 : Goal {168,164,161,160,163} {158,154,156,162} := by
  exact splitOn 169 case396 case397

private theorem case399 : Goal {168,164,161,160,163} {154,156,162} := by
  exact splitOn 158 case395 case398

private theorem case400 : Goal {168,164,161,160,163} {156,162} := by
  exact splitOn 154 case386 case399

private theorem case401 : Goal {167,165,164,161,160,163} {168,156,162} := by
  apply block (addRow v110 (addRow v85 (addRow v28 (addRow v18 emptyRows)))); decide +kernel

private theorem case402 : Goal {165,164,161,160,163} {167,168,156,162} := by
  apply block (addRow v116 (addRow v49 (addRow v18 emptyRows))); decide +kernel

private theorem case403 : Goal {165,164,161,160,163} {168,156,162} := by
  exact splitOn 167 case401 case402

private theorem case404 : Goal {157,159,164,161,160,163} {165,168,156,162} := by
  apply block (addRow v68 (addRow v58 (addRow v46 emptyRows))); decide +kernel

private theorem case405 : Goal {159,164,161,160,163} {157,165,168,156,162} := by
  apply block (addRow v84 (addRow v46 emptyRows)); decide +kernel

private theorem case406 : Goal {159,164,161,160,163} {165,168,156,162} := by
  exact splitOn 157 case404 case405

private theorem case407 : Goal {152,76,164,161,160,163} {159,165,168,156,162} := by
  apply block (addRow v44 (addRow v45 emptyRows)); decide +kernel

private theorem case408 : Goal {76,164,161,160,163} {152,159,165,168,156,162} := by
  apply block (addRow v84 emptyRows); decide +kernel

private theorem case409 : Goal {76,164,161,160,163} {159,165,168,156,162} := by
  exact splitOn 152 case407 case408

private theorem case410 : Goal {164,161,160,163} {76,159,165,168,156,162} := by
  apply block (addRow v84 emptyRows); decide +kernel

private theorem case411 : Goal {164,161,160,163} {159,165,168,156,162} := by
  exact splitOn 76 case409 case410

private theorem case412 : Goal {164,161,160,163} {165,168,156,162} := by
  exact splitOn 159 case406 case411

private theorem case413 : Goal {164,161,160,163} {168,156,162} := by
  exact splitOn 165 case403 case412

private theorem case414 : Goal {164,161,160,163} {156,162} := by
  exact splitOn 168 case400 case413

private theorem case415 : Goal {164,161,160,163} {162} := by
  exact splitOn 156 case381 case414

private theorem case416 : Goal {157,156,154,158,161,160,163} {164,162} := by
  apply block (addRow v33 (addRow v53 (addRow v6 (addRow v83 (addRow v11 emptyRows))))); decide +kernel

private theorem case417 : Goal {156,154,158,161,160,163} {157,164,162} := by
  apply block (addRow v122 (addRow v59 (addRow v53 (addRow v6 emptyRows)))); decide +kernel

private theorem case418 : Goal {156,154,158,161,160,163} {164,162} := by
  exact splitOn 157 case416 case417

private theorem case419 : Goal {165,154,158,161,160,163} {156,164,162} := by
  apply block (addRow v45 (addRow v36 (addRow v116 (addRow v28 emptyRows)))); decide +kernel

private theorem case420 : Goal {168,154,158,161,160,163} {165,156,164,162} := by
  apply block (addRow v44 (addRow v78 (addRow v76 emptyRows))); decide +kernel

private theorem case421 : Goal {159,154,158,161,160,163} {168,165,156,164,162} := by
  apply block (addRow v79 (addRow v46 emptyRows)); decide +kernel

private theorem case422 : Goal {154,158,161,160,163} {159,168,165,156,164,162} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case423 : Goal {154,158,161,160,163} {168,165,156,164,162} := by
  exact splitOn 159 case421 case422

private theorem case424 : Goal {154,158,161,160,163} {165,156,164,162} := by
  exact splitOn 168 case420 case423

private theorem case425 : Goal {154,158,161,160,163} {156,164,162} := by
  exact splitOn 165 case419 case424

private theorem case426 : Goal {154,158,161,160,163} {164,162} := by
  exact splitOn 156 case418 case425

private theorem case427 : Goal {157,169,156,158,161,160,163} {154,164,162} := by
  apply block (addRow v33 (addRow v11 (addRow v38 (addRow v83 emptyRows)))); decide +kernel

private theorem case428 : Goal {167,169,156,158,161,160,163} {157,154,164,162} := by
  apply block (addRow v112 (addRow v82 (addRow v53 emptyRows))); decide +kernel

private theorem case429 : Goal {168,170,169,156,158,161,160,163} {167,157,154,164,162} := by
  apply block (addRow v77 (addRow v53 emptyRows)); decide +kernel

private theorem case430 : Goal {170,169,156,158,161,160,163} {168,167,157,154,164,162} := by
  apply block (addRow v42 emptyRows); decide +kernel

private theorem case431 : Goal {170,169,156,158,161,160,163} {167,157,154,164,162} := by
  exact splitOn 168 case429 case430

private theorem case432 : Goal {169,156,158,161,160,163} {170,167,157,154,164,162} := by
  apply block (addRow v53 emptyRows); decide +kernel

private theorem case433 : Goal {169,156,158,161,160,163} {167,157,154,164,162} := by
  exact splitOn 170 case431 case432

private theorem case434 : Goal {169,156,158,161,160,163} {157,154,164,162} := by
  exact splitOn 167 case428 case433

private theorem case435 : Goal {169,156,158,161,160,163} {154,164,162} := by
  exact splitOn 157 case427 case434

private theorem case436 : Goal {156,158,161,160,163} {169,154,164,162} := by
  apply block (addRow v82 (addRow v53 (addRow v11 emptyRows))); decide +kernel

private theorem case437 : Goal {156,158,161,160,163} {154,164,162} := by
  exact splitOn 169 case435 case436

private theorem case438 : Goal {169,158,161,160,163} {156,154,164,162} := by
  apply block (addRow v46 (addRow v72 (addRow v36 emptyRows))); decide +kernel

private theorem case439 : Goal {159,158,161,160,163} {169,156,154,164,162} := by
  apply block (addRow v48 (addRow v46 emptyRows)); decide +kernel

private theorem case440 : Goal {158,161,160,163} {159,169,156,154,164,162} := by
  apply block (addRow v43 emptyRows); decide +kernel

private theorem case441 : Goal {158,161,160,163} {169,156,154,164,162} := by
  exact splitOn 159 case439 case440

private theorem case442 : Goal {158,161,160,163} {156,154,164,162} := by
  exact splitOn 169 case438 case441

private theorem case443 : Goal {158,161,160,163} {154,164,162} := by
  exact splitOn 156 case437 case442

private theorem case444 : Goal {158,161,160,163} {164,162} := by
  exact splitOn 154 case426 case443

private theorem case445 : Goal {165,154,161,160,163} {158,164,162} := by
  apply block (addRow v45 (addRow v32 (addRow v116 (addRow v28 emptyRows)))); decide +kernel

private theorem case446 : Goal {157,159,154,161,160,163} {165,158,164,162} := by
  apply block (addRow v71 (addRow v79 (addRow v78 emptyRows))); decide +kernel

private theorem case447 : Goal {159,154,161,160,163} {157,165,158,164,162} := by
  apply block (addRow v56 (addRow v46 emptyRows)); decide +kernel

private theorem case448 : Goal {159,154,161,160,163} {165,158,164,162} := by
  exact splitOn 157 case446 case447

private theorem case449 : Goal {154,161,160,163} {159,165,158,164,162} := by
  apply block (addRow v23 (addRow v123 emptyRows)); decide +kernel

private theorem case450 : Goal {154,161,160,163} {165,158,164,162} := by
  exact splitOn 159 case448 case449

private theorem case451 : Goal {154,161,160,163} {158,164,162} := by
  exact splitOn 165 case445 case450

private theorem case452 : Goal {169,161,160,163} {154,158,164,162} := by
  apply block (addRow v32 (addRow v46 (addRow v72 emptyRows))); decide +kernel

private theorem case453 : Goal {161,160,163} {169,154,158,164,162} := by
  apply block (addRow v33 (addRow v46 emptyRows)); decide +kernel

private theorem case454 : Goal {161,160,163} {154,158,164,162} := by
  exact splitOn 169 case452 case453

private theorem case455 : Goal {161,160,163} {158,164,162} := by
  exact splitOn 154 case451 case454

private theorem case456 : Goal {161,160,163} {164,162} := by
  exact splitOn 158 case444 case455

private theorem case457 : Goal {161,160,163} {162} := by
  exact splitOn 164 case415 case456

private theorem case458 : Goal {154,170,165,164,158,156,160,163} {161,162} := by
  apply block (addRow v98 (addRow v11 (addRow v24 (addRow v5 (addRow v7 emptyRows))))); decide +kernel

private theorem case459 : Goal {170,165,164,158,156,160,163} {154,161,162} := by
  apply block (addRow v53 (addRow v11 (addRow v5 (addRow v7 emptyRows)))); decide +kernel

private theorem case460 : Goal {170,165,164,158,156,160,163} {161,162} := by
  exact splitOn 154 case458 case459

private theorem case461 : Goal {159,154,165,164,158,156,160,163} {170,161,162} := by
  apply block (addRow v85 (addRow v98 (addRow v11 (addRow v24 emptyRows)))); decide +kernel

private theorem case462 : Goal {154,165,164,158,156,160,163} {159,170,161,162} := by
  apply block (addRow v44 (addRow v11 (addRow v24 emptyRows))); decide +kernel

private theorem case463 : Goal {154,165,164,158,156,160,163} {170,161,162} := by
  exact splitOn 159 case461 case462

private theorem case464 : Goal {165,164,158,156,160,163} {154,170,161,162} := by
  apply block (addRow v82 (addRow v53 (addRow v11 emptyRows))); decide +kernel

private theorem case465 : Goal {165,164,158,156,160,163} {170,161,162} := by
  exact splitOn 154 case463 case464

private theorem case466 : Goal {165,164,158,156,160,163} {161,162} := by
  exact splitOn 170 case460 case465

private theorem case467 : Goal {164,158,156,160,163} {165,161,162} := by
  apply block (addRow v82 (addRow v53 (addRow v11 (addRow v7 emptyRows)))); decide +kernel

private theorem case468 : Goal {164,158,156,160,163} {161,162} := by
  exact splitOn 165 case466 case467

private theorem case469 : Goal {157,158,156,160,163} {164,161,162} := by
  apply block (addRow v33 (addRow v53 (addRow v83 (addRow v11 emptyRows)))); decide +kernel

private theorem case470 : Goal {167,158,156,160,163} {157,164,161,162} := by
  apply block (addRow v28 (addRow v82 (addRow v53 emptyRows))); decide +kernel

private theorem case471 : Goal {158,156,160,163} {167,157,164,161,162} := by
  apply block (addRow v122 (addRow v53 emptyRows)); decide +kernel

private theorem case472 : Goal {158,156,160,163} {157,164,161,162} := by
  exact splitOn 167 case470 case471

private theorem case473 : Goal {158,156,160,163} {164,161,162} := by
  exact splitOn 157 case469 case472

private theorem case474 : Goal {158,156,160,163} {161,162} := by
  exact splitOn 164 case468 case473

private theorem case475 : Goal {167,154,164,165,156,160,163} {158,161,162} := by
  apply block (addRow v23 (addRow v85 (addRow v28 (addRow v5 emptyRows)))); decide +kernel

private theorem case476 : Goal {154,164,165,156,160,163} {167,158,161,162} := by
  apply block (addRow v23 (addRow v118 (addRow v24 emptyRows))); decide +kernel

private theorem case477 : Goal {154,164,165,156,160,163} {158,161,162} := by
  exact splitOn 167 case475 case476

private theorem case478 : Goal {170,164,165,156,160,163} {154,158,161,162} := by
  apply block (addRow v118 (addRow v87 (addRow v5 emptyRows))); decide +kernel

private theorem case479 : Goal {159,164,165,156,160,163} {170,154,158,161,162} := by
  apply block (addRow v124 (addRow v85 emptyRows)); decide +kernel

private theorem case480 : Goal {164,165,156,160,163} {159,170,154,158,161,162} := by
  apply block (addRow v17 emptyRows); decide +kernel

private theorem case481 : Goal {164,165,156,160,163} {170,154,158,161,162} := by
  exact splitOn 159 case479 case480

private theorem case482 : Goal {164,165,156,160,163} {154,158,161,162} := by
  exact splitOn 170 case478 case481

private theorem case483 : Goal {164,165,156,160,163} {158,161,162} := by
  exact splitOn 154 case477 case482

private theorem case484 : Goal {154,165,156,160,163} {164,158,161,162} := by
  apply block (addRow v23 (addRow v28 (addRow v33 emptyRows))); decide +kernel

private theorem case485 : Goal {165,156,160,163} {154,164,158,161,162} := by
  apply block (addRow v94 (addRow v33 emptyRows)); decide +kernel

private theorem case486 : Goal {165,156,160,163} {164,158,161,162} := by
  exact splitOn 154 case484 case485

private theorem case487 : Goal {165,156,160,163} {158,161,162} := by
  exact splitOn 164 case483 case486

private theorem case488 : Goal {154,169,156,160,163} {165,158,161,162} := by
  apply block (addRow v125 (addRow v23 (addRow v122 emptyRows))); decide +kernel

private theorem case489 : Goal {157,169,156,160,163} {154,165,158,161,162} := by
  apply block (addRow v126 (addRow v72 emptyRows)); decide +kernel

private theorem case490 : Goal {169,156,160,163} {157,154,165,158,161,162} := by
  apply block (addRow v127 emptyRows); decide +kernel

private theorem case491 : Goal {169,156,160,163} {154,165,158,161,162} := by
  exact splitOn 157 case489 case490

private theorem case492 : Goal {169,156,160,163} {165,158,161,162} := by
  exact splitOn 154 case488 case491

private theorem case493 : Goal {154,156,160,163} {169,165,158,161,162} := by
  apply block (addRow v23 (addRow v25 emptyRows)); decide +kernel

private theorem case494 : Goal {156,160,163} {154,169,165,158,161,162} := by
  apply block (addRow v127 emptyRows); decide +kernel

private theorem case495 : Goal {156,160,163} {169,165,158,161,162} := by
  exact splitOn 154 case493 case494

private theorem case496 : Goal {156,160,163} {165,158,161,162} := by
  exact splitOn 169 case492 case495

private theorem case497 : Goal {156,160,163} {158,161,162} := by
  exact splitOn 165 case487 case496

private theorem case498 : Goal {156,160,163} {161,162} := by
  exact splitOn 158 case474 case497

private theorem case499 : Goal {168,165,154,166,160,163} {156,161,162} := by
  apply block (addRow v108 (addRow v80 (addRow v28 (addRow v24 emptyRows)))); decide +kernel

private theorem case500 : Goal {167,165,154,166,160,163} {168,156,161,162} := by
  apply block (addRow v109 (addRow v34 (addRow v28 emptyRows))); decide +kernel

private theorem case501 : Goal {155,159,157,165,154,166,160,163} {167,168,156,161,162} := by
  apply block (addRow v108 (addRow v71 emptyRows)); decide +kernel

private theorem case502 : Goal {159,157,165,154,166,160,163} {155,167,168,156,161,162} := by
  apply block (addRow v91 emptyRows); decide +kernel

private theorem case503 : Goal {159,157,165,154,166,160,163} {167,168,156,161,162} := by
  exact splitOn 155 case501 case502

private theorem case504 : Goal {157,165,154,166,160,163} {159,167,168,156,161,162} := by
  apply block (addRow v91 emptyRows); decide +kernel

private theorem case505 : Goal {157,165,154,166,160,163} {167,168,156,161,162} := by
  exact splitOn 159 case503 case504

private theorem case506 : Goal {165,154,166,160,163} {157,167,168,156,161,162} := by
  apply block (addRow v91 emptyRows); decide +kernel

private theorem case507 : Goal {165,154,166,160,163} {167,168,156,161,162} := by
  exact splitOn 157 case505 case506

private theorem case508 : Goal {165,154,166,160,163} {168,156,161,162} := by
  exact splitOn 167 case500 case507

private theorem case509 : Goal {165,154,166,160,163} {156,161,162} := by
  exact splitOn 168 case499 case508

private theorem case510 : Goal {157,169,154,166,160,163} {165,156,161,162} := by
  apply block (addRow v44 (addRow v71 (addRow v72 emptyRows))); decide +kernel

private theorem case511 : Goal {168,169,154,166,160,163} {157,165,156,161,162} := by
  apply block (addRow v80 (addRow v25 emptyRows)); decide +kernel

private theorem case512 : Goal {169,154,166,160,163} {168,157,165,156,161,162} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case513 : Goal {169,154,166,160,163} {157,165,156,161,162} := by
  exact splitOn 168 case511 case512

private theorem case514 : Goal {169,154,166,160,163} {165,156,161,162} := by
  exact splitOn 157 case510 case513

private theorem case515 : Goal {154,166,160,163} {169,165,156,161,162} := by
  apply block (addRow v108 (addRow v25 emptyRows)); decide +kernel

private theorem case516 : Goal {154,166,160,163} {165,156,161,162} := by
  exact splitOn 169 case514 case515

private theorem case517 : Goal {154,166,160,163} {156,161,162} := by
  exact splitOn 165 case509 case516

private theorem case518 : Goal {170,157,158,169,159,166,160,163} {154,156,161,162} := by
  apply block (addRow v110 (addRow v71 (addRow v72 emptyRows))); decide +kernel

private theorem case519 : Goal {155,157,158,169,159,166,160,163} {170,154,156,161,162} := by
  apply block (addRow v108 (addRow v71 emptyRows)); decide +kernel

private theorem case520 : Goal {157,158,169,159,166,160,163} {155,170,154,156,161,162} := by
  apply block (addRow v48 emptyRows); decide +kernel

private theorem case521 : Goal {157,158,169,159,166,160,163} {170,154,156,161,162} := by
  exact splitOn 155 case519 case520

private theorem case522 : Goal {157,158,169,159,166,160,163} {154,156,161,162} := by
  exact splitOn 170 case518 case521

private theorem case523 : Goal {158,169,159,166,160,163} {157,154,156,161,162} := by
  apply block (addRow v80 (addRow v48 emptyRows)); decide +kernel

private theorem case524 : Goal {158,169,159,166,160,163} {154,156,161,162} := by
  exact splitOn 157 case522 case523

private theorem case525 : Goal {169,159,166,160,163} {158,154,156,161,162} := by
  apply block (addRow v80 (addRow v71 emptyRows)); decide +kernel

private theorem case526 : Goal {169,159,166,160,163} {154,156,161,162} := by
  exact splitOn 158 case524 case525

private theorem case527 : Goal {159,166,160,163} {169,154,156,161,162} := by
  apply block (addRow v108 (addRow v94 emptyRows)); decide +kernel

private theorem case528 : Goal {159,166,160,163} {154,156,161,162} := by
  exact splitOn 169 case526 case527

private theorem case529 : Goal {170,166,160,163} {159,154,156,161,162} := by
  apply block (addRow v110 (addRow v72 emptyRows)); decide +kernel

private theorem case530 : Goal {166,160,163} {170,159,154,156,161,162} := by
  apply block (addRow v17 emptyRows); decide +kernel

private theorem case531 : Goal {166,160,163} {159,154,156,161,162} := by
  exact splitOn 170 case529 case530

private theorem case532 : Goal {166,160,163} {154,156,161,162} := by
  exact splitOn 159 case528 case531

private theorem case533 : Goal {166,160,163} {156,161,162} := by
  exact splitOn 154 case517 case532

private theorem case534 : Goal {169,160,163} {166,156,161,162} := by
  apply block (addRow v44 (addRow v94 (addRow v72 emptyRows))); decide +kernel

private theorem case535 : Goal {167,165,160,163} {169,166,156,161,162} := by
  apply block (addRow v110 (addRow v94 emptyRows)); decide +kernel

private theorem case536 : Goal {165,160,163} {167,169,166,156,161,162} := by
  apply block (addRow v17 emptyRows); decide +kernel

private theorem case537 : Goal {165,160,163} {169,166,156,161,162} := by
  exact splitOn 167 case535 case536

private theorem case538 : Goal {160,163} {165,169,166,156,161,162} := by
  apply block (addRow v84 emptyRows); decide +kernel

private theorem case539 : Goal {160,163} {169,166,156,161,162} := by
  exact splitOn 165 case537 case538

private theorem case540 : Goal {160,163} {166,156,161,162} := by
  exact splitOn 169 case534 case539

private theorem case541 : Goal {160,163} {156,161,162} := by
  exact splitOn 166 case533 case540

private theorem case542 : Goal {160,163} {161,162} := by
  exact splitOn 156 case498 case541

private theorem case543 : Goal {160,163} {162} := by
  exact splitOn 161 case457 case542

private theorem case544 : Goal {165,158,167,164,161,163} {160,162} := by
  apply block (addRow v116 (addRow v112 (addRow v85 (addRow v5 (addRow v18 emptyRows))))); decide +kernel

private theorem case545 : Goal {155,168,158,167,164,161,163} {165,160,162} := by
  apply block (addRow v45 (addRow v66 (addRow v76 (addRow v61 emptyRows)))); decide +kernel

private theorem case546 : Goal {168,158,167,164,161,163} {155,165,160,162} := by
  apply block (addRow v56 (addRow v128 (addRow v62 emptyRows))); decide +kernel

private theorem case547 : Goal {168,158,167,164,161,163} {165,160,162} := by
  exact splitOn 155 case545 case546

private theorem case548 : Goal {158,167,164,161,163} {168,165,160,162} := by
  apply block (addRow v44 (addRow v70 (addRow v56 emptyRows))); decide +kernel

private theorem case549 : Goal {158,167,164,161,163} {165,160,162} := by
  exact splitOn 168 case547 case548

private theorem case550 : Goal {158,167,164,161,163} {160,162} := by
  exact splitOn 165 case544 case549

private theorem case551 : Goal {165,156,167,164,161,163} {158,160,162} := by
  apply block (addRow v116 (addRow v129 (addRow v85 (addRow v5 emptyRows)))); decide +kernel

private theorem case552 : Goal {156,167,164,161,163} {165,158,160,162} := by
  apply block (addRow v23 (addRow v62 (addRow v56 emptyRows))); decide +kernel

private theorem case553 : Goal {156,167,164,161,163} {158,160,162} := by
  exact splitOn 165 case551 case552

private theorem case554 : Goal {167,164,161,163} {156,158,160,162} := by
  apply block (addRow v45 (addRow v62 (addRow v85 emptyRows))); decide +kernel

private theorem case555 : Goal {167,164,161,163} {158,160,162} := by
  exact splitOn 156 case553 case554

private theorem case556 : Goal {167,164,161,163} {160,162} := by
  exact splitOn 158 case550 case555

private theorem case557 : Goal {159,156,154,157,158,164,161,163} {167,160,162} := by
  apply block (addRow v126 (addRow v98 (addRow v130 (addRow v68 emptyRows)))); decide +kernel

private theorem case558 : Goal {156,154,157,158,164,161,163} {159,167,160,162} := by
  apply block (addRow v76 (addRow v18 (addRow v6 emptyRows))); decide +kernel

private theorem case559 : Goal {156,154,157,158,164,161,163} {167,160,162} := by
  exact splitOn 159 case557 case558

private theorem case560 : Goal {154,157,158,164,161,163} {156,167,160,162} := by
  apply block (addRow v121 (addRow v76 (addRow v18 emptyRows))); decide +kernel

private theorem case561 : Goal {154,157,158,164,161,163} {167,160,162} := by
  exact splitOn 156 case559 case560

private theorem case562 : Goal {157,158,164,161,163} {154,167,160,162} := by
  apply block (addRow v77 (addRow v121 (addRow v18 emptyRows))); decide +kernel

private theorem case563 : Goal {157,158,164,161,163} {167,160,162} := by
  exact splitOn 154 case561 case562

private theorem case564 : Goal {158,164,161,163} {157,167,160,162} := by
  apply block (addRow v127 (addRow v76 (addRow v18 emptyRows))); decide +kernel

private theorem case565 : Goal {158,164,161,163} {167,160,162} := by
  exact splitOn 157 case563 case564

private theorem case566 : Goal {154,169,156,164,161,163} {158,167,160,162} := by
  apply block (addRow v23 (addRow v122 (addRow v32 emptyRows))); decide +kernel

private theorem case567 : Goal {169,156,164,161,163} {154,158,167,160,162} := by
  apply block (addRow v80 (addRow v32 emptyRows)); decide +kernel

private theorem case568 : Goal {169,156,164,161,163} {158,167,160,162} := by
  exact splitOn 154 case566 case567

private theorem case569 : Goal {156,164,161,163} {169,158,167,160,162} := by
  apply block (addRow v98 (addRow v87 emptyRows)); decide +kernel

private theorem case570 : Goal {156,164,161,163} {158,167,160,162} := by
  exact splitOn 169 case568 case569

private theorem case571 : Goal {164,161,163} {156,158,167,160,162} := by
  apply block (addRow v131 (addRow v49 emptyRows)); decide +kernel

private theorem case572 : Goal {164,161,163} {158,167,160,162} := by
  exact splitOn 156 case570 case571

private theorem case573 : Goal {164,161,163} {167,160,162} := by
  exact splitOn 158 case565 case572

private theorem case574 : Goal {164,161,163} {160,162} := by
  exact splitOn 167 case556 case573

private theorem case575 : Goal {78,169,155,156,154,158,161,163} {164,160,162} := by
  apply block (addRow v23 (addRow v132 (addRow v32 (addRow v59 emptyRows)))); decide +kernel

private theorem case576 : Goal {169,155,156,154,158,161,163} {78,164,160,162} := by
  apply block (addRow v112 (addRow v6 (addRow v76 emptyRows))); decide +kernel

private theorem case577 : Goal {169,155,156,154,158,161,163} {164,160,162} := by
  exact splitOn 78 case575 case576

private theorem case578 : Goal {155,156,154,158,161,163} {169,164,160,162} := by
  apply block (addRow v6 (addRow v59 (addRow v76 emptyRows))); decide +kernel

private theorem case579 : Goal {155,156,154,158,161,163} {164,160,162} := by
  exact splitOn 169 case577 case578

private theorem case580 : Goal {156,154,158,161,163} {155,164,160,162} := by
  apply block (addRow v48 (addRow v42 (addRow v6 emptyRows))); decide +kernel

private theorem case581 : Goal {156,154,158,161,163} {164,160,162} := by
  exact splitOn 155 case579 case580

private theorem case582 : Goal {169,154,158,161,163} {156,164,160,162} := by
  apply block (addRow v44 (addRow v36 (addRow v76 emptyRows))); decide +kernel

private theorem case583 : Goal {119,154,158,161,163} {169,156,164,160,162} := by
  apply block (addRow v48 (addRow v76 emptyRows)); decide +kernel

private theorem case584 : Goal {154,158,161,163} {119,169,156,164,160,162} := by
  apply block (addRow v116 emptyRows); decide +kernel

private theorem case585 : Goal {154,158,161,163} {169,156,164,160,162} := by
  exact splitOn 119 case583 case584

private theorem case586 : Goal {154,158,161,163} {156,164,160,162} := by
  exact splitOn 169 case582 case585

private theorem case587 : Goal {154,158,161,163} {164,160,162} := by
  exact splitOn 156 case581 case586

private theorem case588 : Goal {155,78,169,158,161,163} {154,164,160,162} := by
  apply block (addRow v45 (addRow v112 (addRow v133 emptyRows))); decide +kernel

private theorem case589 : Goal {78,169,158,161,163} {155,154,164,160,162} := by
  apply block (addRow v77 (addRow v36 emptyRows)); decide +kernel

private theorem case590 : Goal {78,169,158,161,163} {154,164,160,162} := by
  exact splitOn 155 case588 case589

private theorem case591 : Goal {169,158,161,163} {78,154,164,160,162} := by
  apply block (addRow v77 (addRow v112 emptyRows)); decide +kernel

private theorem case592 : Goal {169,158,161,163} {154,164,160,162} := by
  exact splitOn 78 case590 case591

private theorem case593 : Goal {158,161,163} {169,154,164,160,162} := by
  apply block (addRow v48 (addRow v42 emptyRows)); decide +kernel

private theorem case594 : Goal {158,161,163} {154,164,160,162} := by
  exact splitOn 169 case592 case593

private theorem case595 : Goal {158,161,163} {164,160,162} := by
  exact splitOn 154 case587 case594

private theorem case596 : Goal {156,161,163} {158,164,160,162} := by
  apply block (addRow v50 (addRow v23 (addRow v42 emptyRows))); decide +kernel

private theorem case597 : Goal {161,163} {156,158,164,160,162} := by
  apply block (addRow v45 (addRow v116 emptyRows)); decide +kernel

private theorem case598 : Goal {161,163} {158,164,160,162} := by
  exact splitOn 156 case596 case597

private theorem case599 : Goal {161,163} {164,160,162} := by
  exact splitOn 158 case595 case598

private theorem case600 : Goal {161,163} {160,162} := by
  exact splitOn 164 case574 case599

private theorem case601 : Goal {164,165,170,156,163} {161,160,162} := by
  apply block (addRow v98 (addRow v127 (addRow v87 (addRow v5 emptyRows)))); decide +kernel

private theorem case602 : Goal {165,170,156,163} {164,161,160,162} := by
  apply block (addRow v23 (addRow v127 (addRow v134 emptyRows))); decide +kernel

private theorem case603 : Goal {165,170,156,163} {161,160,162} := by
  exact splitOn 164 case601 case602

private theorem case604 : Goal {170,156,163} {165,161,160,162} := by
  apply block (addRow v102 (addRow v122 (addRow v127 emptyRows))); decide +kernel

private theorem case605 : Goal {170,156,163} {161,160,162} := by
  exact splitOn 165 case603 case604

private theorem case606 : Goal {155,158,157,159,156,163} {170,161,160,162} := by
  apply block (addRow v102 (addRow v108 (addRow v126 emptyRows))); decide +kernel

private theorem case607 : Goal {158,157,159,156,163} {155,170,161,160,162} := by
  apply block (addRow v48 (addRow v135 emptyRows)); decide +kernel

private theorem case608 : Goal {158,157,159,156,163} {170,161,160,162} := by
  exact splitOn 155 case606 case607

private theorem case609 : Goal {157,159,156,163} {158,170,161,160,162} := by
  apply block (addRow v98 (addRow v126 emptyRows)); decide +kernel

private theorem case610 : Goal {157,159,156,163} {170,161,160,162} := by
  exact splitOn 158 case608 case609

private theorem case611 : Goal {159,156,163} {157,170,161,160,162} := by
  apply block (addRow v48 (addRow v98 emptyRows)); decide +kernel

private theorem case612 : Goal {159,156,163} {170,161,160,162} := by
  exact splitOn 157 case610 case611

private theorem case613 : Goal {154,156,163} {159,170,161,160,162} := by
  apply block (addRow v88 (addRow v23 emptyRows)); decide +kernel

private theorem case614 : Goal {156,163} {154,159,170,161,160,162} := by
  apply block (addRow v135 emptyRows); decide +kernel

private theorem case615 : Goal {156,163} {159,170,161,160,162} := by
  exact splitOn 154 case613 case614

private theorem case616 : Goal {156,163} {170,161,160,162} := by
  exact splitOn 159 case612 case615

private theorem case617 : Goal {156,163} {161,160,162} := by
  exact splitOn 170 case605 case616

private theorem case618 : Goal {169,158,159,163} {156,161,160,162} := by
  apply block (addRow v80 (addRow v44 (addRow v133 emptyRows))); decide +kernel

private theorem case619 : Goal {158,159,163} {169,156,161,160,162} := by
  apply block (addRow v107 (addRow v48 emptyRows)); decide +kernel

private theorem case620 : Goal {158,159,163} {156,161,160,162} := by
  exact splitOn 169 case618 case619

private theorem case621 : Goal {159,163} {158,156,161,160,162} := by
  apply block (addRow v80 (addRow v85 emptyRows)); decide +kernel

private theorem case622 : Goal {159,163} {156,161,160,162} := by
  exact splitOn 158 case620 case621

private theorem case623 : Goal {170,163} {159,156,161,160,162} := by
  apply block (addRow v70 (addRow v80 emptyRows)); decide +kernel

private theorem case624 : Goal {163} {170,159,156,161,160,162} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case625 : Goal {163} {159,156,161,160,162} := by
  exact splitOn 170 case623 case624

private theorem case626 : Goal {163} {156,161,160,162} := by
  exact splitOn 159 case622 case625

private theorem case627 : Goal {163} {161,160,162} := by
  exact splitOn 156 case617 case626

private theorem case628 : Goal {163} {160,162} := by
  exact splitOn 161 case600 case627

private theorem case629 : Goal {163} {162} := by
  exact splitOn 160 case543 case628

private theorem case630 : Goal {163} ∅ := by
  exact splitOn 162 case330 case629

private theorem case631 : Goal {164,154,168,160,161,162} {163} := by
  apply block (addRow v77 (addRow v78 (addRow v136 (addRow v15 (addRow v24 (addRow v119 emptyRows)))))); decide +kernel

private theorem case632 : Goal {156,155,165,167,158,154,168,160,161,162} {164,163} := by
  apply block (addRow v6 (addRow v30 (addRow v9 (addRow v59 (addRow v0 emptyRows))))); decide +kernel

private theorem case633 : Goal {169,155,165,167,158,154,168,160,161,162} {156,164,163} := by
  apply block (addRow v138 (addRow v137 (addRow v93 (addRow v29 emptyRows)))); decide +kernel

private theorem case634 : Goal {155,165,167,158,154,168,160,161,162} {169,156,164,163} := by
  apply block (addRow v105 (addRow v139 (addRow v30 emptyRows))); decide +kernel

private theorem case635 : Goal {155,165,167,158,154,168,160,161,162} {156,164,163} := by
  exact splitOn 169 case633 case634

private theorem case636 : Goal {155,165,167,158,154,168,160,161,162} {164,163} := by
  exact splitOn 156 case632 case635

private theorem case637 : Goal {165,167,158,154,168,160,161,162} {155,164,163} := by
  apply block (addRow v47 (addRow v105 (addRow v30 (addRow v0 emptyRows)))); decide +kernel

private theorem case638 : Goal {165,167,158,154,168,160,161,162} {164,163} := by
  exact splitOn 155 case636 case637

private theorem case639 : Goal {156,167,158,154,168,160,161,162} {165,164,163} := by
  apply block (addRow v78 (addRow v6 (addRow v59 (addRow v0 emptyRows)))); decide +kernel

private theorem case640 : Goal {167,158,154,168,160,161,162} {156,165,164,163} := by
  apply block (addRow v123 (addRow v78 (addRow v37 emptyRows))); decide +kernel

private theorem case641 : Goal {167,158,154,168,160,161,162} {165,164,163} := by
  exact splitOn 156 case639 case640

private theorem case642 : Goal {167,158,154,168,160,161,162} {164,163} := by
  exact splitOn 165 case638 case641

private theorem case643 : Goal {159,158,154,168,160,161,162} {167,164,163} := by
  apply block (addRow v90 (addRow v37 (addRow v78 (addRow v0 emptyRows)))); decide +kernel

private theorem case644 : Goal {158,154,168,160,161,162} {159,167,164,163} := by
  apply block (addRow v37 (addRow v30 (addRow v0 emptyRows))); decide +kernel

private theorem case645 : Goal {158,154,168,160,161,162} {167,164,163} := by
  exact splitOn 159 case643 case644

private theorem case646 : Goal {158,154,168,160,161,162} {164,163} := by
  exact splitOn 167 case642 case645

private theorem case647 : Goal {154,168,160,161,162} {158,164,163} := by
  apply block (addRow v45 (addRow v39 (addRow v123 (addRow v78 emptyRows)))); decide +kernel

private theorem case648 : Goal {154,168,160,161,162} {164,163} := by
  exact splitOn 158 case646 case647

private theorem case649 : Goal {154,168,160,161,162} {163} := by
  exact splitOn 164 case631 case648

private theorem case650 : Goal {164,155,167,168,160,161,162} {154,163} := by
  apply block (addRow v117 (addRow v15 (addRow v120 (addRow v136 (addRow v13 emptyRows))))); decide +kernel

private theorem case651 : Goal {169,158,155,167,168,160,161,162} {164,154,163} := by
  apply block (addRow v141 (addRow v140 (addRow v10 (addRow v37 emptyRows)))); decide +kernel

private theorem case652 : Goal {159,158,155,167,168,160,161,162} {169,164,154,163} := by
  apply block (addRow v14 (addRow v82 (addRow v43 emptyRows))); decide +kernel

private theorem case653 : Goal {158,155,167,168,160,161,162} {159,169,164,154,163} := by
  apply block (addRow v66 (addRow v43 emptyRows)); decide +kernel

private theorem case654 : Goal {158,155,167,168,160,161,162} {169,164,154,163} := by
  exact splitOn 159 case652 case653

private theorem case655 : Goal {158,155,167,168,160,161,162} {164,154,163} := by
  exact splitOn 169 case651 case654

private theorem case656 : Goal {156,155,167,168,160,161,162} {158,164,154,163} := by
  apply block (addRow v103 (addRow v64 (addRow v9 emptyRows))); decide +kernel

private theorem case657 : Goal {155,167,168,160,161,162} {156,158,164,154,163} := by
  apply block (addRow v75 (addRow v93 emptyRows)); decide +kernel

private theorem case658 : Goal {155,167,168,160,161,162} {158,164,154,163} := by
  exact splitOn 156 case656 case657

private theorem case659 : Goal {155,167,168,160,161,162} {164,154,163} := by
  exact splitOn 158 case655 case658

private theorem case660 : Goal {155,167,168,160,161,162} {154,163} := by
  exact splitOn 164 case650 case659

private theorem case661 : Goal {164,167,168,160,161,162} {155,154,163} := by
  apply block (addRow v47 (addRow v15 (addRow v136 (addRow v13 emptyRows)))); decide +kernel

private theorem case662 : Goal {156,167,168,160,161,162} {164,155,154,163} := by
  apply block (addRow v82 (addRow v64 (addRow v9 emptyRows))); decide +kernel

private theorem case663 : Goal {158,167,168,160,161,162} {156,164,155,154,163} := by
  apply block (addRow v77 (addRow v31 emptyRows)); decide +kernel

private theorem case664 : Goal {167,168,160,161,162} {158,156,164,155,154,163} := by
  apply block (addRow v47 emptyRows); decide +kernel

private theorem case665 : Goal {167,168,160,161,162} {156,164,155,154,163} := by
  exact splitOn 158 case663 case664

private theorem case666 : Goal {167,168,160,161,162} {164,155,154,163} := by
  exact splitOn 156 case662 case665

private theorem case667 : Goal {167,168,160,161,162} {155,154,163} := by
  exact splitOn 164 case661 case666

private theorem case668 : Goal {167,168,160,161,162} {154,163} := by
  exact splitOn 155 case660 case667

private theorem case669 : Goal {155,164,158,159,168,160,161,162} {167,154,163} := by
  apply block (addRow v14 (addRow v142 (addRow v15 (addRow v37 emptyRows)))); decide +kernel

private theorem case670 : Goal {164,158,159,168,160,161,162} {155,167,154,163} := by
  apply block (addRow v77 (addRow v31 (addRow v15 emptyRows))); decide +kernel

private theorem case671 : Goal {164,158,159,168,160,161,162} {167,154,163} := by
  exact splitOn 155 case669 case670

private theorem case672 : Goal {158,159,168,160,161,162} {164,167,154,163} := by
  apply block (addRow v143 (addRow v10 (addRow v31 emptyRows))); decide +kernel

private theorem case673 : Goal {158,159,168,160,161,162} {167,154,163} := by
  exact splitOn 164 case671 case672

private theorem case674 : Goal {164,156,159,168,160,161,162} {158,167,154,163} := by
  apply block (addRow v17 (addRow v144 (addRow v15 emptyRows))); decide +kernel

private theorem case675 : Goal {156,159,168,160,161,162} {164,158,167,154,163} := by
  apply block (addRow v144 (addRow v95 emptyRows)); decide +kernel

private theorem case676 : Goal {156,159,168,160,161,162} {158,167,154,163} := by
  exact splitOn 164 case674 case675

private theorem case677 : Goal {164,159,168,160,161,162} {156,158,167,154,163} := by
  apply block (addRow v124 (addRow v22 emptyRows)); decide +kernel

private theorem case678 : Goal {159,168,160,161,162} {164,156,158,167,154,163} := by
  apply block (addRow v93 emptyRows); decide +kernel

private theorem case679 : Goal {159,168,160,161,162} {156,158,167,154,163} := by
  exact splitOn 164 case677 case678

private theorem case680 : Goal {159,168,160,161,162} {158,167,154,163} := by
  exact splitOn 156 case676 case679

private theorem case681 : Goal {159,168,160,161,162} {167,154,163} := by
  exact splitOn 158 case673 case680

private theorem case682 : Goal {169,155,170,168,160,161,162} {159,167,154,163} := by
  apply block (addRow v15 (addRow v93 (addRow v37 emptyRows))); decide +kernel

private theorem case683 : Goal {155,170,168,160,161,162} {169,159,167,154,163} := by
  apply block (addRow v17 (addRow v144 emptyRows)); decide +kernel

private theorem case684 : Goal {155,170,168,160,161,162} {159,167,154,163} := by
  exact splitOn 169 case682 case683

private theorem case685 : Goal {170,168,160,161,162} {155,159,167,154,163} := by
  apply block (addRow v77 (addRow v144 emptyRows)); decide +kernel

private theorem case686 : Goal {170,168,160,161,162} {159,167,154,163} := by
  exact splitOn 155 case684 case685

private theorem case687 : Goal {168,160,161,162} {170,159,167,154,163} := by
  apply block (addRow v37 (addRow v15 emptyRows)); decide +kernel

private theorem case688 : Goal {168,160,161,162} {159,167,154,163} := by
  exact splitOn 170 case686 case687

private theorem case689 : Goal {168,160,161,162} {167,154,163} := by
  exact splitOn 159 case681 case688

private theorem case690 : Goal {168,160,161,162} {154,163} := by
  exact splitOn 167 case668 case689

private theorem case691 : Goal {168,160,161,162} {163} := by
  exact splitOn 154 case649 case690

private theorem case692 : Goal {165,164,159,158,160,161,162} {168,163} := by
  apply block (addRow v108 (addRow v30 (addRow v13 (addRow v15 (addRow v31 emptyRows))))); decide +kernel

private theorem case693 : Goal {164,159,158,160,161,162} {165,168,163} := by
  apply block (addRow v142 (addRow v37 (addRow v13 (addRow v15 emptyRows)))); decide +kernel

private theorem case694 : Goal {164,159,158,160,161,162} {168,163} := by
  exact splitOn 165 case692 case693

private theorem case695 : Goal {159,158,160,161,162} {164,168,163} := by
  apply block (addRow v79 (addRow v82 (addRow v10 (addRow v31 emptyRows)))); decide +kernel

private theorem case696 : Goal {159,158,160,161,162} {168,163} := by
  exact splitOn 164 case694 case695

private theorem case697 : Goal {155,167,158,160,161,162} {159,168,163} := by
  apply block (addRow v106 (addRow v59 (addRow v13 (addRow v37 emptyRows)))); decide +kernel

private theorem case698 : Goal {154,167,158,160,161,162} {155,159,168,163} := by
  apply block (addRow v73 (addRow v30 (addRow v13 emptyRows))); decide +kernel

private theorem case699 : Goal {167,158,160,161,162} {154,155,159,168,163} := by
  apply block (addRow v91 (addRow v13 emptyRows)); decide +kernel

private theorem case700 : Goal {167,158,160,161,162} {155,159,168,163} := by
  exact splitOn 154 case698 case699

private theorem case701 : Goal {167,158,160,161,162} {159,168,163} := by
  exact splitOn 155 case697 case700

private theorem case702 : Goal {158,160,161,162} {167,159,168,163} := by
  apply block (addRow v30 (addRow v15 (addRow v37 emptyRows))); decide +kernel

private theorem case703 : Goal {158,160,161,162} {159,168,163} := by
  exact splitOn 167 case701 case702

private theorem case704 : Goal {158,160,161,162} {168,163} := by
  exact splitOn 159 case696 case703

private theorem case705 : Goal {164,160,161,162} {158,168,163} := by
  apply block (addRow v45 (addRow v22 (addRow v13 (addRow v15 emptyRows)))); decide +kernel

private theorem case706 : Goal {160,161,162} {164,158,168,163} := by
  apply block (addRow v145 (addRow v79 (addRow v40 emptyRows))); decide +kernel

private theorem case707 : Goal {160,161,162} {158,168,163} := by
  exact splitOn 164 case705 case706

private theorem case708 : Goal {160,161,162} {168,163} := by
  exact splitOn 158 case704 case707

private theorem case709 : Goal {160,161,162} {163} := by
  exact splitOn 168 case691 case708

private theorem case710 : Goal {166,167,168,161,162} {160,163} := by
  apply block (addRow v146 (addRow v50 (addRow v43 (addRow v62 (addRow v64 emptyRows))))); decide +kernel

private theorem case711 : Goal {169,158,156,167,168,161,162} {166,160,163} := by
  apply block (addRow v77 (addRow v66 (addRow v9 (addRow v0 emptyRows)))); decide +kernel

private theorem case712 : Goal {158,156,167,168,161,162} {169,166,160,163} := by
  apply block (addRow v70 (addRow v66 (addRow v0 emptyRows))); decide +kernel

private theorem case713 : Goal {158,156,167,168,161,162} {166,160,163} := by
  exact splitOn 169 case711 case712

private theorem case714 : Goal {156,167,168,161,162} {158,166,160,163} := by
  apply block (addRow v128 (addRow v66 (addRow v9 emptyRows))); decide +kernel

private theorem case715 : Goal {156,167,168,161,162} {166,160,163} := by
  exact splitOn 158 case713 case714

private theorem case716 : Goal {169,167,168,161,162} {156,166,160,163} := by
  apply block (addRow v77 (addRow v128 (addRow v137 emptyRows))); decide +kernel

private theorem case717 : Goal {167,168,161,162} {169,156,166,160,163} := by
  apply block (addRow v45 (addRow v128 emptyRows)); decide +kernel

private theorem case718 : Goal {167,168,161,162} {156,166,160,163} := by
  exact splitOn 169 case716 case717

private theorem case719 : Goal {167,168,161,162} {166,160,163} := by
  exact splitOn 156 case715 case718

private theorem case720 : Goal {167,168,161,162} {160,163} := by
  exact splitOn 166 case710 case719

private theorem case721 : Goal {156,154,166,158,159,168,161,162} {167,160,163} := by
  apply block (addRow v22 (addRow v144 (addRow v6 (addRow v0 emptyRows)))); decide +kernel

private theorem case722 : Goal {164,154,166,158,159,168,161,162} {156,167,160,163} := by
  apply block (addRow v121 (addRow v22 (addRow v142 emptyRows))); decide +kernel

private theorem case723 : Goal {154,166,158,159,168,161,162} {164,156,167,160,163} := by
  apply block (addRow v108 (addRow v139 emptyRows)); decide +kernel

private theorem case724 : Goal {154,166,158,159,168,161,162} {156,167,160,163} := by
  exact splitOn 164 case722 case723

private theorem case725 : Goal {154,166,158,159,168,161,162} {167,160,163} := by
  exact splitOn 156 case721 case724

private theorem case726 : Goal {164,157,166,158,159,168,161,162} {154,167,160,163} := by
  apply block (addRow v130 (addRow v121 (addRow v142 emptyRows))); decide +kernel

private theorem case727 : Goal {157,166,158,159,168,161,162} {164,154,167,160,163} := by
  apply block (addRow v77 (addRow v95 emptyRows)); decide +kernel

private theorem case728 : Goal {157,166,158,159,168,161,162} {154,167,160,163} := by
  exact splitOn 164 case726 case727

private theorem case729 : Goal {166,158,159,168,161,162} {157,154,167,160,163} := by
  apply block (addRow v144 (addRow v142 emptyRows)); decide +kernel

private theorem case730 : Goal {166,158,159,168,161,162} {154,167,160,163} := by
  exact splitOn 157 case728 case729

private theorem case731 : Goal {166,158,159,168,161,162} {167,160,163} := by
  exact splitOn 154 case725 case730

private theorem case732 : Goal {158,159,168,161,162} {166,167,160,163} := by
  apply block (addRow v45 (addRow v68 (addRow v0 emptyRows))); decide +kernel

private theorem case733 : Goal {158,159,168,161,162} {167,160,163} := by
  exact splitOn 166 case731 case732

private theorem case734 : Goal {164,159,168,161,162} {158,167,160,163} := by
  apply block (addRow v143 (addRow v51 (addRow v147 emptyRows))); decide +kernel

private theorem case735 : Goal {156,159,168,161,162} {164,158,167,160,163} := by
  apply block (addRow v144 (addRow v95 emptyRows)); decide +kernel

private theorem case736 : Goal {159,168,161,162} {156,164,158,167,160,163} := by
  apply block (addRow v139 emptyRows); decide +kernel

private theorem case737 : Goal {159,168,161,162} {164,158,167,160,163} := by
  exact splitOn 156 case735 case736

private theorem case738 : Goal {159,168,161,162} {158,167,160,163} := by
  exact splitOn 164 case734 case737

private theorem case739 : Goal {159,168,161,162} {167,160,163} := by
  exact splitOn 158 case733 case738

private theorem case740 : Goal {156,154,168,161,162} {159,167,160,163} := by
  apply block (addRow v102 (addRow v144 (addRow v0 emptyRows))); decide +kernel

private theorem case741 : Goal {154,168,161,162} {156,159,167,160,163} := by
  apply block (addRow v44 (addRow v139 emptyRows)); decide +kernel

private theorem case742 : Goal {154,168,161,162} {159,167,160,163} := by
  exact splitOn 156 case740 case741

private theorem case743 : Goal {170,168,161,162} {154,159,167,160,163} := by
  apply block (addRow v45 (addRow v144 emptyRows)); decide +kernel

private theorem case744 : Goal {168,161,162} {170,154,159,167,160,163} := by
  apply block (addRow v102 emptyRows); decide +kernel

private theorem case745 : Goal {168,161,162} {154,159,167,160,163} := by
  exact splitOn 170 case743 case744

private theorem case746 : Goal {168,161,162} {159,167,160,163} := by
  exact splitOn 154 case742 case745

private theorem case747 : Goal {168,161,162} {167,160,163} := by
  exact splitOn 159 case739 case746

private theorem case748 : Goal {168,161,162} {160,163} := by
  exact splitOn 167 case720 case747

private theorem case749 : Goal {159,166,164,158,161,162} {168,160,163} := by
  apply block (addRow v148 (addRow v121 (addRow v22 (addRow v142 emptyRows)))); decide +kernel

private theorem case750 : Goal {167,166,164,158,161,162} {159,168,160,163} := by
  apply block (addRow v70 (addRow v50 (addRow v6 emptyRows))); decide +kernel

private theorem case751 : Goal {154,166,164,158,161,162} {167,159,168,160,163} := by
  apply block (addRow v149 (addRow v6 emptyRows)); decide +kernel

private theorem case752 : Goal {166,164,158,161,162} {154,167,159,168,160,163} := by
  apply block (addRow v145 emptyRows); decide +kernel

private theorem case753 : Goal {166,164,158,161,162} {167,159,168,160,163} := by
  exact splitOn 154 case751 case752

private theorem case754 : Goal {166,164,158,161,162} {159,168,160,163} := by
  exact splitOn 167 case750 case753

private theorem case755 : Goal {166,164,158,161,162} {168,160,163} := by
  exact splitOn 159 case749 case754

private theorem case756 : Goal {155,164,158,161,162} {166,168,160,163} := by
  apply block (addRow v45 (addRow v137 (addRow v68 emptyRows))); decide +kernel

private theorem case757 : Goal {164,158,161,162} {155,166,168,160,163} := by
  apply block (addRow v70 (addRow v68 emptyRows)); decide +kernel

private theorem case758 : Goal {164,158,161,162} {166,168,160,163} := by
  exact splitOn 155 case756 case757

private theorem case759 : Goal {164,158,161,162} {168,160,163} := by
  exact splitOn 166 case755 case758

private theorem case760 : Goal {167,155,158,161,162} {164,168,160,163} := by
  apply block (addRow v106 (addRow v59 (addRow v137 emptyRows))); decide +kernel

private theorem case761 : Goal {156,155,158,161,162} {167,164,168,160,163} := by
  apply block (addRow v41 (addRow v6 emptyRows)); decide +kernel

private theorem case762 : Goal {155,158,161,162} {156,167,164,168,160,163} := by
  apply block (addRow v108 emptyRows); decide +kernel

private theorem case763 : Goal {155,158,161,162} {167,164,168,160,163} := by
  exact splitOn 156 case761 case762

private theorem case764 : Goal {155,158,161,162} {164,168,160,163} := by
  exact splitOn 167 case760 case763

private theorem case765 : Goal {156,158,161,162} {155,164,168,160,163} := by
  apply block (addRow v143 (addRow v6 emptyRows)); decide +kernel

private theorem case766 : Goal {158,161,162} {156,155,164,168,160,163} := by
  apply block (addRow v50 emptyRows); decide +kernel

private theorem case767 : Goal {158,161,162} {155,164,168,160,163} := by
  exact splitOn 156 case765 case766

private theorem case768 : Goal {158,161,162} {164,168,160,163} := by
  exact splitOn 155 case764 case767

private theorem case769 : Goal {158,161,162} {168,160,163} := by
  exact splitOn 164 case759 case768

private theorem case770 : Goal {166,165,164,161,162} {158,168,160,163} := by
  apply block (addRow v50 (addRow v149 (addRow v22 emptyRows))); decide +kernel

private theorem case771 : Goal {165,164,161,162} {166,158,168,160,163} := by
  apply block (addRow v143 (addRow v137 emptyRows)); decide +kernel

private theorem case772 : Goal {165,164,161,162} {158,168,160,163} := by
  exact splitOn 166 case770 case771

private theorem case773 : Goal {164,161,162} {165,158,168,160,163} := by
  apply block (addRow v145 (addRow v58 emptyRows)); decide +kernel

private theorem case774 : Goal {164,161,162} {158,168,160,163} := by
  exact splitOn 165 case772 case773

private theorem case775 : Goal {161,162} {164,158,168,160,163} := by
  apply block (addRow v145 (addRow v137 emptyRows)); decide +kernel

private theorem case776 : Goal {161,162} {158,168,160,163} := by
  exact splitOn 164 case774 case775

private theorem case777 : Goal {161,162} {168,160,163} := by
  exact splitOn 158 case769 case776

private theorem case778 : Goal {161,162} {160,163} := by
  exact splitOn 168 case748 case777

private theorem case779 : Goal {161,162} {163} := by
  exact splitOn 160 case709 case778

private theorem case780 : Goal {159,156,164,154,158,160,165,162} {161,163} := by
  apply block (addRow v9 (addRow v98 (addRow v150 (addRow v30 (addRow v31 emptyRows))))); decide +kernel

private theorem case781 : Goal {168,156,164,154,158,160,165,162} {159,161,163} := by
  apply block (addRow v39 (addRow v118 (addRow v151 (addRow v24 emptyRows)))); decide +kernel

private theorem case782 : Goal {156,164,154,158,160,165,162} {168,159,161,163} := by
  apply block (addRow v152 (addRow v29 (addRow v30 emptyRows))); decide +kernel

private theorem case783 : Goal {156,164,154,158,160,165,162} {159,161,163} := by
  exact splitOn 168 case781 case782

private theorem case784 : Goal {156,164,154,158,160,165,162} {161,163} := by
  exact splitOn 159 case780 case783

private theorem case785 : Goal {164,154,158,160,165,162} {156,161,163} := by
  apply block (addRow v44 (addRow v73 (addRow v31 (addRow v30 emptyRows)))); decide +kernel

private theorem case786 : Goal {164,154,158,160,165,162} {161,163} := by
  exact splitOn 156 case784 case785

private theorem case787 : Goal {154,158,160,165,162} {164,161,163} := by
  apply block (addRow v44 (addRow v73 (addRow v31 (addRow v30 emptyRows)))); decide +kernel

private theorem case788 : Goal {154,158,160,165,162} {161,163} := by
  exact splitOn 164 case786 case787

private theorem case789 : Goal {156,159,158,160,165,162} {154,161,163} := by
  apply block (addRow v108 (addRow v153 (addRow v82 (addRow v31 emptyRows)))); decide +kernel

private theorem case790 : Goal {159,158,160,165,162} {156,154,161,163} := by
  apply block (addRow v47 (addRow v150 (addRow v31 emptyRows))); decide +kernel

private theorem case791 : Goal {159,158,160,165,162} {154,161,163} := by
  exact splitOn 156 case789 case790

private theorem case792 : Goal {170,168,158,160,165,162} {159,154,161,163} := by
  apply block (addRow v70 (addRow v89 (addRow v93 emptyRows))); decide +kernel

private theorem case793 : Goal {169,168,158,160,165,162} {170,159,154,161,163} := by
  apply block (addRow v9 (addRow v93 emptyRows)); decide +kernel

private theorem case794 : Goal {168,158,160,165,162} {169,170,159,154,161,163} := by
  apply block (addRow v17 emptyRows); decide +kernel

private theorem case795 : Goal {168,158,160,165,162} {170,159,154,161,163} := by
  exact splitOn 169 case793 case794

private theorem case796 : Goal {168,158,160,165,162} {159,154,161,163} := by
  exact splitOn 170 case792 case795

private theorem case797 : Goal {170,158,160,165,162} {168,159,154,161,163} := by
  apply block (addRow v118 (addRow v91 emptyRows)); decide +kernel

private theorem case798 : Goal {158,160,165,162} {170,168,159,154,161,163} := by
  apply block (addRow v40 emptyRows); decide +kernel

private theorem case799 : Goal {158,160,165,162} {168,159,154,161,163} := by
  exact splitOn 170 case797 case798

private theorem case800 : Goal {158,160,165,162} {159,154,161,163} := by
  exact splitOn 168 case796 case799

private theorem case801 : Goal {158,160,165,162} {154,161,163} := by
  exact splitOn 159 case791 case800

private theorem case802 : Goal {158,160,165,162} {161,163} := by
  exact splitOn 154 case788 case801

private theorem case803 : Goal {166,164,160,165,162} {158,161,163} := by
  apply block (addRow v40 (addRow v118 (addRow v150 (addRow v24 emptyRows)))); decide +kernel

private theorem case804 : Goal {169,168,164,160,165,162} {166,158,161,163} := by
  apply block (addRow v124 (addRow v9 (addRow v93 emptyRows))); decide +kernel

private theorem case805 : Goal {168,164,160,165,162} {169,166,158,161,163} := by
  apply block (addRow v118 (addRow v17 emptyRows)); decide +kernel

private theorem case806 : Goal {168,164,160,165,162} {166,158,161,163} := by
  exact splitOn 169 case804 case805

private theorem case807 : Goal {164,160,165,162} {168,166,158,161,163} := by
  apply block (addRow v40 (addRow v118 emptyRows)); decide +kernel

private theorem case808 : Goal {164,160,165,162} {166,158,161,163} := by
  exact splitOn 168 case806 case807

private theorem case809 : Goal {164,160,165,162} {158,161,163} := by
  exact splitOn 166 case803 case808

private theorem case810 : Goal {156,168,167,160,165,162} {164,158,161,163} := by
  apply block (addRow v103 (addRow v64 (addRow v9 emptyRows))); decide +kernel

private theorem case811 : Goal {168,167,160,165,162} {156,164,158,161,163} := by
  apply block (addRow v73 (addRow v93 emptyRows)); decide +kernel

private theorem case812 : Goal {168,167,160,165,162} {164,158,161,163} := by
  exact splitOn 156 case810 case811

private theorem case813 : Goal {155,167,160,165,162} {168,164,158,161,163} := by
  apply block (addRow v75 (addRow v29 emptyRows)); decide +kernel

private theorem case814 : Goal {167,160,165,162} {155,168,164,158,161,163} := by
  apply block (addRow v73 emptyRows); decide +kernel

private theorem case815 : Goal {167,160,165,162} {168,164,158,161,163} := by
  exact splitOn 155 case813 case814

private theorem case816 : Goal {167,160,165,162} {164,158,161,163} := by
  exact splitOn 168 case812 case815

private theorem case817 : Goal {160,165,162} {167,164,158,161,163} := by
  apply block (addRow v89 (addRow v29 emptyRows)); decide +kernel

private theorem case818 : Goal {160,165,162} {164,158,161,163} := by
  exact splitOn 167 case816 case817

private theorem case819 : Goal {160,165,162} {158,161,163} := by
  exact splitOn 164 case809 case818

private theorem case820 : Goal {160,165,162} {161,163} := by
  exact splitOn 158 case802 case819

private theorem case821 : Goal {168,166,156,165,162} {160,161,163} := by
  apply block (addRow v151 (addRow v150 (addRow v9 (addRow v89 emptyRows)))); decide +kernel

private theorem case822 : Goal {159,164,166,156,165,162} {168,160,161,163} := by
  apply block (addRow v142 (addRow v51 (addRow v22 emptyRows))); decide +kernel

private theorem case823 : Goal {154,164,166,156,165,162} {159,168,160,161,163} := by
  apply block (addRow v88 (addRow v27 emptyRows)); decide +kernel

private theorem case824 : Goal {164,166,156,165,162} {154,159,168,160,161,163} := by
  apply block (addRow v102 emptyRows); decide +kernel

private theorem case825 : Goal {164,166,156,165,162} {159,168,160,161,163} := by
  exact splitOn 154 case823 case824

private theorem case826 : Goal {164,166,156,165,162} {168,160,161,163} := by
  exact splitOn 159 case822 case825

private theorem case827 : Goal {166,156,165,162} {164,168,160,161,163} := by
  apply block (addRow v44 (addRow v41 emptyRows)); decide +kernel

private theorem case828 : Goal {166,156,165,162} {168,160,161,163} := by
  exact splitOn 164 case826 case827

private theorem case829 : Goal {166,156,165,162} {160,161,163} := by
  exact splitOn 168 case821 case828

private theorem case830 : Goal {169,168,156,165,162} {166,160,161,163} := by
  apply block (addRow v77 (addRow v95 (addRow v9 emptyRows))); decide +kernel

private theorem case831 : Goal {168,156,165,162} {169,166,160,161,163} := by
  apply block (addRow v70 (addRow v95 emptyRows)); decide +kernel

private theorem case832 : Goal {168,156,165,162} {166,160,161,163} := by
  exact splitOn 169 case830 case831

private theorem case833 : Goal {156,165,162} {168,166,160,161,163} := by
  apply block (addRow v44 (addRow v41 emptyRows)); decide +kernel

private theorem case834 : Goal {156,165,162} {166,160,161,163} := by
  exact splitOn 168 case832 case833

private theorem case835 : Goal {156,165,162} {160,161,163} := by
  exact splitOn 166 case829 case834

private theorem case836 : Goal {164,166,165,162} {156,160,161,163} := by
  apply block (addRow v47 (addRow v149 (addRow v22 emptyRows))); decide +kernel

private theorem case837 : Goal {166,165,162} {164,156,160,161,163} := by
  apply block (addRow v108 (addRow v47 emptyRows)); decide +kernel

private theorem case838 : Goal {166,165,162} {156,160,161,163} := by
  exact splitOn 164 case836 case837

private theorem case839 : Goal {169,165,162} {166,156,160,161,163} := by
  apply block (addRow v44 (addRow v47 emptyRows)); decide +kernel

private theorem case840 : Goal {165,162} {169,166,156,160,161,163} := by
  apply block (addRow v69 emptyRows); decide +kernel

private theorem case841 : Goal {165,162} {166,156,160,161,163} := by
  exact splitOn 169 case839 case840

private theorem case842 : Goal {165,162} {156,160,161,163} := by
  exact splitOn 166 case838 case841

private theorem case843 : Goal {165,162} {160,161,163} := by
  exact splitOn 156 case835 case842

private theorem case844 : Goal {165,162} {161,163} := by
  exact splitOn 160 case820 case843

private theorem case845 : Goal {160,157,159,156,158,162} {165,161,163} := by
  apply block (addRow v154 (addRow v151 (addRow v41 (addRow v82 emptyRows)))); decide +kernel

private theorem case846 : Goal {155,157,159,156,158,162} {160,165,161,163} := by
  apply block (addRow v102 (addRow v108 (addRow v95 emptyRows))); decide +kernel

private theorem case847 : Goal {157,159,156,158,162} {155,160,165,161,163} := by
  apply block (addRow v69 (addRow v151 emptyRows)); decide +kernel

private theorem case848 : Goal {157,159,156,158,162} {160,165,161,163} := by
  exact splitOn 155 case846 case847

private theorem case849 : Goal {157,159,156,158,162} {165,161,163} := by
  exact splitOn 160 case845 case848

private theorem case850 : Goal {160,159,156,158,162} {157,165,161,163} := by
  apply block (addRow v96 (addRow v153 (addRow v82 emptyRows))); decide +kernel

private theorem case851 : Goal {159,156,158,162} {160,157,165,161,163} := by
  apply block (addRow v148 (addRow v142 emptyRows)); decide +kernel

private theorem case852 : Goal {159,156,158,162} {157,165,161,163} := by
  exact splitOn 160 case850 case851

private theorem case853 : Goal {159,156,158,162} {165,161,163} := by
  exact splitOn 157 case849 case852

private theorem case854 : Goal {170,168,156,158,162} {159,165,161,163} := by
  apply block (addRow v154 (addRow v151 (addRow v89 emptyRows))); decide +kernel

private theorem case855 : Goal {154,168,156,158,162} {170,159,165,161,163} := by
  apply block (addRow v148 (addRow v151 emptyRows)); decide +kernel

private theorem case856 : Goal {168,156,158,162} {154,170,159,165,161,163} := by
  apply block (addRow v40 emptyRows); decide +kernel

private theorem case857 : Goal {168,156,158,162} {170,159,165,161,163} := by
  exact splitOn 154 case855 case856

private theorem case858 : Goal {168,156,158,162} {159,165,161,163} := by
  exact splitOn 170 case854 case857

private theorem case859 : Goal {156,158,162} {168,159,165,161,163} := by
  apply block (addRow v154 (addRow v148 emptyRows)); decide +kernel

private theorem case860 : Goal {156,158,162} {159,165,161,163} := by
  exact splitOn 168 case858 case859

private theorem case861 : Goal {156,158,162} {165,161,163} := by
  exact splitOn 159 case853 case860

private theorem case862 : Goal {166,167,155,157,158,162} {156,165,161,163} := by
  apply block (addRow v148 (addRow v108 (addRow v75 emptyRows))); decide +kernel

private theorem case863 : Goal {167,155,157,158,162} {166,156,165,161,163} := by
  apply block (addRow v69 (addRow v148 emptyRows)); decide +kernel

private theorem case864 : Goal {167,155,157,158,162} {156,165,161,163} := by
  exact splitOn 166 case862 case863

private theorem case865 : Goal {166,155,157,158,162} {167,156,165,161,163} := by
  apply block (addRow v155 (addRow v108 emptyRows)); decide +kernel

private theorem case866 : Goal {155,157,158,162} {166,167,156,165,161,163} := by
  apply block (addRow v40 emptyRows); decide +kernel

private theorem case867 : Goal {155,157,158,162} {167,156,165,161,163} := by
  exact splitOn 166 case865 case866

private theorem case868 : Goal {155,157,158,162} {156,165,161,163} := by
  exact splitOn 167 case864 case867

private theorem case869 : Goal {157,158,162} {155,156,165,161,163} := by
  apply block (addRow v44 (addRow v69 emptyRows)); decide +kernel

private theorem case870 : Goal {157,158,162} {156,165,161,163} := by
  exact splitOn 155 case868 case869

private theorem case871 : Goal {158,162} {157,156,165,161,163} := by
  apply block (addRow v148 (addRow v142 emptyRows)); decide +kernel

private theorem case872 : Goal {158,162} {156,165,161,163} := by
  exact splitOn 157 case870 case871

private theorem case873 : Goal {158,162} {165,161,163} := by
  exact splitOn 156 case861 case872

private theorem case874 : Goal {155,156,157,162} {158,165,161,163} := by
  apply block (addRow v75 (addRow v102 (addRow v95 emptyRows))); decide +kernel

private theorem case875 : Goal {156,157,162} {155,158,165,161,163} := by
  apply block (addRow v73 (addRow v89 emptyRows)); decide +kernel

private theorem case876 : Goal {156,157,162} {158,165,161,163} := by
  exact splitOn 155 case874 case875

private theorem case877 : Goal {157,162} {156,158,165,161,163} := by
  apply block (addRow v40 (addRow v69 emptyRows)); decide +kernel

private theorem case878 : Goal {157,162} {158,165,161,163} := by
  exact splitOn 156 case876 case877

private theorem case879 : Goal {162} {157,158,165,161,163} := by
  apply block (addRow v84 (addRow v89 emptyRows)); decide +kernel

private theorem case880 : Goal {162} {158,165,161,163} := by
  exact splitOn 157 case878 case879

private theorem case881 : Goal {162} {165,161,163} := by
  exact splitOn 158 case873 case880

private theorem case882 : Goal {162} {161,163} := by
  exact splitOn 165 case844 case881

private theorem case883 : Goal {162} {163} := by
  exact splitOn 161 case779 case882

private theorem case884 : Goal {158,168,160,164,154,161} {162,163} := by
  apply block (addRow v77 (addRow v59 (addRow v78 (addRow v24 (addRow v119 emptyRows))))); decide +kernel

private theorem case885 : Goal {166,168,160,164,154,161} {158,162,163} := by
  apply block (addRow v120 (addRow v156 (addRow v119 (addRow v24 emptyRows)))); decide +kernel

private theorem case886 : Goal {168,160,164,154,161} {166,158,162,163} := by
  apply block (addRow v17 (addRow v78 (addRow v119 emptyRows))); decide +kernel

private theorem case887 : Goal {168,160,164,154,161} {158,162,163} := by
  exact splitOn 166 case885 case886

private theorem case888 : Goal {168,160,164,154,161} {162,163} := by
  exact splitOn 158 case884 case887

private theorem case889 : Goal {156,158,160,164,154,161} {168,162,163} := by
  apply block (addRow v88 (addRow v153 (addRow v59 (addRow v6 emptyRows)))); decide +kernel

private theorem case890 : Goal {167,158,160,164,154,161} {156,168,162,163} := by
  apply block (addRow v70 (addRow v68 (addRow v84 emptyRows))); decide +kernel

private theorem case891 : Goal {158,160,164,154,161} {167,156,168,162,163} := by
  apply block (addRow v45 (addRow v68 emptyRows)); decide +kernel

private theorem case892 : Goal {158,160,164,154,161} {156,168,162,163} := by
  exact splitOn 167 case890 case891

private theorem case893 : Goal {158,160,164,154,161} {168,162,163} := by
  exact splitOn 156 case889 case892

private theorem case894 : Goal {167,160,164,154,161} {158,168,162,163} := by
  apply block (addRow v98 (addRow v157 (addRow v84 emptyRows))); decide +kernel

private theorem case895 : Goal {160,164,154,161} {167,158,168,162,163} := by
  apply block (addRow v45 (addRow v79 emptyRows)); decide +kernel

private theorem case896 : Goal {160,164,154,161} {158,168,162,163} := by
  exact splitOn 167 case894 case895

private theorem case897 : Goal {160,164,154,161} {168,162,163} := by
  exact splitOn 158 case893 case896

private theorem case898 : Goal {160,164,154,161} {162,163} := by
  exact splitOn 168 case888 case897

private theorem case899 : Goal {155,158,164,154,161} {160,162,163} := by
  apply block (addRow v45 (addRow v131 (addRow v68 (addRow v59 emptyRows)))); decide +kernel

private theorem case900 : Goal {158,164,154,161} {155,160,162,163} := by
  apply block (addRow v70 (addRow v147 (addRow v6 emptyRows))); decide +kernel

private theorem case901 : Goal {158,164,154,161} {160,162,163} := by
  exact splitOn 155 case899 case900

private theorem case902 : Goal {164,154,161} {158,160,162,163} := by
  apply block (addRow v129 (addRow v98 (addRow v131 emptyRows))); decide +kernel

private theorem case903 : Goal {164,154,161} {160,162,163} := by
  exact splitOn 158 case901 case902

private theorem case904 : Goal {164,154,161} {162,163} := by
  exact splitOn 160 case898 case903

private theorem case905 : Goal {157,159,166,160,167,158,154,161} {164,162,163} := by
  apply block (addRow v108 (addRow v82 (addRow v79 (addRow v78 emptyRows)))); decide +kernel

private theorem case906 : Goal {159,166,160,167,158,154,161} {157,164,162,163} := by
  apply block (addRow v50 (addRow v43 (addRow v6 emptyRows))); decide +kernel

private theorem case907 : Goal {159,166,160,167,158,154,161} {164,162,163} := by
  exact splitOn 157 case905 case906

private theorem case908 : Goal {166,160,167,158,154,161} {159,164,162,163} := by
  apply block (addRow v50 (addRow v43 (addRow v6 emptyRows))); decide +kernel

private theorem case909 : Goal {166,160,167,158,154,161} {164,162,163} := by
  exact splitOn 159 case907 case908

private theorem case910 : Goal {160,167,158,154,161} {166,164,162,163} := by
  apply block (addRow v44 (addRow v78 (addRow v59 emptyRows))); decide +kernel

private theorem case911 : Goal {160,167,158,154,161} {164,162,163} := by
  exact splitOn 166 case909 case910

private theorem case912 : Goal {167,158,154,161} {160,164,162,163} := by
  apply block (addRow v50 (addRow v146 (addRow v59 emptyRows))); decide +kernel

private theorem case913 : Goal {167,158,154,161} {164,162,163} := by
  exact splitOn 160 case911 case912

private theorem case914 : Goal {166,157,158,154,161} {167,164,162,163} := by
  apply block (addRow v108 (addRow v158 (addRow v6 emptyRows))); decide +kernel

private theorem case915 : Goal {157,158,154,161} {166,167,164,162,163} := by
  apply block (addRow v88 (addRow v78 emptyRows)); decide +kernel

private theorem case916 : Goal {157,158,154,161} {167,164,162,163} := by
  exact splitOn 166 case914 case915

private theorem case917 : Goal {158,154,161} {157,167,164,162,163} := by
  apply block (addRow v159 (addRow v6 emptyRows)); decide +kernel

private theorem case918 : Goal {158,154,161} {167,164,162,163} := by
  exact splitOn 157 case916 case917

private theorem case919 : Goal {158,154,161} {164,162,163} := by
  exact splitOn 167 case913 case918

private theorem case920 : Goal {168,167,160,154,161} {158,164,162,163} := by
  apply block (addRow v160 (addRow v123 (addRow v78 emptyRows))); decide +kernel

private theorem case921 : Goal {167,160,154,161} {168,158,164,162,163} := by
  apply block (addRow v117 (addRow v79 emptyRows)); decide +kernel

private theorem case922 : Goal {167,160,154,161} {158,164,162,163} := by
  exact splitOn 168 case920 case921

private theorem case923 : Goal {160,154,161} {167,158,164,162,163} := by
  apply block (addRow v45 (addRow v78 emptyRows)); decide +kernel

private theorem case924 : Goal {160,154,161} {158,164,162,163} := by
  exact splitOn 167 case922 case923

private theorem case925 : Goal {154,161} {160,158,164,162,163} := by
  apply block (addRow v45 (addRow v146 emptyRows)); decide +kernel

private theorem case926 : Goal {154,161} {158,164,162,163} := by
  exact splitOn 160 case924 case925

private theorem case927 : Goal {154,161} {164,162,163} := by
  exact splitOn 158 case919 case926

private theorem case928 : Goal {154,161} {162,163} := by
  exact splitOn 164 case904 case927

private theorem case929 : Goal {167,155,164,158,161} {154,162,163} := by
  apply block (addRow v45 (addRow v66 (addRow v112 (addRow v61 emptyRows)))); decide +kernel

private theorem case930 : Goal {170,159,155,164,158,161} {167,154,162,163} := by
  apply block (addRow v45 (addRow v153 (addRow v130 emptyRows))); decide +kernel

private theorem case931 : Goal {157,159,155,164,158,161} {170,167,154,162,163} := by
  apply block (addRow v58 (addRow v68 emptyRows)); decide +kernel

private theorem case932 : Goal {159,155,164,158,161} {157,170,167,154,162,163} := by
  apply block (addRow v17 emptyRows); decide +kernel

private theorem case933 : Goal {159,155,164,158,161} {170,167,154,162,163} := by
  exact splitOn 157 case931 case932

private theorem case934 : Goal {159,155,164,158,161} {167,154,162,163} := by
  exact splitOn 170 case930 case933

private theorem case935 : Goal {170,155,164,158,161} {159,167,154,162,163} := by
  apply block (addRow v154 (addRow v45 emptyRows)); decide +kernel

private theorem case936 : Goal {155,164,158,161} {170,159,167,154,162,163} := by
  apply block (addRow v17 emptyRows); decide +kernel

private theorem case937 : Goal {155,164,158,161} {159,167,154,162,163} := by
  exact splitOn 170 case935 case936

private theorem case938 : Goal {155,164,158,161} {167,154,162,163} := by
  exact splitOn 159 case934 case937

private theorem case939 : Goal {155,164,158,161} {154,162,163} := by
  exact splitOn 167 case929 case938

private theorem case940 : Goal {164,158,161} {155,154,162,163} := by
  apply block (addRow v118 (addRow v62 (addRow v68 emptyRows))); decide +kernel

private theorem case941 : Goal {164,158,161} {154,162,163} := by
  exact splitOn 155 case939 case940

private theorem case942 : Goal {155,167,158,161} {164,154,162,163} := by
  apply block (addRow v91 (addRow v66 (addRow v43 emptyRows))); decide +kernel

private theorem case943 : Goal {167,158,161} {155,164,154,162,163} := by
  apply block (addRow v50 (addRow v82 emptyRows)); decide +kernel

private theorem case944 : Goal {167,158,161} {164,154,162,163} := by
  exact splitOn 155 case942 case943

private theorem case945 : Goal {158,161} {167,164,154,162,163} := by
  apply block (addRow v91 (addRow v108 emptyRows)); decide +kernel

private theorem case946 : Goal {158,161} {164,154,162,163} := by
  exact splitOn 167 case944 case945

private theorem case947 : Goal {158,161} {154,162,163} := by
  exact splitOn 164 case941 case946

private theorem case948 : Goal {164,161} {158,154,162,163} := by
  apply block (addRow v118 (addRow v58 (addRow v62 emptyRows))); decide +kernel

private theorem case949 : Goal {155,161} {164,158,154,162,163} := by
  apply block (addRow v45 (addRow v66 emptyRows)); decide +kernel

private theorem case950 : Goal {161} {155,164,158,154,162,163} := by
  apply block (addRow v50 emptyRows); decide +kernel

private theorem case951 : Goal {161} {164,158,154,162,163} := by
  exact splitOn 155 case949 case950

private theorem case952 : Goal {161} {158,154,162,163} := by
  exact splitOn 164 case948 case951

private theorem case953 : Goal {161} {154,162,163} := by
  exact splitOn 158 case947 case952

private theorem case954 : Goal {161} {162,163} := by
  exact splitOn 154 case928 case953

private theorem case955 : Goal {166,156,154,164,158,160} {161,162,163} := by
  apply block (addRow v102 (addRow v154 (addRow v96 (addRow v24 emptyRows)))); decide +kernel

private theorem case956 : Goal {170,156,154,164,158,160} {166,161,162,163} := by
  apply block (addRow v70 (addRow v88 (addRow v153 emptyRows))); decide +kernel

private theorem case957 : Goal {156,154,164,158,160} {170,166,161,162,163} := by
  apply block (addRow v84 (addRow v98 emptyRows)); decide +kernel

private theorem case958 : Goal {156,154,164,158,160} {166,161,162,163} := by
  exact splitOn 170 case956 case957

private theorem case959 : Goal {156,154,164,158,160} {161,162,163} := by
  exact splitOn 166 case955 case958

private theorem case960 : Goal {154,164,158,160} {156,161,162,163} := by
  apply block (addRow v44 (addRow v84 (addRow v24 emptyRows))); decide +kernel

private theorem case961 : Goal {154,164,158,160} {161,162,163} := by
  exact splitOn 156 case959 case960

private theorem case962 : Goal {156,159,164,158,160} {154,161,162,163} := by
  apply block (addRow v108 (addRow v82 (addRow v153 emptyRows))); decide +kernel

private theorem case963 : Goal {79,159,164,158,160} {156,154,161,162,163} := by
  apply block (addRow v124 (addRow v17 emptyRows)); decide +kernel

private theorem case964 : Goal {159,164,158,160} {79,156,154,161,162,163} := by
  apply block (addRow v91 emptyRows); decide +kernel

private theorem case965 : Goal {159,164,158,160} {156,154,161,162,163} := by
  exact splitOn 79 case963 case964

private theorem case966 : Goal {159,164,158,160} {154,161,162,163} := by
  exact splitOn 156 case962 case965

private theorem case967 : Goal {170,164,158,160} {159,154,161,162,163} := by
  apply block (addRow v70 (addRow v154 emptyRows)); decide +kernel

private theorem case968 : Goal {164,158,160} {170,159,154,161,162,163} := by
  apply block (addRow v17 emptyRows); decide +kernel

private theorem case969 : Goal {164,158,160} {159,154,161,162,163} := by
  exact splitOn 170 case967 case968

private theorem case970 : Goal {164,158,160} {154,161,162,163} := by
  exact splitOn 159 case966 case969

private theorem case971 : Goal {164,158,160} {161,162,163} := by
  exact splitOn 154 case961 case970

private theorem case972 : Goal {156,154,159,158,160} {164,161,162,163} := by
  apply block (addRow v152 (addRow v96 (addRow v82 emptyRows))); decide +kernel

private theorem case973 : Goal {154,159,158,160} {156,164,161,162,163} := by
  apply block (addRow v91 (addRow v108 emptyRows)); decide +kernel

private theorem case974 : Goal {154,159,158,160} {164,161,162,163} := by
  exact splitOn 156 case972 case973

private theorem case975 : Goal {159,158,160} {154,164,161,162,163} := by
  apply block (addRow v108 (addRow v82 emptyRows)); decide +kernel

private theorem case976 : Goal {159,158,160} {164,161,162,163} := by
  exact splitOn 154 case974 case975

private theorem case977 : Goal {154,158,160} {159,164,161,162,163} := by
  apply block (addRow v88 (addRow v44 emptyRows)); decide +kernel

private theorem case978 : Goal {158,160} {154,159,164,161,162,163} := by
  apply block (addRow v91 emptyRows); decide +kernel

private theorem case979 : Goal {158,160} {159,164,161,162,163} := by
  exact splitOn 154 case977 case978

private theorem case980 : Goal {158,160} {164,161,162,163} := by
  exact splitOn 159 case976 case979

private theorem case981 : Goal {158,160} {161,162,163} := by
  exact splitOn 164 case971 case980

private theorem case982 : Goal {164,154,160} {158,161,162,163} := by
  apply block (addRow v98 (addRow v84 (addRow v24 emptyRows))); decide +kernel

private theorem case983 : Goal {154,160} {164,158,161,162,163} := by
  apply block (addRow v125 (addRow v96 emptyRows)); decide +kernel

private theorem case984 : Goal {154,160} {158,161,162,163} := by
  exact splitOn 164 case982 case983

private theorem case985 : Goal {79,164,160} {154,158,161,162,163} := by
  apply block (addRow v124 (addRow v17 emptyRows)); decide +kernel

private theorem case986 : Goal {164,160} {79,154,158,161,162,163} := by
  apply block (addRow v118 emptyRows); decide +kernel

private theorem case987 : Goal {164,160} {154,158,161,162,163} := by
  exact splitOn 79 case985 case986

private theorem case988 : Goal {160} {164,154,158,161,162,163} := by
  apply full; decide +kernel

private theorem case989 : Goal {160} {154,158,161,162,163} := by
  exact splitOn 164 case987 case988

private theorem case990 : Goal {160} {158,161,162,163} := by
  exact splitOn 154 case984 case989

private theorem case991 : Goal {160} {161,162,163} := by
  exact splitOn 158 case981 case990

private theorem case992 : Goal {157,158} {160,161,162,163} := by
  apply block (addRow v70 (addRow v88 (addRow v108 emptyRows))); decide +kernel

private theorem case993 : Goal {158} {157,160,161,162,163} := by
  apply block (addRow v70 (addRow v44 emptyRows)); decide +kernel

private theorem case994 : Goal {158} {160,161,162,163} := by
  exact splitOn 157 case992 case993

private theorem case995 : Goal {156,76,164} {158,160,161,162,163} := by
  apply block (addRow v102 (addRow v98 emptyRows)); decide +kernel

private theorem case996 : Goal {76,164} {156,158,160,161,162,163} := by
  apply block (addRow v124 emptyRows); decide +kernel

private theorem case997 : Goal {76,164} {158,160,161,162,163} := by
  exact splitOn 156 case995 case996

private theorem case998 : Goal {164} {76,158,160,161,162,163} := by
  apply block (addRow v124 emptyRows); decide +kernel

private theorem case999 : Goal {164} {158,160,161,162,163} := by
  exact splitOn 76 case997 case998

private theorem case1000 : Goal ∅ {164,158,160,161,162,163} := by
  apply full; decide +kernel

private theorem case1001 : Goal ∅ {158,160,161,162,163} := by
  exact splitOn 164 case999 case1000

private theorem case1002 : Goal ∅ {160,161,162,163} := by
  exact splitOn 158 case994 case1001

private theorem case1003 : Goal ∅ {161,162,163} := by
  exact splitOn 160 case991 case1002

private theorem case1004 : Goal ∅ {162,163} := by
  exact splitOn 161 case954 case1003

private theorem case1005 : Goal ∅ {163} := by
  exact splitOn 162 case883 case1004

private theorem case1006 : Goal ∅ ∅ := by
  exact splitOn 163 case630 case1005

/-- A set of at least 164 integers from [1,170] with no dissociated
nine must omit exactly one of the five rows listed above. -/
theorem only_possible (A : Finset ℤ) (h : A ⊆ Icc 1 170) (k : 164 ≤ A.card)
    (bad : Obstruction A) :
    A.card = 164 ∧ (Icc 1 170 \ A) ∈ options := by
  have e : (Icc 1 170 \ A).card = 6 ∧ (Icc 1 170 \ A) ∈ options := by
    apply case1006
    · intro T v
      by_contra! he
      have sub : T ⊆ A := by
        intro z m
        by_contra n
        exact he z m (mem_sdiff.mpr ⟨v.1 m,n⟩)
      have c := bad T sub v.2.2
      rw [v.2.1] at c
      omega
    · rw [card_sdiff_of_subset h, Int.card_Icc]
      omega
    · simp
    · exact empty_subset _
  refine ⟨?_,e.2⟩
  rw [card_sdiff_of_subset h, Int.card_Icc] at e
  omega

theorem force_nine (A : Finset ℤ) (h : A ⊆ Icc 1 170) (k : 165 ≤ A.card) :
    ∃ T ⊆ A, AddDissociated (T : Set ℤ) ∧ 9 ≤ T.card := by
  by_contra! e
  have c := (only_possible A h (by omega) (fun S s d => Nat.le_of_lt_succ (e S s d))).1
  omega

#print axioms only_possible
#print axioms force_nine
end Nine
