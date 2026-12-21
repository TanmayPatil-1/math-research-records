import EightTheory
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval

/-!
# A five-omission certificate for the integer interval [1,91]

A valid row has eight members with 256 distinct subset sums. Every
obstruction misses something in each such row. We branch on membership
in the omitted set B. At any node, I is known to be outside B, and P
is known to be inside B. Rows disjoint from P and disjoint from each
other outside I force as many further omissions as there are rows.
-/

open Finset
namespace Eight

def Obstruction (A : Finset ℤ) : Prop :=
  ∀ S ⊆ A, AddDissociated (S : Set ℤ) → S.card ≤ 7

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
  A ⊆ Icc 1 91 ∧ A.card = 8 ∧ AddDissociated (A : Set ℤ)

private theorem row_ok (xs : List ℕ)
    (h : row xs ⊆ Icc 1 91 ∧ (row xs).card = 8 ∧ separate xs = true) : valid (row xs) :=
  ⟨h.1,h.2.1,independent xs h.2.2⟩

private def holes : Finset ℤ := {80,84,85,89,90}

private def Goal (I P : Finset ℤ) : Prop :=
  ∀ B : Finset ℤ, (∀ T, valid T → ∃ x ∈ T, x ∈ B) → B.card ≤ 5 →
    Disjoint I B → P ⊆ B → B = holes

private theorem splitOn {I P : Finset ℤ} (x : ℤ)
    (a : Goal (insert x I) P) (b : Goal I (insert x P)) : Goal I P := by
  intro B miss k dis sub
  by_cases e : x ∈ B
  · exact b B miss k dis (insert_subset e sub)
  · exact a B miss k (disjoint_insert_left.mpr ⟨e,dis⟩) sub

private theorem full {I P : Finset ℤ} (h : P = holes) : Goal I P := by
  subst P
  intro B _ k _ sub
  exact (eq_of_subset_of_card_le sub (by exact k.trans (by decide))).symm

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
    (h : 5 < L.length + P.card ∧ (∀ T ∈ L, Disjoint T P) ∧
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

private theorem v0 : valid (row [11, 22, 44, 83, 86, 88, 89, 90]) := row_ok [11, 22, 44, 83, 86, 88, 89, 90] (by decide +kernel)

private theorem v1 : valid (row [20, 40, 77, 83, 86, 88, 89, 90]) := row_ok [20, 40, 77, 83, 86, 88, 89, 90] (by decide +kernel)

private theorem v2 : valid (row [21, 42, 75, 82, 84, 86, 89, 90]) := row_ok [21, 42, 75, 82, 84, 86, 89, 90] (by decide +kernel)

private theorem v3 : valid (row [39, 63, 74, 80, 84, 85, 86, 88]) := row_ok [39, 63, 74, 80, 84, 85, 86, 88] (by decide +kernel)

private theorem v4 : valid (row [23, 43, 54, 84, 85, 86, 88, 91]) := row_ok [23, 43, 54, 84, 85, 86, 88, 91] (by decide +kernel)

private theorem v5 : valid (row [45, 55, 61, 64, 67, 88, 89, 90]) := row_ok [45, 55, 61, 64, 67, 88, 89, 90] (by decide +kernel)

private theorem v6 : valid (row [40, 62, 74, 80, 84, 85, 86, 88]) := row_ok [40, 62, 74, 80, 84, 85, 86, 88] (by decide +kernel)

private theorem v7 : valid (row [11, 42, 65, 83, 84, 85, 87, 90]) := row_ok [11, 42, 65, 83, 84, 85, 87, 90] (by decide +kernel)

private theorem v8 : valid (row [20, 41, 77, 84, 85, 86, 88, 91]) := row_ok [20, 41, 77, 84, 85, 86, 88, 91] (by decide +kernel)

private theorem v9 : valid (row [21, 43, 76, 82, 83, 86, 88, 90]) := row_ok [21, 43, 76, 82, 83, 86, 88, 90] (by decide +kernel)

private theorem v10 : valid (row [39, 61, 72, 79, 80, 81, 83, 86]) := row_ok [39, 61, 72, 79, 80, 81, 83, 86] (by decide +kernel)

private theorem v11 : valid (row [40, 64, 76, 82, 85, 86, 88, 90]) := row_ok [40, 64, 76, 82, 85, 86, 88, 90] (by decide +kernel)

private theorem v12 : valid (row [39, 61, 72, 78, 82, 83, 84, 86]) := row_ok [39, 61, 72, 78, 82, 83, 84, 86] (by decide +kernel)

private theorem v13 : valid (row [11, 22, 44, 84, 85, 86, 88, 91]) := row_ok [11, 22, 44, 84, 85, 86, 88, 91] (by decide +kernel)

private theorem v14 : valid (row [40, 64, 76, 83, 84, 85, 87, 90]) := row_ok [40, 64, 76, 83, 84, 85, 87, 90] (by decide +kernel)

private theorem v15 : valid (row [41, 61, 77, 78, 79, 81, 84, 90]) := row_ok [41, 61, 77, 78, 79, 81, 84, 90] (by decide +kernel)

private theorem v16 : valid (row [20, 41, 73, 80, 81, 82, 84, 87]) := row_ok [20, 41, 73, 80, 81, 82, 84, 87] (by decide +kernel)

private theorem v17 : valid (row [23, 43, 55, 84, 87, 89, 90, 91]) := row_ok [23, 43, 55, 84, 87, 89, 90, 91] (by decide +kernel)

private theorem v18 : valid (row [39, 62, 73, 79, 83, 84, 85, 87]) := row_ok [39, 62, 73, 79, 83, 84, 85, 87] (by decide +kernel)

private theorem v19 : valid (row [40, 62, 73, 79, 82, 84, 85, 86]) := row_ok [40, 62, 73, 79, 82, 84, 85, 86] (by decide +kernel)

private theorem v20 : valid (row [43, 49, 55, 67, 82, 86, 90, 91]) := row_ok [43, 49, 55, 67, 82, 86, 90, 91] (by decide +kernel)

private theorem v21 : valid (row [21, 42, 76, 81, 83, 86, 89, 90]) := row_ok [21, 42, 76, 81, 83, 86, 89, 90] (by decide +kernel)

private theorem v22 : valid (row [20, 40, 72, 78, 81, 83, 84, 85]) := row_ok [20, 40, 72, 78, 81, 83, 84, 85] (by decide +kernel)

private theorem v23 : valid (row [39, 63, 77, 79, 80, 81, 85, 91]) := row_ok [39, 63, 77, 79, 80, 81, 85, 91] (by decide +kernel)

private theorem v24 : valid (row [41, 62, 76, 77, 80, 83, 85, 90]) := row_ok [41, 62, 76, 77, 80, 83, 85, 90] (by decide +kernel)

private theorem v25 : valid (row [3, 42, 65, 78, 84, 89, 90, 91]) := row_ok [3, 42, 65, 78, 84, 89, 90, 91] (by decide +kernel)

private theorem v26 : valid (row [41, 63, 75, 78, 83, 85, 87, 91]) := row_ok [41, 63, 75, 78, 83, 85, 87, 91] (by decide +kernel)

private theorem v27 : valid (row [41, 63, 75, 80, 81, 85, 87, 89]) := row_ok [41, 63, 75, 80, 81, 85, 87, 89] (by decide +kernel)

private theorem v28 : valid (row [40, 62, 76, 78, 80, 84, 85, 90]) := row_ok [40, 62, 76, 78, 80, 84, 85, 90] (by decide +kernel)

private theorem v29 : valid (row [39, 63, 74, 78, 80, 82, 85, 90]) := row_ok [39, 63, 74, 78, 80, 82, 85, 90] (by decide +kernel)

private theorem v30 : valid (row [21, 42, 77, 80, 82, 83, 84, 91]) := row_ok [21, 42, 77, 80, 82, 83, 84, 91] (by decide +kernel)

private theorem v31 : valid (row [20, 40, 74, 77, 79, 80, 81, 88]) := row_ok [20, 40, 74, 77, 79, 80, 81, 88] (by decide +kernel)

private theorem v32 : valid (row [21, 42, 76, 79, 83, 88, 89, 90]) := row_ok [21, 42, 76, 79, 83, 88, 89, 90] (by decide +kernel)

private theorem v33 : valid (row [41, 52, 60, 70, 79, 85, 88, 91]) := row_ok [41, 52, 60, 70, 79, 85, 88, 91] (by decide +kernel)

private theorem v34 : valid (row [20, 40, 76, 79, 81, 82, 83, 90]) := row_ok [20, 40, 76, 79, 81, 82, 83, 90] (by decide +kernel)

private theorem v35 : valid (row [3, 41, 66, 78, 84, 89, 90, 91]) := row_ok [3, 41, 66, 78, 84, 89, 90, 91] (by decide +kernel)

private theorem v36 : valid (row [44, 52, 60, 70, 79, 85, 88, 91]) := row_ok [44, 52, 60, 70, 79, 85, 88, 91] (by decide +kernel)

private theorem v37 : valid (row [21, 42, 73, 77, 82, 84, 90, 91]) := row_ok [21, 42, 73, 77, 82, 84, 90, 91] (by decide +kernel)

private theorem v38 : valid (row [11, 22, 44, 84, 87, 89, 90, 91]) := row_ok [11, 22, 44, 84, 87, 89, 90, 91] (by decide +kernel)

private theorem v39 : valid (row [21, 42, 75, 77, 80, 84, 90, 91]) := row_ok [21, 42, 75, 77, 80, 84, 90, 91] (by decide +kernel)

private theorem v40 : valid (row [32, 43, 63, 81, 84, 86, 87, 88]) := row_ok [32, 43, 63, 81, 84, 86, 87, 88] (by decide +kernel)

private theorem v41 : valid (row [9, 41, 64, 77, 82, 84, 87, 90]) := row_ok [9, 41, 64, 77, 82, 84, 87, 90] (by decide +kernel)

private theorem v42 : valid (row [31, 45, 62, 68, 79, 89, 90, 91]) := row_ok [31, 45, 62, 68, 79, 89, 90, 91] (by decide +kernel)

private theorem v43 : valid (row [21, 42, 74, 77, 84, 85, 86, 91]) := row_ok [21, 42, 74, 77, 84, 85, 86, 91] (by decide +kernel)

private theorem v44 : valid (row [40, 63, 75, 81, 84, 85, 87, 89]) := row_ok [40, 63, 75, 81, 84, 85, 87, 89] (by decide +kernel)

private theorem v45 : valid (row [33, 45, 65, 84, 87, 89, 90, 91]) := row_ok [33, 45, 65, 84, 87, 89, 90, 91] (by decide +kernel)

private theorem v46 : valid (row [21, 42, 77, 84, 87, 89, 90, 91]) := row_ok [21, 42, 77, 84, 87, 89, 90, 91] (by decide +kernel)

private theorem v47 : valid (row [20, 40, 78, 84, 87, 89, 90, 91]) := row_ok [20, 40, 78, 84, 87, 89, 90, 91] (by decide +kernel)

private theorem v48 : valid (row [32, 43, 64, 82, 83, 84, 86, 89]) := row_ok [32, 43, 64, 82, 83, 84, 86, 89] (by decide +kernel)

private theorem v49 : valid (row [39, 61, 75, 77, 78, 79, 83, 89]) := row_ok [39, 61, 75, 77, 78, 79, 83, 89] (by decide +kernel)

private theorem v50 : valid (row [40, 62, 76, 78, 80, 84, 87, 90]) := row_ok [40, 62, 76, 78, 80, 84, 87, 90] (by decide +kernel)

private theorem v51 : valid (row [41, 65, 77, 80, 83, 88, 89, 90]) := row_ok [41, 65, 77, 80, 83, 88, 89, 90] (by decide +kernel)

private theorem v52 : valid (row [39, 59, 73, 76, 78, 79, 80, 87]) := row_ok [39, 59, 73, 76, 78, 79, 80, 87] (by decide +kernel)

private theorem v53 : valid (row [20, 40, 75, 78, 80, 81, 82, 89]) := row_ok [20, 40, 75, 78, 80, 81, 82, 89] (by decide +kernel)

private theorem v54 : valid (row [40, 60, 71, 77, 80, 82, 83, 84]) := row_ok [40, 60, 71, 77, 80, 82, 83, 84] (by decide +kernel)

private theorem v55 : valid (row [37, 43, 62, 74, 81, 82, 86, 90]) := row_ok [37, 43, 62, 74, 81, 82, 86, 90] (by decide +kernel)

private theorem v56 : valid (row [39, 59, 70, 77, 78, 79, 81, 84]) := row_ok [39, 59, 70, 77, 78, 79, 81, 84] (by decide +kernel)

private theorem v57 : valid (row [39, 62, 76, 78, 79, 80, 84, 90]) := row_ok [39, 62, 76, 78, 79, 80, 84, 90] (by decide +kernel)

private theorem v58 : valid (row [40, 62, 76, 78, 80, 83, 84, 90]) := row_ok [40, 62, 76, 78, 80, 83, 84, 90] (by decide +kernel)

private theorem v59 : valid (row [21, 42, 68, 77, 84, 87, 90, 91]) := row_ok [21, 42, 68, 77, 84, 87, 90, 91] (by decide +kernel)

private theorem v60 : valid (row [20, 40, 73, 79, 82, 84, 85, 86]) := row_ok [20, 40, 73, 79, 82, 84, 85, 86] (by decide +kernel)

private theorem v61 : valid (row [39, 61, 72, 76, 78, 80, 83, 88]) := row_ok [39, 61, 72, 76, 78, 80, 83, 88] (by decide +kernel)

private theorem v62 : valid (row [42, 62, 75, 81, 84, 86, 87, 88]) := row_ok [42, 62, 75, 81, 84, 86, 87, 88] (by decide +kernel)

private theorem v63 : valid (row [44, 53, 62, 72, 80, 85, 88, 91]) := row_ok [44, 53, 62, 72, 80, 85, 88, 91] (by decide +kernel)

private theorem v64 : valid (row [21, 42, 75, 77, 83, 84, 87, 91]) := row_ok [21, 42, 75, 77, 83, 84, 87, 91] (by decide +kernel)

private theorem v65 : valid (row [37, 57, 63, 74, 87, 88, 89, 91]) := row_ok [37, 57, 63, 74, 87, 88, 89, 91] (by decide +kernel)

private theorem v66 : valid (row [39, 60, 74, 77, 79, 80, 81, 88]) := row_ok [39, 60, 74, 77, 79, 80, 81, 88] (by decide +kernel)

private theorem v67 : valid (row [32, 43, 64, 82, 85, 87, 88, 89]) := row_ok [32, 43, 64, 82, 85, 87, 88, 89] (by decide +kernel)

private theorem v68 : valid (row [41, 62, 75, 80, 82, 85, 88, 89]) := row_ok [41, 62, 75, 80, 82, 85, 88, 89] (by decide +kernel)

private theorem v69 : valid (row [21, 42, 77, 78, 79, 84, 88, 91]) := row_ok [21, 42, 77, 78, 79, 84, 88, 91] (by decide +kernel)

private theorem v70 : valid (row [20, 40, 71, 78, 79, 80, 82, 85]) := row_ok [20, 40, 71, 78, 79, 80, 82, 85] (by decide +kernel)

private theorem v71 : valid (row [39, 60, 71, 78, 79, 80, 82, 85]) := row_ok [39, 60, 71, 78, 79, 80, 82, 85] (by decide +kernel)

private theorem v72 : valid (row [31, 42, 62, 79, 82, 84, 85, 86]) := row_ok [31, 42, 62, 79, 82, 84, 85, 86] (by decide +kernel)

private theorem v73 : valid (row [40, 60, 63, 74, 80, 85, 86, 87]) := row_ok [40, 60, 63, 74, 80, 85, 86, 87] (by decide +kernel)

private theorem v74 : valid (row [21, 42, 76, 77, 82, 84, 87, 91]) := row_ok [21, 42, 76, 77, 82, 84, 87, 91] (by decide +kernel)

private theorem v75 : valid (row [40, 62, 74, 80, 84, 86, 88, 89]) := row_ok [40, 62, 74, 80, 84, 86, 88, 89] (by decide +kernel)

private theorem v76 : valid (row [22, 43, 77, 83, 84, 87, 89, 91]) := row_ok [22, 43, 77, 83, 84, 87, 89, 91] (by decide +kernel)

private theorem v77 : valid (row [1, 40, 62, 74, 80, 84, 86, 88]) := row_ok [1, 40, 62, 74, 80, 84, 86, 88] (by decide +kernel)

private theorem v78 : valid (row [44, 50, 56, 68, 87, 88, 89, 91]) := row_ok [44, 50, 56, 68, 87, 88, 89, 91] (by decide +kernel)

private theorem v79 : valid (row [20, 40, 75, 82, 83, 84, 86, 89]) := row_ok [20, 40, 75, 82, 83, 84, 86, 89] (by decide +kernel)

private theorem v80 : valid (row [20, 40, 71, 74, 80, 87, 88, 89]) := row_ok [20, 40, 71, 74, 80, 87, 88, 89] (by decide +kernel)

private theorem v81 : valid (row [20, 40, 74, 80, 83, 85, 86, 87]) := row_ok [20, 40, 74, 80, 83, 85, 86, 87] (by decide +kernel)

private theorem v82 : valid (row [31, 43, 62, 73, 81, 86, 89, 91]) := row_ok [31, 43, 62, 73, 81, 86, 89, 91] (by decide +kernel)

private theorem v83 : valid (row [41, 65, 76, 83, 87, 88, 89, 91]) := row_ok [41, 65, 76, 83, 87, 88, 89, 91] (by decide +kernel)

private theorem v84 : valid (row [40, 62, 74, 81, 82, 83, 85, 88]) := row_ok [40, 62, 74, 81, 82, 83, 85, 88] (by decide +kernel)

private theorem v85 : valid (row [41, 63, 76, 82, 86, 88, 89, 90]) := row_ok [41, 63, 76, 82, 86, 88, 89, 90] (by decide +kernel)

private theorem v86 : valid (row [3, 41, 64, 76, 82, 87, 88, 89]) := row_ok [3, 41, 64, 76, 82, 87, 88, 89] (by decide +kernel)

private theorem v87 : valid (row [40, 61, 73, 79, 80, 83, 85, 87]) := row_ok [40, 61, 73, 79, 80, 83, 85, 87] (by decide +kernel)

private theorem v88 : valid (row [42, 62, 76, 79, 81, 82, 83, 90]) := row_ok [42, 62, 76, 79, 81, 82, 83, 90] (by decide +kernel)

private theorem v89 : valid (row [1, 40, 63, 77, 79, 81, 85, 91]) := row_ok [1, 40, 63, 77, 79, 81, 85, 91] (by decide +kernel)

private theorem v90 : valid (row [41, 62, 76, 77, 78, 83, 87, 90]) := row_ok [41, 62, 76, 77, 78, 83, 87, 90] (by decide +kernel)

private theorem v91 : valid (row [41, 64, 75, 82, 86, 87, 88, 90]) := row_ok [41, 64, 75, 82, 86, 87, 88, 90] (by decide +kernel)

private theorem v92 : valid (row [3, 40, 64, 76, 82, 86, 88, 90]) := row_ok [3, 40, 64, 76, 82, 86, 88, 90] (by decide +kernel)

private theorem v93 : valid (row [28, 45, 56, 67, 87, 89, 90, 91]) := row_ok [28, 45, 56, 67, 87, 89, 90, 91] (by decide +kernel)

private theorem v94 : valid (row [43, 65, 77, 80, 83, 87, 89, 91]) := row_ok [43, 65, 77, 80, 83, 87, 89, 91] (by decide +kernel)

private theorem v95 : valid (row [20, 41, 75, 78, 80, 81, 82, 89]) := row_ok [20, 41, 75, 78, 80, 81, 82, 89] (by decide +kernel)

private theorem v96 : valid (row [39, 61, 73, 78, 81, 83, 85, 89]) := row_ok [39, 61, 73, 78, 81, 83, 85, 89] (by decide +kernel)

private theorem case0 : Goal {89,88,86,83,85,90,84} ∅ := by
  apply block (addRow v5 (addRow v4 (addRow v3 (addRow v2 (addRow v1 (addRow v0 emptyRows)))))); decide +kernel

private theorem case1 : Goal {80,88,86,83,85,90,84} {89} := by
  apply block (addRow v10 (addRow v9 (addRow v8 (addRow v7 (addRow v6 emptyRows))))); decide +kernel

private theorem case2 : Goal {82,88,86,83,85,90,84} {80,89} := by
  apply block (addRow v8 (addRow v7 (addRow v12 (addRow v11 emptyRows)))); decide +kernel

private theorem case3 : Goal {91,88,86,83,85,90,84} {82,80,89} := by
  apply block (addRow v4 (addRow v13 (addRow v8 emptyRows))); decide +kernel

private theorem case4 : Goal {88,86,83,85,90,84} {91,82,80,89} := by
  apply block (addRow v15 (addRow v14 emptyRows)); decide +kernel

private theorem case5 : Goal {88,86,83,85,90,84} {82,80,89} := by
  exact splitOn 91 case3 case4

private theorem case6 : Goal {88,86,83,85,90,84} {80,89} := by
  exact splitOn 82 case2 case5

private theorem case7 : Goal {88,86,83,85,90,84} {89} := by
  exact splitOn 80 case1 case6

private theorem case8 : Goal {88,86,83,85,90,84} ∅ := by
  exact splitOn 89 case0 case7

private theorem case9 : Goal {82,87,86,83,85,90,84} {88} := by
  apply block (addRow v17 (addRow v16 (addRow v12 (addRow v7 (addRow v14 emptyRows))))); decide +kernel

private theorem case10 : Goal {87,86,83,85,90,84} {82,88} := by
  apply block (addRow v17 (addRow v18 (addRow v7 (addRow v14 emptyRows)))); decide +kernel

private theorem case11 : Goal {87,86,83,85,90,84} {88} := by
  exact splitOn 82 case9 case10

private theorem case12 : Goal {82,86,83,85,90,84} {87,88} := by
  apply block (addRow v20 (addRow v19 (addRow v12 (addRow v2 emptyRows)))); decide +kernel

private theorem case13 : Goal {81,86,83,85,90,84} {82,87,88} := by
  apply block (addRow v23 (addRow v22 (addRow v21 emptyRows))); decide +kernel

private theorem case14 : Goal {86,83,85,90,84} {81,82,87,88} := by
  apply block (addRow v25 (addRow v24 emptyRows)); decide +kernel

private theorem case15 : Goal {86,83,85,90,84} {82,87,88} := by
  exact splitOn 81 case13 case14

private theorem case16 : Goal {86,83,85,90,84} {87,88} := by
  exact splitOn 82 case12 case15

private theorem case17 : Goal {86,83,85,90,84} {88} := by
  exact splitOn 87 case11 case16

private theorem case18 : Goal {86,83,85,90,84} ∅ := by
  exact splitOn 88 case8 case17

private theorem case19 : Goal {91,87,83,85,90,84} {86} := by
  apply block (addRow v26 (addRow v18 (addRow v17 (addRow v7 (addRow v14 emptyRows))))); decide +kernel

private theorem case20 : Goal {87,83,85,90,84} {91,86} := by
  apply block (addRow v27 (addRow v18 (addRow v7 (addRow v14 emptyRows)))); decide +kernel

private theorem case21 : Goal {87,83,85,90,84} {86} := by
  exact splitOn 91 case19 case20

private theorem case22 : Goal {78,79,80,83,85,90,84} {87,86} := by
  apply block (addRow v25 (addRow v29 (addRow v15 (addRow v28 emptyRows)))); decide +kernel

private theorem case23 : Goal {77,79,80,83,85,90,84} {78,87,86} := by
  apply block (addRow v31 (addRow v30 (addRow v24 emptyRows))); decide +kernel

private theorem case24 : Goal {88,79,80,83,85,90,84} {77,78,87,86} := by
  apply block (addRow v33 (addRow v32 emptyRows)); decide +kernel

private theorem case25 : Goal {79,80,83,85,90,84} {88,77,78,87,86} := by
  apply block (addRow v34 emptyRows); decide +kernel

private theorem case26 : Goal {79,80,83,85,90,84} {77,78,87,86} := by
  exact splitOn 88 case24 case25

private theorem case27 : Goal {79,80,83,85,90,84} {78,87,86} := by
  exact splitOn 77 case23 case26

private theorem case28 : Goal {79,80,83,85,90,84} {87,86} := by
  exact splitOn 78 case22 case27

private theorem case29 : Goal {80,83,85,90,84} {79,87,86} := by
  apply block (addRow v5 (addRow v29 (addRow v24 emptyRows))); decide +kernel

private theorem case30 : Goal {80,83,85,90,84} {87,86} := by
  exact splitOn 79 case28 case29

private theorem case31 : Goal {91,79,83,85,90,84} {80,87,86} := by
  apply block (addRow v36 (addRow v34 (addRow v35 emptyRows))); decide +kernel

private theorem case32 : Goal {79,83,85,90,84} {91,80,87,86} := by
  apply block (addRow v32 (addRow v15 emptyRows)); decide +kernel

private theorem case33 : Goal {79,83,85,90,84} {80,87,86} := by
  exact splitOn 91 case31 case32

private theorem case34 : Goal {83,85,90,84} {79,80,87,86} := by
  apply block (addRow v37 (addRow v22 emptyRows)); decide +kernel

private theorem case35 : Goal {83,85,90,84} {80,87,86} := by
  exact splitOn 79 case33 case34

private theorem case36 : Goal {83,85,90,84} {87,86} := by
  exact splitOn 80 case30 case35

private theorem case37 : Goal {83,85,90,84} {86} := by
  exact splitOn 87 case21 case36

private theorem case38 : Goal {83,85,90,84} ∅ := by
  exact splitOn 86 case18 case37

private theorem case39 : Goal {86,91,88,85,90,84} {83} := by
  apply block (addRow v2 (addRow v6 (addRow v4 (addRow v13 (addRow v8 emptyRows))))); decide +kernel

private theorem case40 : Goal {89,91,88,85,90,84} {86,83} := by
  apply block (addRow v39 (addRow v5 (addRow v38 (addRow v35 emptyRows)))); decide +kernel

private theorem case41 : Goal {91,88,85,90,84} {89,86,83} := by
  apply block (addRow v37 (addRow v33 (addRow v28 emptyRows))); decide +kernel

private theorem case42 : Goal {91,88,85,90,84} {86,83} := by
  exact splitOn 89 case40 case41

private theorem case43 : Goal {91,88,85,90,84} {83} := by
  exact splitOn 86 case39 case42

private theorem case44 : Goal {80,82,88,85,90,84} {91,83} := by
  apply block (addRow v5 (addRow v16 (addRow v3 (addRow v28 emptyRows)))); decide +kernel

private theorem case45 : Goal {86,82,88,85,90,84} {80,91,83} := by
  apply block (addRow v40 (addRow v2 (addRow v11 emptyRows))); decide +kernel

private theorem case46 : Goal {64,82,88,85,90,84} {86,80,91,83} := by
  apply block (addRow v5 (addRow v41 emptyRows)); decide +kernel

private theorem case47 : Goal {82,88,85,90,84} {64,86,80,91,83} := by
  apply block (addRow v15 emptyRows); decide +kernel

private theorem case48 : Goal {82,88,85,90,84} {86,80,91,83} := by
  exact splitOn 64 case46 case47

private theorem case49 : Goal {82,88,85,90,84} {80,91,83} := by
  exact splitOn 86 case45 case48

private theorem case50 : Goal {82,88,85,90,84} {91,83} := by
  exact splitOn 80 case44 case49

private theorem case51 : Goal {88,85,90,84} {82,91,83} := by
  apply block (addRow v5 (addRow v40 (addRow v28 emptyRows))); decide +kernel

private theorem case52 : Goal {88,85,90,84} {91,83} := by
  exact splitOn 82 case50 case51

private theorem case53 : Goal {88,85,90,84} {83} := by
  exact splitOn 91 case43 case52

private theorem case54 : Goal {89,82,91,85,90,84} {88,83} := by
  apply block (addRow v42 (addRow v38 (addRow v35 (addRow v2 emptyRows)))); decide +kernel

private theorem case55 : Goal {82,91,85,90,84} {89,88,83} := by
  apply block (addRow v28 (addRow v20 (addRow v37 emptyRows))); decide +kernel

private theorem case56 : Goal {82,91,85,90,84} {88,83} := by
  exact splitOn 89 case54 case55

private theorem case57 : Goal {89,91,85,90,84} {82,88,83} := by
  apply block (addRow v42 (addRow v38 (addRow v35 emptyRows))); decide +kernel

private theorem case58 : Goal {91,85,90,84} {89,82,88,83} := by
  apply block (addRow v43 (addRow v28 emptyRows)); decide +kernel

private theorem case59 : Goal {91,85,90,84} {82,88,83} := by
  exact splitOn 89 case57 case58

private theorem case60 : Goal {91,85,90,84} {88,83} := by
  exact splitOn 82 case56 case59

private theorem case61 : Goal {82,85,90,84} {91,88,83} := by
  apply block (addRow v28 (addRow v41 (addRow v2 emptyRows))); decide +kernel

private theorem case62 : Goal {78,85,90,84} {82,91,88,83} := by
  apply block (addRow v15 (addRow v28 emptyRows)); decide +kernel

private theorem case63 : Goal {85,90,84} {78,82,91,88,83} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case64 : Goal {85,90,84} {82,91,88,83} := by
  exact splitOn 78 case62 case63

private theorem case65 : Goal {85,90,84} {91,88,83} := by
  exact splitOn 82 case61 case64

private theorem case66 : Goal {85,90,84} {88,83} := by
  exact splitOn 91 case60 case65

private theorem case67 : Goal {85,90,84} {83} := by
  exact splitOn 88 case53 case66

private theorem case68 : Goal {85,90,84} ∅ := by
  exact splitOn 83 case38 case67

private theorem case69 : Goal {91,87,83,89,90,84} {85} := by
  apply block (addRow v47 (addRow v46 (addRow v45 (addRow v17 (addRow v38 emptyRows))))); decide +kernel

private theorem case70 : Goal {88,86,87,83,89,90,84} {91,85} := by
  apply block (addRow v40 (addRow v2 (addRow v1 (addRow v0 emptyRows)))); decide +kernel

private theorem case71 : Goal {82,86,87,83,89,90,84} {88,91,85} := by
  apply block (addRow v12 (addRow v48 (addRow v2 emptyRows))); decide +kernel

private theorem case72 : Goal {86,87,83,89,90,84} {82,88,91,85} := by
  apply block (addRow v49 (addRow v21 emptyRows)); decide +kernel

private theorem case73 : Goal {86,87,83,89,90,84} {88,91,85} := by
  exact splitOn 82 case71 case72

private theorem case74 : Goal {86,87,83,89,90,84} {91,85} := by
  exact splitOn 88 case70 case73

private theorem case75 : Goal {78,76,80,87,83,89,90,84} {86,91,85} := by
  apply block (addRow v52 (addRow v51 (addRow v50 emptyRows))); decide +kernel

private theorem case76 : Goal {76,80,87,83,89,90,84} {78,86,91,85} := by
  apply block (addRow v34 (addRow v51 emptyRows)); decide +kernel

private theorem case77 : Goal {76,80,87,83,89,90,84} {86,91,85} := by
  exact splitOn 78 case75 case76

private theorem case78 : Goal {80,87,83,89,90,84} {76,86,91,85} := by
  apply block (addRow v53 (addRow v51 emptyRows)); decide +kernel

private theorem case79 : Goal {80,87,83,89,90,84} {86,91,85} := by
  exact splitOn 76 case77 case78

private theorem case80 : Goal {87,83,89,90,84} {80,86,91,85} := by
  apply block (addRow v32 (addRow v41 emptyRows)); decide +kernel

private theorem case81 : Goal {87,83,89,90,84} {86,91,85} := by
  exact splitOn 80 case79 case80

private theorem case82 : Goal {87,83,89,90,84} {91,85} := by
  exact splitOn 86 case74 case81

private theorem case83 : Goal {87,83,89,90,84} {85} := by
  exact splitOn 91 case69 case82

private theorem case84 : Goal {86,83,89,90,84} {87,85} := by
  apply block (addRow v10 (addRow v35 (addRow v2 (addRow v0 emptyRows)))); decide +kernel

private theorem case85 : Goal {83,89,90,84} {86,87,85} := by
  apply block (addRow v54 (addRow v32 (addRow v35 emptyRows))); decide +kernel

private theorem case86 : Goal {83,89,90,84} {87,85} := by
  exact splitOn 86 case84 case85

private theorem case87 : Goal {83,89,90,84} {85} := by
  exact splitOn 87 case83 case86

private theorem case88 : Goal {87,89,90,84} {83,85} := by
  apply block (addRow v5 (addRow v50 (addRow v2 (addRow v38 emptyRows)))); decide +kernel

private theorem case89 : Goal {89,90,84} {87,83,85} := by
  apply block (addRow v5 (addRow v35 (addRow v2 emptyRows))); decide +kernel

private theorem case90 : Goal {89,90,84} {83,85} := by
  exact splitOn 87 case88 case89

private theorem case91 : Goal {89,90,84} {85} := by
  exact splitOn 83 case87 case90

private theorem case92 : Goal {81,77,80,82,90,84} {89,85} := by
  apply block (addRow v56 (addRow v55 (addRow v30 (addRow v16 emptyRows)))); decide +kernel

private theorem case93 : Goal {77,80,82,90,84} {81,89,85} := by
  apply block (addRow v57 (addRow v30 (addRow v41 emptyRows))); decide +kernel

private theorem case94 : Goal {77,80,82,90,84} {89,85} := by
  exact splitOn 81 case92 case93

private theorem case95 : Goal {80,82,90,84} {77,89,85} := by
  apply block (addRow v20 (addRow v58 (addRow v16 emptyRows))); decide +kernel

private theorem case96 : Goal {80,82,90,84} {89,85} := by
  exact splitOn 77 case94 case95

private theorem case97 : Goal {86,82,90,84} {80,89,85} := by
  apply block (addRow v41 (addRow v20 (addRow v12 emptyRows))); decide +kernel

private theorem case98 : Goal {82,90,84} {86,80,89,85} := by
  apply block (addRow v34 (addRow v41 emptyRows)); decide +kernel

private theorem case99 : Goal {82,90,84} {80,89,85} := by
  exact splitOn 86 case97 case98

private theorem case100 : Goal {82,90,84} {89,85} := by
  exact splitOn 80 case96 case99

private theorem case101 : Goal {80,90,84} {82,89,85} := by
  apply block (addRow v10 (addRow v39 (addRow v50 emptyRows))); decide +kernel

private theorem case102 : Goal {77,90,84} {80,82,89,85} := by
  apply block (addRow v59 (addRow v15 emptyRows)); decide +kernel

private theorem case103 : Goal {90,84} {77,80,82,89,85} := by
  apply block (addRow v40 emptyRows); decide +kernel

private theorem case104 : Goal {90,84} {80,82,89,85} := by
  exact splitOn 77 case102 case103

private theorem case105 : Goal {90,84} {82,89,85} := by
  exact splitOn 80 case101 case104

private theorem case106 : Goal {90,84} {89,85} := by
  exact splitOn 82 case100 case105

private theorem case107 : Goal {90,84} {85} := by
  exact splitOn 89 case91 case106

private theorem case108 : Goal {90,84} ∅ := by
  exact splitOn 85 case68 case107

private theorem case109 : Goal {91,86,88,80,85,84} {90} := by
  apply block (addRow v12 (addRow v4 (addRow v13 (addRow v6 (addRow v8 emptyRows))))); decide +kernel

private theorem case110 : Goal {40,86,88,80,85,84} {91,90} := by
  apply block (addRow v61 (addRow v40 (addRow v60 (addRow v6 emptyRows)))); decide +kernel

private theorem case111 : Goal {86,88,80,85,84} {40,91,90} := by
  apply block (addRow v48 (addRow v62 (addRow v3 emptyRows))); decide +kernel

private theorem case112 : Goal {86,88,80,85,84} {91,90} := by
  exact splitOn 40 case110 case111

private theorem case113 : Goal {86,88,80,85,84} {90} := by
  exact splitOn 91 case109 case112

private theorem case114 : Goal {91,87,88,80,85,84} {86,90} := by
  apply block (addRow v65 (addRow v64 (addRow v16 (addRow v63 emptyRows)))); decide +kernel

private theorem case115 : Goal {81,87,88,80,85,84} {91,86,90} := by
  apply block (addRow v66 (addRow v44 (addRow v16 emptyRows))); decide +kernel

private theorem case116 : Goal {87,88,80,85,84} {81,91,86,90} := by
  apply block (addRow v67 (addRow v18 emptyRows)); decide +kernel

private theorem case117 : Goal {87,88,80,85,84} {91,86,90} := by
  exact splitOn 81 case115 case116

private theorem case118 : Goal {87,88,80,85,84} {86,90} := by
  exact splitOn 91 case114 case117

private theorem case119 : Goal {81,79,77,88,80,85,84} {87,86,90} := by
  apply block (addRow v68 (addRow v31 (addRow v23 emptyRows))); decide +kernel

private theorem case120 : Goal {79,77,88,80,85,84} {81,87,86,90} := by
  apply block (addRow v54 (addRow v69 emptyRows)); decide +kernel

private theorem case121 : Goal {79,77,88,80,85,84} {87,86,90} := by
  exact splitOn 81 case119 case120

private theorem case122 : Goal {83,77,88,80,85,84} {79,87,86,90} := by
  apply block (addRow v22 (addRow v30 emptyRows)); decide +kernel

private theorem case123 : Goal {77,88,80,85,84} {83,79,87,86,90} := by
  apply block (addRow v63 emptyRows); decide +kernel

private theorem case124 : Goal {77,88,80,85,84} {79,87,86,90} := by
  exact splitOn 83 case122 case123

private theorem case125 : Goal {77,88,80,85,84} {87,86,90} := by
  exact splitOn 79 case121 case124

private theorem case126 : Goal {88,80,85,84} {77,87,86,90} := by
  apply block (addRow v70 (addRow v63 emptyRows)); decide +kernel

private theorem case127 : Goal {88,80,85,84} {87,86,90} := by
  exact splitOn 77 case125 case126

private theorem case128 : Goal {88,80,85,84} {86,90} := by
  exact splitOn 87 case118 case127

private theorem case129 : Goal {88,80,85,84} {90} := by
  exact splitOn 86 case113 case128

private theorem case130 : Goal {82,83,80,85,84} {88,90} := by
  apply block (addRow v71 (addRow v16 (addRow v48 (addRow v30 emptyRows)))); decide +kernel

private theorem case131 : Goal {83,80,85,84} {82,88,90} := by
  apply block (addRow v43 (addRow v22 (addRow v18 emptyRows))); decide +kernel

private theorem case132 : Goal {83,80,85,84} {88,90} := by
  exact splitOn 82 case130 case131

private theorem case133 : Goal {79,82,81,80,85,84} {83,88,90} := by
  apply block (addRow v71 (addRow v72 (addRow v16 emptyRows))); decide +kernel

private theorem case134 : Goal {82,81,80,85,84} {79,83,88,90} := by
  apply block (addRow v43 (addRow v16 emptyRows)); decide +kernel

private theorem case135 : Goal {82,81,80,85,84} {83,88,90} := by
  exact splitOn 79 case133 case134

private theorem case136 : Goal {81,80,85,84} {82,83,88,90} := by
  apply block (addRow v43 (addRow v44 emptyRows)); decide +kernel

private theorem case137 : Goal {81,80,85,84} {83,88,90} := by
  exact splitOn 82 case135 case136

private theorem case138 : Goal {82,79,80,85,84} {81,83,88,90} := by
  apply block (addRow v71 (addRow v19 emptyRows)); decide +kernel

private theorem case139 : Goal {79,80,85,84} {82,81,83,88,90} := by
  apply block (addRow v73 emptyRows); decide +kernel

private theorem case140 : Goal {79,80,85,84} {81,83,88,90} := by
  exact splitOn 82 case138 case139

private theorem case141 : Goal {80,85,84} {79,81,83,88,90} := by
  apply block (addRow v73 emptyRows); decide +kernel

private theorem case142 : Goal {80,85,84} {81,83,88,90} := by
  exact splitOn 79 case140 case141

private theorem case143 : Goal {80,85,84} {83,88,90} := by
  exact splitOn 81 case137 case142

private theorem case144 : Goal {80,85,84} {88,90} := by
  exact splitOn 83 case132 case143

private theorem case145 : Goal {80,85,84} {90} := by
  exact splitOn 88 case129 case144

private theorem case146 : Goal {88,86,91,85,84} {80,90} := by
  apply block (addRow v19 (addRow v4 (addRow v13 (addRow v8 emptyRows)))); decide +kernel

private theorem case147 : Goal {86,91,85,84} {88,80,90} := by
  apply block (addRow v26 (addRow v19 (addRow v43 emptyRows))); decide +kernel

private theorem case148 : Goal {86,91,85,84} {80,90} := by
  exact splitOn 88 case146 case147

private theorem case149 : Goal {87,91,85,84} {86,80,90} := by
  apply block (addRow v74 (addRow v44 (addRow v18 emptyRows))); decide +kernel

private theorem case150 : Goal {91,85,84} {87,86,80,90} := by
  apply block (addRow v33 (addRow v22 emptyRows)); decide +kernel

private theorem case151 : Goal {91,85,84} {86,80,90} := by
  exact splitOn 87 case149 case150

private theorem case152 : Goal {91,85,84} {80,90} := by
  exact splitOn 86 case148 case151

private theorem case153 : Goal {82,81,86,85,84} {91,80,90} := by
  apply block (addRow v12 (addRow v40 (addRow v19 emptyRows))); decide +kernel

private theorem case154 : Goal {81,86,85,84} {82,91,80,90} := by
  apply block (addRow v22 (addRow v40 emptyRows)); decide +kernel

private theorem case155 : Goal {81,86,85,84} {91,80,90} := by
  exact splitOn 82 case153 case154

private theorem case156 : Goal {82,86,85,84} {81,91,80,90} := by
  apply block (addRow v48 (addRow v19 emptyRows)); decide +kernel

private theorem case157 : Goal {86,85,84} {82,81,91,80,90} := by
  apply block (addRow v18 emptyRows); decide +kernel

private theorem case158 : Goal {86,85,84} {81,91,80,90} := by
  exact splitOn 82 case156 case157

private theorem case159 : Goal {86,85,84} {91,80,90} := by
  exact splitOn 81 case155 case158

private theorem case160 : Goal {83,85,84} {86,91,80,90} := by
  apply block (addRow v22 (addRow v18 emptyRows)); decide +kernel

private theorem case161 : Goal {85,84} {83,86,91,80,90} := by
  apply block (addRow v44 emptyRows); decide +kernel

private theorem case162 : Goal {85,84} {86,91,80,90} := by
  exact splitOn 83 case160 case161

private theorem case163 : Goal {85,84} {91,80,90} := by
  exact splitOn 86 case159 case162

private theorem case164 : Goal {85,84} {80,90} := by
  exact splitOn 91 case152 case163

private theorem case165 : Goal {85,84} {90} := by
  exact splitOn 80 case145 case164

private theorem case166 : Goal {87,89,88,83,80,84} {85,90} := by
  apply block (addRow v61 (addRow v16 (addRow v76 (addRow v75 emptyRows)))); decide +kernel

private theorem case167 : Goal {89,88,83,80,84} {87,85,90} := by
  apply block (addRow v61 (addRow v30 (addRow v75 emptyRows))); decide +kernel

private theorem case168 : Goal {89,88,83,80,84} {85,90} := by
  exact splitOn 87 case166 case167

private theorem case169 : Goal {88,83,80,84} {89,85,90} := by
  apply block (addRow v61 (addRow v77 (addRow v30 emptyRows))); decide +kernel

private theorem case170 : Goal {88,83,80,84} {85,90} := by
  exact splitOn 89 case168 case169

private theorem case171 : Goal {82,83,80,84} {88,85,90} := by
  apply block (addRow v16 (addRow v48 (addRow v30 emptyRows))); decide +kernel

private theorem case172 : Goal {83,80,84} {82,88,85,90} := by
  apply block (addRow v64 (addRow v10 emptyRows)); decide +kernel

private theorem case173 : Goal {83,80,84} {88,85,90} := by
  exact splitOn 82 case171 case172

private theorem case174 : Goal {83,80,84} {85,90} := by
  exact splitOn 88 case170 case173

private theorem case175 : Goal {88,80,84} {83,85,90} := by
  apply block (addRow v69 (addRow v16 (addRow v75 emptyRows))); decide +kernel

private theorem case176 : Goal {81,80,84} {88,83,85,90} := by
  apply block (addRow v56 (addRow v16 emptyRows)); decide +kernel

private theorem case177 : Goal {80,84} {81,88,83,85,90} := by
  apply block (addRow v74 emptyRows); decide +kernel

private theorem case178 : Goal {80,84} {88,83,85,90} := by
  exact splitOn 81 case176 case177

private theorem case179 : Goal {80,84} {83,85,90} := by
  exact splitOn 88 case175 case178

private theorem case180 : Goal {80,84} {85,90} := by
  exact splitOn 83 case174 case179

private theorem case181 : Goal {88,91,89,87,84} {80,85,90} := by
  apply block (addRow v78 (addRow v65 (addRow v76 emptyRows))); decide +kernel

private theorem case182 : Goal {83,91,89,87,84} {88,80,85,90} := by
  apply block (addRow v79 (addRow v76 emptyRows)); decide +kernel

private theorem case183 : Goal {91,89,87,84} {83,88,80,85,90} := by
  apply block (addRow v74 emptyRows); decide +kernel

private theorem case184 : Goal {91,89,87,84} {88,80,85,90} := by
  exact splitOn 83 case182 case183

private theorem case185 : Goal {91,89,87,84} {80,85,90} := by
  exact splitOn 88 case181 case184

private theorem case186 : Goal {89,87,84} {91,80,85,90} := by
  apply block (addRow v49 (addRow v40 emptyRows)); decide +kernel

private theorem case187 : Goal {89,87,84} {80,85,90} := by
  exact splitOn 91 case185 case186

private theorem case188 : Goal {87,84} {89,80,85,90} := by
  apply block (addRow v64 (addRow v40 emptyRows)); decide +kernel

private theorem case189 : Goal {87,84} {80,85,90} := by
  exact splitOn 89 case187 case188

private theorem case190 : Goal {84} {87,80,85,90} := by
  apply block (addRow v69 (addRow v48 emptyRows)); decide +kernel

private theorem case191 : Goal {84} {80,85,90} := by
  exact splitOn 87 case189 case190

private theorem case192 : Goal {84} {85,90} := by
  exact splitOn 80 case180 case191

private theorem case193 : Goal {84} {90} := by
  exact splitOn 85 case165 case192

private theorem case194 : Goal {84} ∅ := by
  exact splitOn 90 case108 case193

private theorem case195 : Goal {90,80,83,89,88} {84} := by
  apply block (addRow v80 (addRow v5 (addRow v32 (addRow v0 (addRow v51 emptyRows))))); decide +kernel

private theorem case196 : Goal {85,80,83,89,88} {90,84} := by
  apply block (addRow v36 (addRow v81 (addRow v61 (addRow v68 emptyRows)))); decide +kernel

private theorem case197 : Goal {80,83,89,88} {85,90,84} := by
  apply block (addRow v82 (addRow v80 (addRow v61 emptyRows))); decide +kernel

private theorem case198 : Goal {80,83,89,88} {90,84} := by
  exact splitOn 85 case196 case197

private theorem case199 : Goal {80,83,89,88} {84} := by
  exact splitOn 90 case195 case198

private theorem case200 : Goal {83,89,88} {80,84} := by
  apply block (addRow v84 (addRow v49 (addRow v83 (addRow v0 emptyRows)))); decide +kernel

private theorem case201 : Goal {83,89,88} {84} := by
  exact splitOn 80 case199 case200

private theorem case202 : Goal {80,85,82,89,88} {83,84} := by
  apply block (addRow v36 (addRow v29 (addRow v67 (addRow v68 emptyRows)))); decide +kernel

private theorem case203 : Goal {85,82,89,88} {80,83,84} := by
  apply block (addRow v36 (addRow v85 (addRow v67 emptyRows))); decide +kernel

private theorem case204 : Goal {85,82,89,88} {83,84} := by
  exact splitOn 80 case202 case203

private theorem case205 : Goal {82,89,88} {85,83,84} := by
  apply block (addRow v20 (addRow v53 (addRow v86 emptyRows))); decide +kernel

private theorem case206 : Goal {82,89,88} {83,84} := by
  exact splitOn 85 case204 case205

private theorem case207 : Goal {91,89,88} {82,83,84} := by
  apply block (addRow v33 (addRow v5 (addRow v65 emptyRows))); decide +kernel

private theorem case208 : Goal {89,88} {91,82,83,84} := by
  apply block (addRow v80 (addRow v5 emptyRows)); decide +kernel

private theorem case209 : Goal {89,88} {82,83,84} := by
  exact splitOn 91 case207 case208

private theorem case210 : Goal {89,88} {83,84} := by
  exact splitOn 82 case206 case209

private theorem case211 : Goal {89,88} {84} := by
  exact splitOn 83 case201 case210

private theorem case212 : Goal {83,82,80,85,79,88} {89,84} := by
  apply block (addRow v36 (addRow v24 (addRow v10 (addRow v70 emptyRows)))); decide +kernel

private theorem case213 : Goal {82,80,85,79,88} {83,89,84} := by
  apply block (addRow v55 (addRow v33 (addRow v70 emptyRows))); decide +kernel

private theorem case214 : Goal {82,80,85,79,88} {89,84} := by
  exact splitOn 83 case212 case213

private theorem case215 : Goal {83,80,85,79,88} {82,89,84} := by
  apply block (addRow v36 (addRow v24 (addRow v87 emptyRows))); decide +kernel

private theorem case216 : Goal {80,85,79,88} {83,82,89,84} := by
  apply block (addRow v31 (addRow v33 emptyRows)); decide +kernel

private theorem case217 : Goal {80,85,79,88} {82,89,84} := by
  exact splitOn 83 case215 case216

private theorem case218 : Goal {80,85,79,88} {89,84} := by
  exact splitOn 82 case214 case217

private theorem case219 : Goal {76,90,82,85,79,88} {80,89,84} := by
  apply block (addRow v33 (addRow v88 (addRow v11 emptyRows))); decide +kernel

private theorem case220 : Goal {90,82,85,79,88} {76,80,89,84} := by
  apply block (addRow v84 (addRow v33 emptyRows)); decide +kernel

private theorem case221 : Goal {90,82,85,79,88} {80,89,84} := by
  exact splitOn 76 case219 case220

private theorem case222 : Goal {82,85,79,88} {90,80,89,84} := by
  apply block (addRow v84 (addRow v33 emptyRows)); decide +kernel

private theorem case223 : Goal {82,85,79,88} {80,89,84} := by
  exact splitOn 90 case221 case222

private theorem case224 : Goal {91,85,79,88} {82,80,89,84} := by
  apply block (addRow v89 (addRow v33 emptyRows)); decide +kernel

private theorem case225 : Goal {85,79,88} {91,82,80,89,84} := by
  apply block (addRow v90 emptyRows); decide +kernel

private theorem case226 : Goal {85,79,88} {82,80,89,84} := by
  exact splitOn 91 case224 case225

private theorem case227 : Goal {85,79,88} {80,89,84} := by
  exact splitOn 82 case223 case226

private theorem case228 : Goal {85,79,88} {89,84} := by
  exact splitOn 80 case218 case227

private theorem case229 : Goal {82,86,90,83,81,79,88} {85,89,84} := by
  apply block (addRow v55 (addRow v10 (addRow v34 emptyRows))); decide +kernel

private theorem case230 : Goal {86,90,83,81,79,88} {82,85,89,84} := by
  apply block (addRow v90 (addRow v10 emptyRows)); decide +kernel

private theorem case231 : Goal {86,90,83,81,79,88} {85,89,84} := by
  exact splitOn 82 case229 case230

private theorem case232 : Goal {90,83,81,79,88} {86,85,89,84} := by
  apply block (addRow v66 (addRow v34 emptyRows)); decide +kernel

private theorem case233 : Goal {90,83,81,79,88} {85,89,84} := by
  exact splitOn 86 case231 case232

private theorem case234 : Goal {80,83,81,79,88} {90,85,89,84} := by
  apply block (addRow v31 (addRow v10 emptyRows)); decide +kernel

private theorem case235 : Goal {83,81,79,88} {80,90,85,89,84} := by
  apply full; decide +kernel

private theorem case236 : Goal {83,81,79,88} {90,85,89,84} := by
  exact splitOn 80 case234 case235

private theorem case237 : Goal {83,81,79,88} {85,89,84} := by
  exact splitOn 90 case233 case236

private theorem case238 : Goal {81,79,88} {83,85,89,84} := by
  apply block (addRow v91 (addRow v31 emptyRows)); decide +kernel

private theorem case239 : Goal {81,79,88} {85,89,84} := by
  exact splitOn 83 case237 case238

private theorem case240 : Goal {76,90,79,88} {81,85,89,84} := by
  apply block (addRow v61 (addRow v92 emptyRows)); decide +kernel

private theorem case241 : Goal {90,79,88} {76,81,85,89,84} := by
  apply block (addRow v91 emptyRows); decide +kernel

private theorem case242 : Goal {90,79,88} {81,85,89,84} := by
  exact splitOn 76 case240 case241

private theorem case243 : Goal {79,88} {90,81,85,89,84} := by
  apply block (addRow v61 emptyRows); decide +kernel

private theorem case244 : Goal {79,88} {81,85,89,84} := by
  exact splitOn 90 case242 case243

private theorem case245 : Goal {79,88} {85,89,84} := by
  exact splitOn 81 case239 case244

private theorem case246 : Goal {79,88} {89,84} := by
  exact splitOn 85 case228 case245

private theorem case247 : Goal {86,82,85,90,88} {79,89,84} := by
  apply block (addRow v29 (addRow v20 (addRow v11 emptyRows))); decide +kernel

private theorem case248 : Goal {83,82,85,90,88} {86,79,89,84} := by
  apply block (addRow v61 (addRow v84 emptyRows)); decide +kernel

private theorem case249 : Goal {82,85,90,88} {83,86,79,89,84} := by
  apply block (addRow v29 emptyRows); decide +kernel

private theorem case250 : Goal {82,85,90,88} {86,79,89,84} := by
  exact splitOn 83 case248 case249

private theorem case251 : Goal {82,85,90,88} {79,89,84} := by
  exact splitOn 86 case247 case250

private theorem case252 : Goal {80,85,90,88} {82,79,89,84} := by
  apply block (addRow v73 (addRow v24 emptyRows)); decide +kernel

private theorem case253 : Goal {85,90,88} {80,82,79,89,84} := by
  apply block (addRow v26 emptyRows); decide +kernel

private theorem case254 : Goal {85,90,88} {82,79,89,84} := by
  exact splitOn 80 case252 case253

private theorem case255 : Goal {85,90,88} {79,89,84} := by
  exact splitOn 82 case251 case254

private theorem case256 : Goal {86,82,90,88} {85,79,89,84} := by
  apply block (addRow v20 (addRow v92 emptyRows)); decide +kernel

private theorem case257 : Goal {82,90,88} {86,85,79,89,84} := by
  apply block (addRow v61 emptyRows); decide +kernel

private theorem case258 : Goal {82,90,88} {85,79,89,84} := by
  exact splitOn 86 case256 case257

private theorem case259 : Goal {90,88} {82,85,79,89,84} := by
  apply block (addRow v61 emptyRows); decide +kernel

private theorem case260 : Goal {90,88} {85,79,89,84} := by
  exact splitOn 82 case258 case259

private theorem case261 : Goal {90,88} {79,89,84} := by
  exact splitOn 85 case255 case260

private theorem case262 : Goal {80,85,88} {90,79,89,84} := by
  apply block (addRow v73 (addRow v63 emptyRows)); decide +kernel

private theorem case263 : Goal {85,88} {80,90,79,89,84} := by
  apply block (addRow v84 emptyRows); decide +kernel

private theorem case264 : Goal {85,88} {90,79,89,84} := by
  exact splitOn 80 case262 case263

private theorem case265 : Goal {88} {85,90,79,89,84} := by
  apply block (addRow v61 emptyRows); decide +kernel

private theorem case266 : Goal {88} {90,79,89,84} := by
  exact splitOn 85 case264 case265

private theorem case267 : Goal {88} {79,89,84} := by
  exact splitOn 90 case261 case266

private theorem case268 : Goal {88} {89,84} := by
  exact splitOn 79 case246 case267

private theorem case269 : Goal {88} {84} := by
  exact splitOn 89 case211 case268

private theorem case270 : Goal {90,89,85,83,79,80,81} {88,84} := by
  apply block (addRow v93 (addRow v70 (addRow v24 (addRow v10 emptyRows)))); decide +kernel

private theorem case271 : Goal {89,85,83,79,80,81} {90,88,84} := by
  apply block (addRow v70 (addRow v27 (addRow v10 emptyRows))); decide +kernel

private theorem case272 : Goal {89,85,83,79,80,81} {88,84} := by
  exact splitOn 90 case270 case271

private theorem case273 : Goal {85,83,79,80,81} {89,88,84} := by
  apply block (addRow v70 (addRow v24 (addRow v10 emptyRows))); decide +kernel

private theorem case274 : Goal {85,83,79,80,81} {88,84} := by
  exact splitOn 89 case272 case273

private theorem case275 : Goal {83,79,80,81} {85,88,84} := by
  apply block (addRow v94 (addRow v34 (addRow v10 emptyRows))); decide +kernel

private theorem case276 : Goal {83,79,80,81} {88,84} := by
  exact splitOn 85 case274 case275

private theorem case277 : Goal {82,85,79,80,81} {83,88,84} := by
  apply block (addRow v55 (addRow v23 (addRow v70 emptyRows))); decide +kernel

private theorem case278 : Goal {89,85,79,80,81} {82,83,88,84} := by
  apply block (addRow v42 (addRow v27 emptyRows)); decide +kernel

private theorem case279 : Goal {85,79,80,81} {89,82,83,88,84} := by
  apply block (addRow v23 emptyRows); decide +kernel

private theorem case280 : Goal {85,79,80,81} {82,83,88,84} := by
  exact splitOn 89 case278 case279

private theorem case281 : Goal {85,79,80,81} {83,88,84} := by
  exact splitOn 82 case277 case280

private theorem case282 : Goal {89,79,80,81} {85,83,88,84} := by
  apply block (addRow v42 (addRow v95 emptyRows)); decide +kernel

private theorem case283 : Goal {79,80,81} {89,85,83,88,84} := by
  apply block (addRow v52 emptyRows); decide +kernel

private theorem case284 : Goal {79,80,81} {85,83,88,84} := by
  exact splitOn 89 case282 case283

private theorem case285 : Goal {79,80,81} {83,88,84} := by
  exact splitOn 85 case281 case284

private theorem case286 : Goal {79,80,81} {88,84} := by
  exact splitOn 83 case276 case285

private theorem case287 : Goal {85,89,80,81} {79,88,84} := by
  apply block (addRow v55 (addRow v96 (addRow v27 emptyRows))); decide +kernel

private theorem case288 : Goal {89,80,81} {85,79,88,84} := by
  apply block (addRow v21 (addRow v95 emptyRows)); decide +kernel

private theorem case289 : Goal {89,80,81} {79,88,84} := by
  exact splitOn 85 case287 case288

private theorem case290 : Goal {85,80,81} {89,79,88,84} := by
  apply block (addRow v73 (addRow v24 emptyRows)); decide +kernel

private theorem case291 : Goal {80,81} {85,89,79,88,84} := by
  apply block (addRow v55 emptyRows); decide +kernel

private theorem case292 : Goal {80,81} {89,79,88,84} := by
  exact splitOn 85 case290 case291

private theorem case293 : Goal {80,81} {79,88,84} := by
  exact splitOn 89 case289 case292

private theorem case294 : Goal {80,81} {88,84} := by
  exact splitOn 79 case286 case293

private theorem case295 : Goal {89,83,90,81} {80,88,84} := by
  apply block (addRow v42 (addRow v96 (addRow v21 emptyRows))); decide +kernel

private theorem case296 : Goal {83,90,81} {89,80,88,84} := by
  apply block (addRow v26 (addRow v34 emptyRows)); decide +kernel

private theorem case297 : Goal {83,90,81} {80,88,84} := by
  exact splitOn 89 case295 case296

private theorem case298 : Goal {90,81} {83,80,88,84} := by
  apply block (addRow v93 (addRow v55 emptyRows)); decide +kernel

private theorem case299 : Goal {90,81} {80,88,84} := by
  exact splitOn 83 case297 case298

private theorem case300 : Goal {85,81} {90,80,88,84} := by
  apply block (addRow v89 (addRow v96 emptyRows)); decide +kernel

private theorem case301 : Goal {81} {85,90,80,88,84} := by
  apply block (addRow v82 emptyRows); decide +kernel

private theorem case302 : Goal {81} {90,80,88,84} := by
  exact splitOn 85 case300 case301

private theorem case303 : Goal {81} {80,88,84} := by
  exact splitOn 90 case299 case302

private theorem case304 : Goal {81} {88,84} := by
  exact splitOn 80 case294 case303

private theorem case305 : Goal {83,87,85,80} {81,88,84} := by
  apply block (addRow v71 (addRow v24 (addRow v81 emptyRows))); decide +kernel

private theorem case306 : Goal {87,85,80} {83,81,88,84} := by
  apply block (addRow v52 (addRow v73 emptyRows)); decide +kernel

private theorem case307 : Goal {87,85,80} {81,88,84} := by
  exact splitOn 83 case305 case306

private theorem case308 : Goal {85,80} {87,81,88,84} := by
  apply block (addRow v70 (addRow v24 emptyRows)); decide +kernel

private theorem case309 : Goal {85,80} {81,88,84} := by
  exact splitOn 87 case307 case308

private theorem case310 : Goal {80} {85,81,88,84} := by
  apply block (addRow v20 (addRow v52 emptyRows)); decide +kernel

private theorem case311 : Goal {80} {81,88,84} := by
  exact splitOn 85 case309 case310

private theorem case312 : Goal ∅ {80,81,88,84} := by
  apply block (addRow v49 (addRow v20 emptyRows)); decide +kernel

private theorem case313 : Goal ∅ {81,88,84} := by
  exact splitOn 80 case311 case312

private theorem case314 : Goal ∅ {88,84} := by
  exact splitOn 81 case304 case313

private theorem case315 : Goal ∅ {84} := by
  exact splitOn 88 case269 case314

private theorem case316 : Goal ∅ ∅ := by
  exact splitOn 84 case194 case315

theorem witness_description : witness = Icc 1 91 \ ({80,84,85,89,90} : Finset ℤ) := by
  decide +kernel

/-- The unique obstruction of size at least 86 omits exactly five entries. -/
theorem only_possible (A : Finset ℤ) (h : A ⊆ Icc 1 91) (k : 86 ≤ A.card)
    (bad : Obstruction A) : A = witness := by
  have e : Icc 1 91 \ A = holes := by
    apply case316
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
  rw [witness_description]
  change A = Icc 1 91 \ holes
  rw [← e]
  ext x
  simp only [mem_sdiff]
  constructor
  · intro m
    exact ⟨h m,fun y => y.2 m⟩
  · intro t
    by_contra n
    exact t.2 ⟨t.1,n⟩

theorem force_eight (A : Finset ℤ) (h : A ⊆ Icc 1 91) (k : 87 ≤ A.card) :
    ∃ T ⊆ A, AddDissociated (T : Set ℤ) ∧ 8 ≤ T.card := by
  by_contra! e
  have a : A = witness := only_possible A h (by omega) (fun S s d => Nat.le_of_lt_succ (e S s d))
  rw [a] at k
  have b : witness.card = 86 := by decide +kernel
  omega

#print axioms only_possible
#print axioms force_eight
end Eight
