/-
  Checker.lean — Component (3): a Lean-verified single-candidate checker
  for A304081, faithful to `verify_zero.py`.

  The conjecture (Sun; OEIS A304081): for every `n > 7`,
  `a(n) = #{(k,m) : t = 2^k + (1 + (n mod 2))·5^m squarefree,
  n - t an odd prime} > 0`. A counterexample ("zero") is a prime `n`
  with `a(n) = 0`.

  This file defines a computable checker (`isZero`) and proves it
  correct against the mathematical definition: `isZero n = true` iff
  `n` is prime and has no representation. The checker is a *single
  candidate* tool, exactly like `verify_zero.py`; nothing here
  re-executes the engines' search over billions of values, and the
  theorems below are the whole verified content. Tests at the end
  evaluate the checker on small cases by `decide`.
-/
import Mathlib.Tactic

set_option maxRecDepth 16384

namespace A304081Checker

/-- The parity coefficient of `verify_zero.py`: `c = 1 + (n & 1)`. -/
def coeff (n : ℕ) : ℕ := 1 + n % 2

/-- Squarefree test: no `p ≥ 2` with `p * p ∣ t` among `p ≤ t`.
    Complete because `p * p ∣ t` with `t ≥ 1` forces `p ≤ t`. -/
def sqFreeB (t : ℕ) : Bool :=
  !((List.range (t + 1)).any (fun p => decide (2 ≤ p ∧ p * p ∣ t)))

theorem sqFreeB_iff {t : ℕ} (ht : 1 ≤ t) :
    sqFreeB t = true ↔ Squarefree t := by
  have hchar : sqFreeB t = true ↔ ∀ p : ℕ, 2 ≤ p → ¬ (p * p ∣ t) := by
    constructor
    · intro h p hp2 hdvd
      have hple : p ≤ t := by
        have h1 : p * p ≤ t := Nat.le_of_dvd (by omega) hdvd
        have h2 : p ≤ p * p := by
          calc p = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
        omega
      have hany :
          ((List.range (t + 1)).any (fun p => decide (2 ≤ p ∧ p * p ∣ t))) = true :=
        List.any_eq_true.mpr ⟨p, List.mem_range.mpr (by omega),
          decide_eq_true ⟨hp2, hdvd⟩⟩
      rw [sqFreeB, hany] at h
      simp at h
    · intro h
      by_contra hc
      have hany :
          ((List.range (t + 1)).any (fun p => decide (2 ≤ p ∧ p * p ∣ t))) = true := by
        cases ha : ((List.range (t + 1)).any
            (fun p => decide (2 ≤ p ∧ p * p ∣ t))) with
        | false =>
          exfalso
          apply hc
          simp only [sqFreeB, ha, Bool.not_false]
        | true => rfl
      rw [List.any_eq_true] at hany
      obtain ⟨p, -, hp⟩ := hany
      have hp' := of_decide_eq_true hp
      exact h p hp'.1 hp'.2
  rw [hchar]
  constructor
  · intro h x hx
    by_contra hxu
    rw [Nat.isUnit_iff] at hxu
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      omega
    exact h x (by omega) hx
  · intro h p hp2 hdvd
    have hu := h p hdvd
    rw [Nat.isUnit_iff] at hu
    omega

/-- Primality as a `Bool`, by the decidable `Nat.Prime` instance —
    correct by construction. -/
def primeB (n : ℕ) : Bool := decide (Nat.Prime n)

theorem primeB_iff {n : ℕ} : primeB n = true ↔ Nat.Prime n := by
  simp [primeB]

/-- All candidate terms `2^k + coeff n · 5^m` with `k, m ≤ n`,
    filtered to `t < n`. The bounds are complete: `2^k < n` forces
    `k < n`, and `5^m < n` forces `m < n` (see `mem_termList`). -/
def termList (n : ℕ) : List ℕ :=
  (List.range (n + 1)).flatMap (fun k =>
    (List.range (n + 1)).filterMap (fun m =>
      if 2 ^ k + coeff n * 5 ^ m < n then some (2 ^ k + coeff n * 5 ^ m)
      else none))

theorem mem_termList {n t : ℕ} :
    t ∈ termList n ↔ ∃ k m : ℕ, k ≤ n ∧ m ≤ n ∧
      t = 2 ^ k + coeff n * 5 ^ m ∧ 2 ^ k + coeff n * 5 ^ m < n := by
  rw [termList, List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hkm⟩
    rw [List.mem_range] at hk
    rw [List.mem_filterMap] at hkm
    obtain ⟨m, hm, hmm⟩ := hkm
    rw [List.mem_range] at hm
    have hmm' : (if 2 ^ k + coeff n * 5 ^ m < n
        then some (2 ^ k + coeff n * 5 ^ m) else none) = some t := hmm
    by_cases hlt : 2 ^ k + coeff n * 5 ^ m < n
    · rw [if_pos hlt] at hmm'
      exact ⟨k, m, by omega, by omega, (Option.some.inj hmm').symm, hlt⟩
    · rw [if_neg hlt] at hmm'
      simp at hmm'
  · rintro ⟨k, m, hk, hm, rfl, hlt⟩
    refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_filterMap]
    exact ⟨m, List.mem_range.mpr (by omega), by rw [if_pos hlt]⟩

/-- `true` iff `n` has a representation `n = p + t` with `t` an
    admissible squarefree term and `p = n - t` an odd prime. -/
def hasRep (n : ℕ) : Bool :=
  (termList n).any (fun t => sqFreeB t && decide (3 ≤ n - t) && primeB (n - t))

/-- The counterexample checker: `n` is prime and has no representation.
    This is the exact scope of `verify_zero.py`'s "VERIFIED ZERO". -/
def isZero (n : ℕ) : Bool := primeB n && !hasRep n

/-- The mathematical representation predicate (same as in
    Equivalence.lean): an admissible squarefree term `t < n` whose
    difference `n - t` is an odd prime. -/
def Rep (n : ℕ) : Prop :=
  ∃ k m : ℕ, Squarefree (2 ^ k + coeff n * 5 ^ m) ∧
    2 ^ k + coeff n * 5 ^ m < n ∧
    3 ≤ n - (2 ^ k + coeff n * 5 ^ m) ∧
    Nat.Prime (n - (2 ^ k + coeff n * 5 ^ m))

/-- A counterexample: a prime with no representation. -/
def Counterexample (n : ℕ) : Prop := Nat.Prime n ∧ ¬ Rep n

private theorem pow_gt (b k : ℕ) (hb : 1 < b) : k < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    calc k + 1 < b ^ k + 1 := by omega
    _ ≤ b ^ k + b ^ k := by omega
    _ ≤ b * b ^ k := by
        have h2 : 2 * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ (by omega)
        omega
    _ = b ^ (k + 1) := (pow_succ' b k).symm

theorem hasRep_iff {n : ℕ} : hasRep n = true ↔ Rep n := by
  constructor
  · intro h
    rw [hasRep, List.any_eq_true] at h
    obtain ⟨t, ht, htb⟩ := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at htb
    obtain ⟨⟨hsq, h3⟩, hp⟩ := htb
    have h3' : 3 ≤ n - t := of_decide_eq_true h3
    have hp' : Nat.Prime (n - t) := primeB_iff.mp hp
    obtain ⟨k, m, -, -, hteq, hlt⟩ := mem_termList.mp ht
    have ht1 : 1 ≤ t := by
      rw [hteq]
      have e1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have ec : 0 < coeff n := by unfold coeff; omega
      have e2 : 1 ≤ coeff n * 5 ^ m :=
        Nat.mul_pos ec (Nat.one_le_pow m 5 (by norm_num))
      omega
    have hsq' : Squarefree t := (sqFreeB_iff ht1).mp hsq
    exact ⟨k, m, by rwa [hteq] at hsq', hlt, by rwa [hteq] at h3', by rwa [hteq] at hp'⟩
  · intro h
    obtain ⟨k, m, hsq, hlt, h3, hp⟩ := h
    have hk : k ≤ n := by
      have h1 : 2 ^ k < n := lt_of_le_of_lt (Nat.le_add_right _ _) hlt
      have h2 : k < 2 ^ k := pow_gt 2 k (by norm_num)
      omega
    have hm : m ≤ n := by
      have h1 : 5 ^ m ≤ coeff n * 5 ^ m := by
        calc 5 ^ m = 1 * 5 ^ m := (Nat.one_mul _).symm
        _ ≤ coeff n * 5 ^ m := Nat.mul_le_mul_right _ (by unfold coeff; omega)
      have h2 : 5 ^ m < n := lt_of_le_of_lt (le_trans h1 (Nat.le_add_left _ _)) hlt
      have h3' : m < 5 ^ m := pow_gt 5 m (by norm_num)
      omega
    rw [hasRep, List.any_eq_true]
    refine ⟨2 ^ k + coeff n * 5 ^ m,
      mem_termList.mpr ⟨k, m, hk, hm, rfl, hlt⟩, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    have ht1 : 1 ≤ 2 ^ k + coeff n * 5 ^ m := by
      have e1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have ec : 0 < coeff n := by unfold coeff; omega
      have e2 : 1 ≤ coeff n * 5 ^ m :=
        Nat.mul_pos ec (Nat.one_le_pow m 5 (by norm_num))
      omega
    exact ⟨⟨(sqFreeB_iff ht1).mpr hsq, decide_eq_true h3⟩, primeB_iff.mpr hp⟩

theorem isZero_iff {n : ℕ} : isZero n = true ↔ Counterexample n := by
  have h1 : (isZero n = true) = (Nat.Prime n ∧ hasRep n = false) := by
    simp [isZero, primeB_iff, Bool.and_eq_true, Bool.not_eq_true]
  rw [h1]
  constructor
  · rintro ⟨hp, hf⟩
    refine ⟨hp, fun hr => ?_⟩
    have ht := hasRep_iff.mpr hr
    rw [hf] at ht
    exact Bool.false_ne_true ht
  · rintro ⟨hp, hnr⟩
    refine ⟨hp, ?_⟩
    by_contra hf
    cases h : hasRep n with
    | false => exact hf h
    | true => exact hnr (hasRep_iff.mp h)

/-! ## Tests on small cases (all by `decide`).

    Every prime `7 < n ≤ 47` in the test set has a representation
    (consistent with the conjecture and with Sun's verification
    frontier); the checker agrees. Two explicit witnesses:
    `11 = 5 + 6` (`t = 2^2 + 2·5^0`) and `13 = 7 + 6`. -/

theorem test_sqFreeB : sqFreeB 30 = true ∧ sqFreeB 12 = false ∧ sqFreeB 2 = true := by
  decide
theorem test_hasRep_11 : hasRep 11 = true := by decide
theorem test_hasRep_13 : hasRep 13 = true := by decide
theorem test_hasRep_17 : hasRep 17 = true := by decide
theorem test_hasRep_19 : hasRep 19 = true := by decide
theorem test_hasRep_23 : hasRep 23 = true := by decide
theorem test_hasRep_29 : hasRep 29 = true := by decide
theorem test_hasRep_31 : hasRep 31 = true := by decide
theorem test_hasRep_37 : hasRep 37 = true := by decide
theorem test_hasRep_41 : hasRep 41 = true := by decide
theorem test_hasRep_43 : hasRep 43 = true := by decide
theorem test_hasRep_47 : hasRep 47 = true := by decide
theorem test_isZero_11 : isZero 11 = false := by decide
theorem test_isZero_12 : isZero 12 = false := by decide

end A304081Checker

#print axioms A304081Checker.hasRep_iff
#print axioms A304081Checker.isZero_iff
#print axioms A304081Checker.test_hasRep_47
