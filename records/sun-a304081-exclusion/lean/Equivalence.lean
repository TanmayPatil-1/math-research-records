/-
  Equivalence.lean — Component (4): the A304081 / A304122 parity
  equivalence, formalized.

  Sun's companion sequence A304122 counts representations on the
  *un-doubled* grid: with `T = {2^j + 5^m : j ≥ 1, squarefree}`,
  even `n` are counted as `n = p + t` with `t ∈ T`, and odd `n` as
  `n = p + 2t` with `t ∈ T`. The A304081 terms are
  `2^k + c·5^m` with `c = 1` (even `n`) or `c = 2` (odd `n`).

  The theorem below proves the two representation predicates coincide
  for every `n` — hence `a(n) > 0 ↔ a'(n) > 0`, and a counterexample
  to either formulation is a counterexample to the other. The proof is
  the one in `proof-recon/RECON.md` §1.7: on each parity grid, the
  rows that do not correspond are *inert* —

  * even grid, `k = 0`: `t = 1 + 5^m` is even, so `n - t` is even,
    never an odd prime;
  * odd grid, `k = 0`: `t = 1 + 2·5^m` is odd, so `n - t` is even;
  * odd grid, `k = 1`: `t = 2 + 2·5^m` is divisible by `4`, hence
    never squarefree;

  and on the live rows the doubling `t = 2s` is exact, using that
  `Squarefree (2s) ↔ Squarefree s` for odd `s`.
-/
import Mathlib.Tactic

namespace A304081Equivalence

/-- The A304081 parity coefficient: `c = 1 + (n mod 2)`. -/
def coeff (n : ℕ) : ℕ := 1 + n % 2

/-- A304081-admissible terms for `n`: squarefree values
    `2^k + coeff n · 5^m`, `k, m ≥ 0`. -/
def Adm81 (n t : ℕ) : Prop :=
  ∃ k m : ℕ, t = 2 ^ k + coeff n * 5 ^ m ∧ Squarefree t

/-- `n` has an A304081 representation: an admissible `t < n` with
    `n - t` an odd prime. -/
def Rep81 (n : ℕ) : Prop :=
  ∃ t : ℕ, Adm81 n t ∧ t < n ∧ 3 ≤ n - t ∧ Nat.Prime (n - t)

/-- Membership in Sun's base set `T = {2^j + 5^m : j ≥ 1, squarefree}`. -/
def InT (t : ℕ) : Prop :=
  ∃ j m : ℕ, 1 ≤ j ∧ t = 2 ^ j + 5 ^ m ∧ Squarefree t

/-- A304122-admissible terms: `t ∈ T` for even `n`, `t ∈ 2T` for
    odd `n`. -/
def Adm122 (n t : ℕ) : Prop :=
  if n % 2 = 0 then InT t else ∃ s : ℕ, InT s ∧ t = 2 * s

/-- `n` has an A304122 representation. -/
def Rep122 (n : ℕ) : Prop :=
  ∃ t : ℕ, Adm122 n t ∧ t < n ∧ 3 ≤ n - t ∧ Nat.Prime (n - t)

private theorem odd_five_pow (m : ℕ) : Odd (5 ^ m) := Odd.pow (by decide)

private theorem even_two_pow_succ (k : ℕ) : Even (2 ^ (k + 1)) :=
  ⟨2 ^ k, by rw [pow_succ, mul_two]⟩

private theorem prime_ge_three_odd {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
    Odd p := by
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact Nat.odd_iff.mpr h

/-- An even difference `n - t` (both even) is never an odd prime. -/
private theorem even_diff_not {n t : ℕ} (hn : Even n) (ht : Even t)
    (h3 : 3 ≤ n - t) (hp : Nat.Prime (n - t)) : False := by
  have hodd := prime_ge_three_odd hp h3
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := ht
  obtain ⟨c, hc⟩ := hodd
  omega

/-- An even difference `n - t` (both odd) is never an odd prime. -/
private theorem odd_diff_not {n t : ℕ} (hn : Odd n) (ht : Odd t)
    (h3 : 3 ≤ n - t) (hp : Nat.Prime (n - t)) : False := by
  have hodd := prime_ge_three_odd hp h3
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := ht
  obtain ⟨c, hc⟩ := hodd
  omega

/-- Doubling an odd number preserves squarefreeness. Proved from the
    definition: the key step is that `x * x ∣ 2 * s` forces
    `x * x ∣ s` when `s` is odd — for odd `x` because `x * x` is
    coprime to `2`, and for even `x` because `4 ∣ x * x ∣ 2 * s`
    would force `s` even (or `s = 0`), contradicting `hs`. -/
private theorem squarefree_two_mul {s : ℕ} (hs : Odd s) :
    Squarefree (2 * s) ↔ Squarefree s := by
  have key : ∀ x : ℕ, x * x ∣ 2 * s → x * x ∣ s := by
    intro x hx
    rcases Nat.even_or_odd x with hev | hodd
    · -- Even `x`: then `4 ∣ x * x ∣ 2 * s`, so `s` is even,
      -- contradicting `hs`.
      exfalso
      obtain ⟨y, hy⟩ := hev
      obtain ⟨z, hz⟩ := hx
      have h4 : (4 : ℕ) ∣ 2 * s := ⟨y * y * z, by rw [hz, hy]; ring⟩
      obtain ⟨w, hw⟩ := h4
      have hs_even : Even s := ⟨w, by omega⟩
      obtain ⟨q, hq⟩ := hs
      obtain ⟨r, hr⟩ := hs_even
      omega
    · have hxc : Nat.Coprime x 2 := by
        have h2p : Nat.Prime (2 : ℕ) := by norm_num
        have hleft : Nat.Coprime 2 x := by
          rw [h2p.coprime_iff_not_dvd]
          intro hd
          obtain ⟨q, hq⟩ := hodd
          have hev : Even x := even_iff_two_dvd.mpr hd
          obtain ⟨r, hr⟩ := hev
          omega
        exact hleft.symm
      have hcop : Nat.Coprime (x * x) 2 := by
        have h := hxc.pow_left 2
        rwa [pow_two] at h
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hx
  constructor
  · intro h x hx
    exact h x (dvd_trans hx (dvd_mul_left s 2))
  · intro h x hx
    exact h x (key x hx)

/-- A multiple of `4` is never squarefree (`2 * 2 ∣ t` forces
    `IsUnit 2`). -/
private theorem not_squarefree_of_four_dvd {t : ℕ} (h : 4 ∣ t) :
    ¬ Squarefree t := by
  intro hsq
  have hu := hsq 2 h
  rw [Nat.isUnit_iff] at hu
  norm_num at hu

/-- The equivalence of the two formulations' representation
    predicates, for every `n` (in particular for all `n > 7`, the
    conjecture's range). -/
theorem rep81_iff_rep122 (n : ℕ) : Rep81 n ↔ Rep122 n := by
  by_cases hn : n % 2 = 0
  · -- Even `n`: coefficient 1; the `k = 0` row is inert.
    have hc1 : coeff n = 1 := by simp [coeff, hn]
    have hnE : Even n := Nat.even_iff.mpr hn
    constructor
    · rintro ⟨t, ⟨k, m, ht_eq, hsq⟩, htn, h3, hp⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hte : Even t := by
          rw [ht_eq, hc1]
          simpa using Odd.add_odd odd_one (odd_five_pow m)
        exact False.elim (even_diff_not hnE hte h3 hp)
      · have hk1 : 1 ≤ k := by omega
        refine ⟨t, ?_, htn, h3, hp⟩
        have hAdm : Adm122 n t := by
          unfold Adm122
          rw [if_pos hn]
          exact ⟨k, m, hk1, by rw [ht_eq, hc1, one_mul], hsq⟩
        exact hAdm
    · rintro ⟨t, hAdm, htn, h3, hp⟩
      have hInT : InT t := by
        unfold Adm122 at hAdm
        rwa [if_pos hn] at hAdm
      obtain ⟨j, m, -, ht_eq, hsq⟩ := hInT
      refine ⟨t, ⟨j, m, ?_, hsq⟩, htn, h3, hp⟩
      rw [ht_eq, hc1, one_mul]
  · -- Odd `n`: coefficient 2; the `k = 0` row is inert by parity,
    -- the `k = 1` row is inert because `4 ∣ t`; rows `k ≥ 2` are
    -- exactly the doubled set `2T`.
    have hn1 : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by norm_num : 0 < 2)
      omega
    have hc2 : coeff n = 2 := by simp [coeff, hn1]
    have hnO : Odd n := Nat.odd_iff.mpr hn1
    constructor
    · rintro ⟨t, ⟨k, m, ht_eq, hsq⟩, htn, h3, hp⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hto : Odd t := by
          rw [ht_eq, hc2]
          simpa using odd_one.add_even (even_two.mul_right _)
        exact False.elim (odd_diff_not hnO hto h3 hp)
      · by_cases hk1 : k = 1
        · subst hk1
          obtain ⟨q, hq⟩ := odd_five_pow m
          have h4 : 4 ∣ t := ⟨q + 1, by rw [ht_eq, hc2, hq]; ring⟩
          exact False.elim (not_squarefree_of_four_dvd h4 hsq)
        · have hk2 : 2 ≤ k := by omega
          refine ⟨t, ?_, htn, h3, hp⟩
          have hpow : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
            nth_rewrite 1 [← Nat.sub_add_cancel (show 1 ≤ k by omega)]
            rw [pow_succ]
            ring
          have ht2 : t = 2 * (2 ^ (k - 1) + 5 ^ m) := by
            rw [ht_eq, hc2, hpow]; ring
          have hsodd : Odd (2 ^ (k - 1) + 5 ^ m) := by
            have hev : Even (2 ^ (k - 1)) := by
              have hkm : k - 1 = (k - 2) + 1 := by omega
              rw [hkm]
              exact even_two_pow_succ _
            exact hev.add_odd (odd_five_pow m)
          have hsq_s : Squarefree (2 ^ (k - 1) + 5 ^ m) :=
            (squarefree_two_mul hsodd).mp (by rwa [ht2] at hsq)
          have hAdm : Adm122 n t := by
            unfold Adm122
            rw [if_neg hn]
            exact ⟨2 ^ (k - 1) + 5 ^ m, ⟨k - 1, m, by omega, rfl, hsq_s⟩, ht2⟩
          exact hAdm
    · rintro ⟨t, hAdm, htn, h3, hp⟩
      have hAdm' : ∃ s : ℕ, InT s ∧ t = 2 * s := by
        unfold Adm122 at hAdm
        rwa [if_neg hn] at hAdm
      obtain ⟨s, ⟨j, m, hj, hs_eq, hsq_s⟩, ht2⟩ := hAdm'
      have hsodd : Odd s := by
        rw [hs_eq]
        have hev : Even (2 ^ j) := by
          have hjm : j = (j - 1) + 1 := by omega
          rw [hjm]
          exact even_two_pow_succ _
        exact hev.add_odd (odd_five_pow m)
      have hsq_t : Squarefree t := by
        have hsq2 : Squarefree (2 * s) := (squarefree_two_mul hsodd).mpr hsq_s
        rwa [← ht2] at hsq2
      refine ⟨t, ⟨j + 1, m, ?_, hsq_t⟩, htn, h3, hp⟩
      rw [hc2, ht2, hs_eq, pow_succ]
      ring

end A304081Equivalence

#print axioms A304081Equivalence.rep81_iff_rep122
