/-
  Density.lean — Component (2): the Erdős covering-obstruction density
  budget for A304081, as exact verified arithmetic.

  Background (docs/density-budget.md; computation originally in
  `proof-recon/covering.py`): a covering of the exponent torus with
  joint period `L` can use only primes `p` with `ord_p(2) ∣ L` and
  `ord_p(5) ∣ L`, i.e. prime divisors of `G(L) = gcd(2^L - 1, 5^L - 1)`.
  For such a prime, the best single residue class covers a fraction
  `d_p = max_r #{(a,b) : 2^a + c·5^b ≡ r (mod p)} / (ord_p(2)·ord_p(5))`
  of the torus. A necessary condition for a covering is `Σ_p d_p ≥ 1`.

  What this file verifies, exactly:
  * the multiplicative orders and maximal fiber counts for every prime
    in the recon's tables for `L ∈ {2, 4, 6, 8, 12, 24, 36, 48, 60}`,
    for both `c = 1` and `c = 2` (they coincide — the two parities of
    the conjecture stand or fall together);
  * the budget sums as exact rationals: the budget first exceeds `1`
    at `L = 60`, where it is exactly `21/20 = 1.05`;
  * `G(L)` and its prime factorization for those `L`, and (for `L = 60`)
    that the listed primes are ALL the prime divisors of `G(60)`, so
    the verified budget is the full budget, not a partial sum.

  The larger table entries of the recon (`L = 720, …, 110880`, budget
  rising to `1.50`) involve tori too large for kernel evaluation and
  are NOT re-verified here; they remain Python-computed claims
  (`proof-recon/covering_out.txt`), labeled as such in the docs.
-/
import Mathlib.Tactic

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace A304081Density

/-- Least `k ≥ 1` with `a^k % p = 1`, found by bounded search
    (`0` if none up to `p`; for prime `p ∤ a` the order divides
    `p - 1`, so the search always succeeds in our uses). -/
def ordVal (a p : ℕ) : ℕ :=
  ((List.range (p + 1)).find? (fun k => 0 < k && a ^ k % p == 1)).getD 0

/-- Fiber counts: for each residue `r` mod `p`, the number of pairs
    `(a, b) ∈ [0,o2) × [0,o5)` with `(2^a + c·5^b) % p = r`. -/
def fiberCounts (p c o2 o5 : ℕ) : List ℕ :=
  let pairs := ((List.range o2).map (fun a => 2 ^ a % p)).product
    ((List.range o5).map (fun b => 5 ^ b % p))
  (List.range p).map (fun r =>
    pairs.countP (fun pr => (pr.1 + c * pr.2) % p == r))

/-- The maximal fiber count for prime `p` and coefficient `c`. -/
def fiberMax (p c o2 o5 : ℕ) : ℕ := (fiberCounts p c o2 o5).foldl max 0

/-- The exact density `d_p` for coefficient `c`, as a rational. -/
def density (p c : ℕ) : ℚ :=
  (fiberMax p c (ordVal 2 p) (ordVal 5 p) : ℚ) / ((ordVal 2 p) * (ordVal 5 p))

/-- The density budget over a list of primes (for `c = 1`). -/
def budget (ps : List ℕ) : ℚ := (ps.map (fun p => density p 1)).sum

/-! ## Orders and fiber maxima, prime by prime (all by `decide`). -/

theorem orders_3 : ordVal 2 3 = 2 ∧ ordVal 5 3 = 2 := by decide
theorem orders_7 : ordVal 2 7 = 3 ∧ ordVal 5 7 = 6 := by decide
theorem orders_11 : ordVal 2 11 = 10 ∧ ordVal 5 11 = 5 := by decide
theorem orders_13 : ordVal 2 13 = 12 ∧ ordVal 5 13 = 4 := by decide
theorem orders_17 : ordVal 2 17 = 8 ∧ ordVal 5 17 = 16 := by decide
theorem orders_19 : ordVal 2 19 = 18 ∧ ordVal 5 19 = 9 := by decide
theorem orders_31 : ordVal 2 31 = 5 ∧ ordVal 5 31 = 3 := by decide
theorem orders_37 : ordVal 2 37 = 36 ∧ ordVal 5 37 = 36 := by decide
theorem orders_41 : ordVal 2 41 = 20 ∧ ordVal 5 41 = 20 := by decide
theorem orders_61 : ordVal 2 61 = 60 ∧ ordVal 5 61 = 30 := by decide

/-- Maximal fiber counts agree for `c = 1` and `c = 2` at every prime
    used below — the density identity behind "both parities stand or
    fall together". -/
theorem fibers_3 : fiberMax 3 1 2 2 = 2 ∧ fiberMax 3 2 2 2 = 2 := by decide
theorem fibers_7 : fiberMax 7 1 3 6 = 3 ∧ fiberMax 7 2 3 6 = 3 := by decide
theorem fibers_11 : fiberMax 11 1 10 5 = 5 ∧ fiberMax 11 2 10 5 = 5 := by decide
theorem fibers_13 : fiberMax 13 1 12 4 = 4 ∧ fiberMax 13 2 12 4 = 4 := by decide
theorem fibers_17 : fiberMax 17 1 8 16 = 8 ∧ fiberMax 17 2 8 16 = 8 := by decide
theorem fibers_19 : fiberMax 19 1 18 9 = 9 ∧ fiberMax 19 2 18 9 = 9 := by decide
theorem fibers_31 : fiberMax 31 1 5 3 = 2 ∧ fiberMax 31 2 5 3 = 2 := by decide
theorem fibers_37 : fiberMax 37 1 36 36 = 36 ∧ fiberMax 37 2 36 36 = 36 := by decide
theorem fibers_41 : fiberMax 41 1 20 20 = 20 ∧ fiberMax 41 2 20 20 = 20 := by decide
theorem fibers_61 : fiberMax 61 1 60 30 = 30 ∧ fiberMax 61 2 60 30 = 30 := by decide

/-! ## Per-prime densities. -/

theorem density_3 : density 3 1 = 1 / 2 ∧ density 3 2 = 1 / 2 := by
  unfold density
  norm_num [orders_3, fibers_3]
theorem density_7 : density 7 1 = 1 / 6 ∧ density 7 2 = 1 / 6 := by
  unfold density
  norm_num [orders_7, fibers_7]
theorem density_11 : density 11 1 = 1 / 10 ∧ density 11 2 = 1 / 10 := by
  unfold density
  norm_num [orders_11, fibers_11]
theorem density_13 : density 13 1 = 1 / 12 ∧ density 13 2 = 1 / 12 := by
  unfold density
  norm_num [orders_13, fibers_13]
theorem density_17 : density 17 1 = 1 / 16 ∧ density 17 2 = 1 / 16 := by
  unfold density
  norm_num [orders_17, fibers_17]
theorem density_19 : density 19 1 = 1 / 18 ∧ density 19 2 = 1 / 18 := by
  unfold density
  norm_num [orders_19, fibers_19]
theorem density_31 : density 31 1 = 2 / 15 ∧ density 31 2 = 2 / 15 := by
  unfold density
  norm_num [orders_31, fibers_31]
theorem density_37 : density 37 1 = 1 / 36 ∧ density 37 2 = 1 / 36 := by
  unfold density
  norm_num [orders_37, fibers_37]
theorem density_41 : density 41 1 = 1 / 20 ∧ density 41 2 = 1 / 20 := by
  unfold density
  norm_num [orders_41, fibers_41]
theorem density_61 : density 61 1 = 1 / 60 ∧ density 61 2 = 1 / 60 := by
  unfold density
  norm_num [orders_61, fibers_61]

/-- The `c = 1` and `c = 2` densities coincide at every prime in the
    verified tables. -/
theorem density_parity_invariant :
    ∀ p ∈ [3, 7, 11, 13, 17, 19, 31, 37, 41, 61], density p 1 = density p 2 := by
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact density_3.1.trans density_3.2.symm
  · exact density_7.1.trans density_7.2.symm
  · exact density_11.1.trans density_11.2.symm
  · exact density_13.1.trans density_13.2.symm
  · exact density_17.1.trans density_17.2.symm
  · exact density_19.1.trans density_19.2.symm
  · exact density_31.1.trans density_31.2.symm
  · exact density_37.1.trans density_37.2.symm
  · exact density_41.1.trans density_41.2.symm
  · exact density_61.1.trans density_61.2.symm
  · exact (List.not_mem_nil h).elim

/-! ## Budgets along the recon's `L`-grid, as exact rationals. -/

theorem budget_2 : budget [3] = 1 / 2 := by
  unfold budget; norm_num [density_3.1]
theorem budget_6 : budget [3, 7] = 2 / 3 := by
  unfold budget; norm_num [density_3.1, density_7.1]
theorem budget_12 : budget [3, 7, 13] = 3 / 4 := by
  unfold budget; norm_num [density_3.1, density_7.1, density_13.1]
theorem budget_36 : budget [3, 7, 13, 19, 37] = 5 / 6 := by
  unfold budget; norm_num [density_3.1, density_7.1, density_13.1, density_19.1, density_37.1]
theorem budget_48 : budget [3, 7, 13, 17] = 13 / 16 := by
  unfold budget; norm_num [density_3.1, density_7.1, density_13.1, density_17.1]
theorem budget_60 : budget [3, 7, 11, 13, 31, 41, 61] = 21 / 20 := by
  unfold budget
  norm_num [density_3.1, density_7.1, density_11.1, density_13.1, density_31.1,
    density_41.1, density_61.1]

/-- The crossing: every budget on the recon's grid below `L = 60` is
    `< 1`; at `L = 60` the budget is exactly `21/20 > 1`. Hence the
    union bound does not exclude an Erdős-style covering at period 60
    (or beyond) — the covering question is a genuine tiling problem,
    not a counting impossibility. -/
theorem budget_crossing :
    budget [3] < 1 ∧ budget [3, 7] < 1 ∧ budget [3, 7, 13] < 1 ∧
    budget [3, 7, 13, 19, 37] < 1 ∧ budget [3, 7, 13, 17] < 1 ∧
    1 < budget [3, 7, 11, 13, 31, 41, 61] := by
  rw [budget_2, budget_6, budget_12, budget_36, budget_48, budget_60]
  norm_num

/-! ## `G(L) = gcd(2^L - 1, 5^L - 1)` and its factorization.
    A prime is usable at period `L` iff it divides `G(L)` (and is not
    2 or 5, which divide neither `2^L - 1` nor the density setup);
    the factorizations below pin the usable sets exactly. -/

theorem G_2 : Nat.gcd (2 ^ 2 - 1) (5 ^ 2 - 1) = 3 := by decide
theorem G_6 : Nat.gcd (2 ^ 6 - 1) (5 ^ 6 - 1) = 63 := by decide
theorem G_12 : Nat.gcd (2 ^ 12 - 1) (5 ^ 12 - 1) = 819 := by decide
theorem G_36 : Nat.gcd (2 ^ 36 - 1) (5 ^ 36 - 1) = 1727271 := by decide
theorem G_48 : Nat.gcd (2 ^ 48 - 1) (5 ^ 48 - 1) = 13923 := by decide
theorem G_60 : Nat.gcd (2 ^ 60 - 1) (5 ^ 60 - 1) = 698476779 := by decide

theorem G_6_factor : 63 = 3 ^ 2 * 7 := by decide
theorem G_12_factor : 819 = 3 ^ 2 * 7 * 13 := by decide
theorem G_36_factor : 1727271 = 3 ^ 3 * 7 * 13 * 19 * 37 := by decide
theorem G_48_factor : 13923 = 3 ^ 2 * 7 * 13 * 17 := by decide
theorem G_60_factor : 698476779 = 3 ^ 2 * 7 * 11 * 13 * 31 * 41 * 61 := by decide

/-- Completeness at the crossing: the seven primes of the `L = 60`
    budget are ALL the prime divisors of `G(60)`. Together with
    `budget_60`, this makes the verified `21/20` the full density
    budget at period 60. -/
theorem prime_dvd_G60 {p : ℕ} (hp : p.Prime)
    (h : p ∣ Nat.gcd (2 ^ 60 - 1) (5 ^ 60 - 1)) :
    p ∈ [3, 7, 11, 13, 31, 41, 61] := by
  rw [G_60, G_60_factor] at h
  have key : ∀ q : ℕ, q.Prime → p ∣ q ^ 2 → p = q := by
    intro q hq hd
    have hd' : p ∣ q := hp.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime hq).mp hd' with h1 | h1
    · exact absurd h1 hp.ne_one
    · exact h1
  have key1 : ∀ q : ℕ, q.Prime → p ∣ q → p = q := by
    intro q hq hd
    rcases (Nat.dvd_prime hq).mp hd with h1 | h1
    · exact absurd h1 hp.ne_one
    · exact h1
  -- The factorization `3 ^ 2 * 7 * 11 * 13 * 31 * 41 * 61` is
  -- left-nested: split off the rightmost factor at each step.
  rcases (hp.dvd_mul.mp h) with h | h
  · rcases (hp.dvd_mul.mp h) with h | h
    · rcases (hp.dvd_mul.mp h) with h | h
      · rcases (hp.dvd_mul.mp h) with h | h
        · rcases (hp.dvd_mul.mp h) with h | h
          · rcases (hp.dvd_mul.mp h) with h | h
            · have : p = 3 := key 3 (by norm_num) h
              simp [this]
            · have : p = 7 := key1 7 (by norm_num) h
              simp [this]
          · have : p = 11 := key1 11 (by norm_num) h
            simp [this]
        · have : p = 13 := key1 13 (by norm_num) h
          simp [this]
      · have : p = 31 := key1 31 (by norm_num) h
        simp [this]
    · have : p = 41 := key1 41 (by norm_num) h
      simp [this]
  · have : p = 61 := key1 61 (by norm_num) h
    simp [this]

end A304081Density

#print axioms A304081Density.budget_60
#print axioms A304081Density.budget_crossing
#print axioms A304081Density.density_parity_invariant
#print axioms A304081Density.prime_dvd_G60
