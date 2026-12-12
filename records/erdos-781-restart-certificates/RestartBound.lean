module
public import Restart256
public import Solution
@[expose] public section

namespace Wave781.Restart
/-- Reflection and prefix truncation, adapted from Wave781.forced_fin_gen
for arbitrary output length and endpoint. -/
theorem reflectBound (k L N : Nat) (hk : k ≤ L)
    (asc : ∀ c : Nat → Bool, ∃ q G, Reach c L q G ∧ q ≤ N)
    (col : Fin N → Fin 2) :
    ∃ x : Fin k → Fin N,
      ((∀ ⦃a b : Fin k⦄, a < b → (x a : Nat) < (x b : Nat)) ∧
        ∀ i j l : Fin k, (i : Nat) + 1 = j → (j : Nat) + 1 = l →
          (x i : Nat) + (x l : Nat) ≤ 2 * (x j : Nat)) ∧
      ∃ γ, ∀ i, col (x i) = γ := by
  let c : Nat → Bool := fun z =>
    if h : 1 ≤ z ∧ z ≤ N then decide (col ⟨N - z, by omega⟩ = 1) else false
  obtain ⟨q, G, ⟨γ, y, p, g, hi, hp, _⟩, hN⟩ := asc c
  have hyN : ∀ j, j < L → 1 ≤ y j ∧ y j ≤ N := fun j hj =>
    ⟨hi.pos j hj, by have := hi.le j hj; omega⟩
  refine ⟨fun i => ⟨N - y (L - 1 - i.val), ?_⟩, ⟨?_, ?_⟩, (if γ then 1 else 0), ?_⟩
  · have := hyN (L - 1 - i.val) (by have := i.isLt; omega)
    omega
  · intro a b hab
    have hab' : a.val < b.val := hab
    have ha := a.isLt
    have hb := b.isLt
    have qa := hyN (L - 1 - a.val) (by omega)
    have qb := hyN (L - 1 - b.val) (by omega)
    have hlt := hi.lt_of_lt (i := L - 1 - b.val) (j := L - 1 - a.val) (by omega) (by omega)
    show N - y (L - 1 - a.val) < N - y (L - 1 - b.val)
    omega
  · intro i j l hij hjl
    have hil := i.isLt
    have hjl' := j.isLt
    have hll := l.isLt
    have q2 := hyN (L - 1 - i.val) (by omega)
    have q1 := hyN (L - 1 - j.val) (by omega)
    have q0 := hyN (L - 1 - l.val) (by omega)
    have hc := hi.conv (L - 1 - l.val) (by omega)
    have e1 : L - 1 - l.val + 1 = L - 1 - j.val := by omega
    have e2 : L - 1 - l.val + 2 = L - 1 - i.val := by omega
    rw [e1, e2] at hc
    show N - y (L - 1 - i.val) + (N - y (L - 1 - l.val)) ≤ 2 * (N - y (L - 1 - j.val))
    omega
  · intro i
    have hj : L - 1 - i.val < L := by have := i.isLt; omega
    have hcol := hi.col _ hj
    have hb := hyN _ hj
    have hcz : c (y (L - 1 - i.val)) =
        decide (col ⟨N - y (L - 1 - i.val), by omega⟩ = 1) := dite_eq_left hb
    rw [hcz] at hcol
    show col ⟨N - y (L - 1 - i.val), _⟩ = if γ then 1 else 0
    revert hcol
    generalize col ⟨N - y (L - 1 - i.val), _⟩ = v
    revert v
    cases γ <;> decide


theorem f_le (k L N : Nat) (hk : k ≤ L)
    (asc : ∀ c : Nat → Bool, ∃ q G, Reach c L q G ∧ q ≤ N) : Erdos781.f k ≤ N := by
  unfold Erdos781.f
  apply Nat.sInf_le
  intro c
  obtain ⟨x, ⟨hmono, hwave⟩, γ, hγ⟩ := reflectBound k L N hk asc c
  refine ⟨x, ⟨?_, hwave⟩, γ, hγ⟩
  intro a b hab
  exact hmono hab

end Wave781.Restart

namespace Erdos781

/-- Finite, all-k bound from the 256-row integer restart certificate. -/
theorem restart781 (k : ℕ) (hk : 1 ≤ k) :
    f k ≤ 11062893 * ((k+255)/256+1)^3 / 6 := by
  let m := (k+255)/256
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hl : k ≤ 256*m := by dsimp [m]; omega
  apply Wave781.Restart.f_le k (256*m) _ hl
  intro c
  obtain ⟨q, G, hr, hq⟩ := Wave781.Restart.asc256 hm c
  exact ⟨q, G, hr, (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
    (by rw [Nat.mul_comm q 6]; exact hq)⟩

end Erdos781

#check Erdos781.restart781
#print axioms Erdos781.restart781

