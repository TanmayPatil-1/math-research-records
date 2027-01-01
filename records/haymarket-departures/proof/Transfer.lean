/- For minute-resolution schedules the rejection window sometimes contains
   two grid points. All times are integer seconds measured from the arrival.
   Qualifying at the threshold is allowed, even at its exact value. -/
namespace Transfer

def removed (b gap : Nat) : Prop := 167 + b ≤ gap ∧ gap < 230 + b

def earliest (offered : Nat → Prop) (threshold chosen : Nat) : Prop :=
  offered chosen ∧ threshold ≤ chosen ∧ ∀ d, offered d → threshold ≤ d → chosen ≤ d

/-- The predicate offered can already enforce the horizon and service-date cut.
    A changed choice includes the case where the new rule leaves no departure. -/
theorem changesIff (offered : Nat → Prop) (b d : Nat)
    (base : earliest offered (167 + b) d) :
    (¬ earliest offered (230 + b) d) ↔ ∃ t, offered t ∧ removed b t := by
  obtain ⟨hd, enough, first⟩ := base
  constructor
  · intro h
    have less : d < 230 + b := by
      apply Nat.lt_of_not_ge
      intro large
      apply h
      exact ⟨hd, large, fun t ht hmin => first t ht (by omega)⟩
    exact ⟨d, hd, enough, less⟩
  · rintro ⟨t, ht, good, low⟩ old
    have le := first t ht good
    have hi := old.2.1
    omega

/-- A complete characterization for every whole-minute gap and every
    nonnegative whole-second buffer, with no 120-second restriction. -/
theorem allMinutes (b m : Nat) :
    removed b (60 * m) ↔
      (m = 3 + b / 60 ∧ b % 60 ≤ 13) ∨ (m = 4 + b / 60 ∧ 11 ≤ b % 60) := by
  unfold removed
  omega

theorem twoLengths (b : Nat) :
    (∃ i j : Nat, i < j ∧ removed b (60*i) ∧ removed b (60*j)) ↔
      11 ≤ b % 60 ∧ b % 60 ≤ 13 := by
  constructor
  · rintro ⟨i,j,lt,hi,hj⟩
    rw [allMinutes] at hi hj
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨3 + b / 60, 4 + b / 60, by omega,
      (allMinutes b _).2 (.inl ⟨rfl,hi⟩), (allMinutes b _).2 (.inr ⟨rfl,lo⟩)⟩

/-- Distinct departures separated by at least 63 seconds cannot both be lost
    for one arrival at the same buffer. -/
theorem onePerArrival (b u v : Nat) (separated : u + 63 ≤ v)
    (hu : removed b u) (hv : removed b v) : False := by
  unfold removed at hu hv
  omega

#print axioms changesIff
#print axioms allMinutes
#print axioms twoLengths
#print axioms onePerArrival
end Transfer
