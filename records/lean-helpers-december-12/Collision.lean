import Lean

namespace Erdos1052

/-- Product of p^e+1 over the supplied prime-power entries (p,e). -/
def successorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (p,e) :: tail => (p ^ e + 1) * successorProduct tail

theorem dvd_successorProduct_of_mem {r : Nat} {pe : Nat × Nat}
    {entries : List (Nat × Nat)} (hmem : pe ∈ entries)
    (hdvd : r ∣ pe.1 ^ pe.2 + 1) : r ∣ successorProduct entries := by
  induction entries with
  | nil => simp at hmem
  | cons head tail ih =>
    rw [List.mem_cons] at hmem
    change r ∣ (head.1 ^ head.2 + 1) * successorProduct tail
    rcases hmem with heq | htail
    · subst head
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ih htail) (Nat.dvd_mul_left _ _)

theorem sq_dvd_successorProduct_of_two_sources {r : Nat}
    {a b : Nat × Nat} {entries : List (Nat × Nat)}
    (ha : a ∈ entries) (hb : b ∈ entries) (hne : a ≠ b)
    (hda : r ∣ a.1 ^ a.2 + 1) (hdb : r ∣ b.1 ^ b.2 + 1) :
    r ^ 2 ∣ successorProduct entries := by
  induction entries with
  | nil => simp at ha
  | cons head tail ih =>
    rw [List.mem_cons] at ha hb
    change r ^ 2 ∣ (head.1 ^ head.2 + 1) * successorProduct tail
    rcases ha with heq | ha
    · subst head
      rcases hb with heq | hb
      · exact (hne heq.symm).elim
      · simpa [Nat.pow_succ] using Nat.mul_dvd_mul hda (dvd_successorProduct_of_mem hb hdb)
    · rcases hb with heq | hb
      · subst head
        simpa [Nat.pow_succ] using Nat.mul_dvd_mul hdb (dvd_successorProduct_of_mem ha hda)
      · exact Nat.dvd_trans (ih ha hb) (Nat.dvd_mul_left _ _)

theorem two_sources_conflict {n r : Nat} {a b : Nat × Nat}
    {entries : List (Nat × Nat)} (hprod : successorProduct entries = 2 * n)
    (hvaluation : ¬ r ^ 2 ∣ 2 * n)
    (ha : a ∈ entries) (hb : b ∈ entries) (hne : a ≠ b)
    (hda : r ∣ a.1 ^ a.2 + 1) (hdb : r ∣ b.1 ^ b.2 + 1) : False := by
  exact hvaluation (hprod ▸ sq_dvd_successorProduct_of_two_sources ha hb hne hda hdb)

private theorem dvd_of_dvd_two_mul_of_odd {r t n : Nat}
    (hr : r = 2 * t + 1) (h : r ∣ 2 * n) : r ∣ n := by
  obtain ⟨k, hk⟩ := h
  have hk' := hk
  rw [hr, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at hk'
  have heven : k = 2 * (k / 2) := by omega
  have heq : 2 * n = 2 * (r * (k / 2)) := calc
    2 * n = r * k := hk
    _ = r * (2 * (k / 2)) := congrArg (r * ·) heven
    _ = 2 * (r * (k / 2)) := Nat.mul_left_comm _ _ _
  exact ⟨k / 2, by omega⟩

/-- The two membership implications are the prime-power-list interface for
the two odd simple bases forced in this argument. -/
theorem b25_collision_at_seven {n : Nat} {entries : List (Nat × Nat)}
    (hprod : successorProduct entries = 2 * n)
    (hseven : 7 ∣ n ∧ ¬ 7 ^ 2 ∣ n)
    (h3 : (3, 25) ∈ entries)
    (hLarge : 22996651 ∣ n → (22996651, 1) ∈ entries)
    (h223 : 223 ∣ n → (223, 1) ∈ entries) : False := by
  have hdLarge : 22996651 ∣ (3 : Nat) ^ 25 + 1 := by decide
  have hLargeProd : 22996651 ∣ 2 * n :=
    hprod ▸ dvd_successorProduct_of_mem h3 hdLarge
  have hLargeMem : (22996651, 1) ∈ entries :=
    hLarge (dvd_of_dvd_two_mul_of_odd (t := 11498325) (by decide) hLargeProd)
  have hd223 : 223 ∣ (22996651 : Nat) ^ 1 + 1 := by decide
  have h223Prod : 223 ∣ 2 * n :=
    hprod ▸ dvd_successorProduct_of_mem hLargeMem hd223
  have h223Mem : (223, 1) ∈ entries :=
    h223 (dvd_of_dvd_two_mul_of_odd (t := 111) (by decide) h223Prod)
  have h49 : ¬ 7 ^ 2 ∣ 2 * n := by
    intro h
    exact hseven.2 (dvd_of_dvd_two_mul_of_odd (t := 24) (by decide) h)
  exact two_sources_conflict (r := 7) hprod h49 hLargeMem h223Mem
    (by decide) (by decide) (by decide)

#print axioms two_sources_conflict
#print axioms b25_collision_at_seven
#check two_sources_conflict
#check b25_collision_at_seven

end Erdos1052
