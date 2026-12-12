module
public import Init
@[expose] public section
/-
  Wave781/Forced.lean

  RECONSTRUCTION (2026-12-03). This is NOT the original, independently replayed
  Lean 4.33.1 package (that package was lost in a VM reset). It was re-derived
  from the proof route only, and has no imports beyond Lean core (`Init`).

  Result: for every 2-colouring `c : Nat → Bool` and `m ≥ 1` there is a
  monochromatic ascending wave (gaps non-decreasing) of length `8m` inside
  `[1, 78m³+3m²+7m]`; reflecting gives the descending-wave predicate used by
  `Erdos781.f` in formal-conjectures@a1d76ef89faf1c1ddcb97a3539935e82e783ee34.
-/

namespace Wave781

/-- `y 0 < … < y (t-1)` is a monochromatic ascending wave of colour `γ`:
positive points, all `≤ p`, last point `p`, last gap `≤ g`, and `0 < g`.
For `t = 0`, `p` is a virtual endpoint and only `0 < g` matters. -/
structure Inv (c : Nat → Bool) (γ : Bool) (t : Nat) (y : Nat → Nat) (p g : Nat) : Prop where
  pos  : ∀ i, i < t → 0 < y i
  le   : ∀ i, i < t → y i ≤ p
  last : ∀ i, i + 1 = t → y i = p
  gap  : ∀ i, i + 2 = t → y (i + 1) ≤ y i + g
  mono : ∀ i, i + 1 < t → y i < y (i + 1)
  conv : ∀ i, i + 2 < t → 2 * y (i + 1) ≤ y i + y (i + 2)
  col  : ∀ i, i < t → c (y i) = γ
  gpos : 0 < g

/-- Matching colour at `p + g + j`: append it (new gap `g + j`). -/
theorem Inv.extend {c : Nat → Bool} {γ : Bool} {t : Nat} {y : Nat → Nat} {p g : Nat}
    (h : Inv c γ t y p g) (j : Nat) (hc : c (p + g + j) = γ) :
    Inv c γ (t + 1) (fun i => if i < t then y i else p + g + j) (p + g + j) (g + j) := by
  have hg := h.gpos
  constructor
  · intro i hi
    by_cases hit : i < t
    · simp only [hit, ↓reduceIte]; exact h.pos i hit
    · simp only [hit, ↓reduceIte]; omega
  · intro i hi
    by_cases hit : i < t
    · simp only [hit, ↓reduceIte]; have := h.le i hit; omega
    · simp only [hit, ↓reduceIte]; omega
  · intro i hi
    have hit : ¬ i < t := by omega
    simp only [hit, ↓reduceIte]
  · intro i hi
    have h1 : i < t := by omega
    have h2 : ¬ i + 1 < t := by omega
    simp only [h1, h2, ↓reduceIte]
    have := h.last i (by omega)
    omega
  · intro i hi
    have h1 : i < t := by omega
    by_cases h2 : i + 1 < t
    · simp only [h1, h2, ↓reduceIte]; exact h.mono i h2
    · simp only [h1, h2, ↓reduceIte]
      have := h.last i (by omega)
      omega
  · intro i hi
    have h1 : i < t := by omega
    have h2 : i + 1 < t := by omega
    by_cases h3 : i + 2 < t
    · simp only [h1, h2, h3, ↓reduceIte]; exact h.conv i h3
    · simp only [h1, h2, h3, ↓reduceIte]
      have e1 := h.last (i + 1) (by omega)
      have e2 := h.gap i (by omega)
      omega
  · intro i hi
    by_cases hit : i < t
    · simp only [hit, ↓reduceIte]; exact h.col i hit
    · simp only [hit, ↓reduceIte]; exact hc
  · omega

/-- No matching colour on `p+g, …, p+g+a`: these `a+1` points form a gap-one wave
of the other colour, ending at `p + g + a`. -/
theorem Inv.flip {c : Nat → Bool} {γ : Bool} {t : Nat} {y : Nat → Nat} {p g : Nat}
    (h : Inv c γ t y p g) (a : Nat) (hc : ∀ j, j ≤ a → c (p + g + j) = !γ) :
    Inv c (!γ) (a + 1) (fun i => p + g + i) (p + g + a) 1 := by
  have hg := h.gpos
  constructor
  · intro i _; omega
  · intro i hi; omega
  · intro i hi; omega
  · intro i _; omega
  · intro i _; omega
  · intro i _; omega
  · intro i hi; exact hc i (by omega)
  · omega

/-- The forcing step: inspect `p+g, …, p+g+a`. -/
theorem Inv.step {c : Nat → Bool} {γ : Bool} {t : Nat} {y : Nat → Nat} {p g : Nat}
    (h : Inv c γ t y p g) (a : Nat) :
    (∃ j, j ≤ a ∧
      Inv c γ (t + 1) (fun i => if i < t then y i else p + g + j) (p + g + j) (g + j)) ∨
    Inv c (!γ) (a + 1) (fun i => p + g + i) (p + g + a) 1 := by
  by_cases hex : ∃ j, j ≤ a ∧ c (p + g + j) = γ
  · obtain ⟨j, hj, hcj⟩ := hex
    exact Or.inl ⟨j, hj, h.extend j hcj⟩
  · refine Or.inr (h.flip a ?_)
    intro j hj
    have hne : c (p + g + j) ≠ γ := fun e => hex ⟨j, hj, e⟩
    revert hne
    cases c (p + g + j) <;> cases γ <;> decide

/-- Some monochromatic ascending wave of length `t` has endpoint `≤ P` and last gap `≤ D`. -/
def Reach (c : Nat → Bool) (t P D : Nat) : Prop :=
  ∃ γ y p g, Inv c γ t y p g ∧ p ≤ P ∧ g ≤ D

theorem Reach.mono {c : Nat → Bool} {t P D P' D' : Nat} (h : Reach c t P D)
    (hP : P ≤ P') (hD : D ≤ D') : Reach c t P' D' := by
  obtain ⟨γ, y, p, g, hi, hp, hg⟩ := h
  exact ⟨γ, y, p, g, hi, by omega, by omega⟩

/-- Start: `t = 0`, virtual endpoint `0`, gap `1`. -/
theorem reach_start (c : Nat → Bool) : Reach c 0 0 1 :=
  ⟨true, fun _ => 0, 0, 1,
    ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _),
     fun _ hi => absurd hi (by omega), fun _ hi => absurd hi (by omega),
     fun _ hi => absurd hi (by omega), fun _ hi => absurd hi (by omega),
     fun _ hi => absurd hi (Nat.not_lt_zero _), by omega⟩,
    Nat.le_refl 0, Nat.le_refl 1⟩

/-- Ordinary step (`a = t`): length `t+1`, bounds `(P+D+t, D+t)`. -/
theorem Reach.ord {c : Nat → Bool} {t P D : Nat} (h : Reach c t P D) :
    Reach c (t + 1) (P + D + t) (D + t) := by
  obtain ⟨γ, y, p, g, hi, hp, hg⟩ := h
  have hg0 := hi.gpos
  rcases hi.step t with ⟨j, hj, hi'⟩ | hi'
  · exact ⟨γ, _, _, _, hi', by omega, by omega⟩
  · exact ⟨!γ, _, _, _, hi', by omega, by omega⟩

/-- Fixed step with window `A`: extend, or restart with a gap-one wave of length `A+1`. -/
theorem Reach.fix {c : Nat → Bool} {t P D : Nat} (h : Reach c t P D) (A : Nat) :
    Reach c (t + 1) (P + D + A) (D + A) ∨ Reach c (A + 1) (P + D + A) 1 := by
  obtain ⟨γ, y, p, g, hi, hp, hg⟩ := h
  rcases hi.step A with ⟨j, hj, hi'⟩ | hi'
  · exact Or.inl ⟨γ, _, _, _, hi', by omega, by omega⟩
  · exact Or.inr ⟨!γ, _, _, _, hi', by omega, Nat.le_refl 1⟩

/-- Endpoint bound after `h` ordinary steps. -/
def ordP : Nat → Nat → Nat → Nat → Nat
  | _, P, _, 0 => P
  | t, P, D, h + 1 => ordP (t + 1) (P + D + t) (D + t) h

/-- Gap bound after `h` ordinary steps. -/
def ordD : Nat → Nat → Nat → Nat
  | _, D, 0 => D
  | t, D, h + 1 => ordD (t + 1) (D + t) h

/-- Endpoint bound after `h` fixed steps with window `A`. -/
def fixP : Nat → Nat → Nat → Nat → Nat
  | P, _, _, 0 => P
  | P, D, A, h + 1 => fixP (P + D + A) (D + A) A h

theorem Reach.ords {c : Nat → Bool} :
    ∀ (h t P D : Nat), Reach c t P D → Reach c (t + h) (ordP t P D h) (ordD t D h)
  | 0, t, P, D, hr => by simpa [ordP, ordD] using hr
  | h + 1, t, P, D, hr => by
      have hr' := Reach.ords h (t + 1) (P + D + t) (D + t) hr.ord
      have e : t + 1 + h = t + (h + 1) := by omega
      rw [e] at hr'
      exact hr'

theorem le_fixP : ∀ (h P D A : Nat), P ≤ fixP P D A h
  | 0, P, D, A => by simp [fixP]
  | h + 1, P, D, A => by
      have := le_fixP h (P + D + A) (D + A) A
      simp only [fixP]
      omega

theorem Reach.fixs {c : Nat → Bool} (A : Nat) :
    ∀ (h t P D : Nat), Reach c t P D →
      Reach c (t + h) (fixP P D A h) (D + h * A) ∨ Reach c (A + 1) (fixP P D A h) 1
  | 0, t, P, D, hr => Or.inl (by simpa [fixP] using hr)
  | h + 1, t, P, D, hr => by
      rcases hr.fix A with hr' | hr'
      · rcases Reach.fixs A h (t + 1) (P + D + A) (D + A) hr' with h2 | h2
        · left
          have e1 : t + 1 + h = t + (h + 1) := by omega
          have e2 : D + A + h * A = D + (h + 1) * A := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [e1, e2] at h2
          exact h2
        · right
          exact h2
      · right
        have := le_fixP h (P + D + A) (D + A) A
        exact hr'.mono (by simp only [fixP]; omega) (Nat.le_refl 1)

/-! Closed forms (denominators cleared). -/

theorem ordD_closed : ∀ (h t D : Nat), 2 * ordD t D h + h = 2 * D + 2 * h * t + h * h
  | 0, t, D => by simp [ordD]
  | h + 1, t, D => by
      have ih := ordD_closed h (t + 1) (D + t)
      simp only [ordD]
      grind

theorem ordP_closed : ∀ (h t P D : Nat),
    6 * ordP t P D h + h = 6 * P + 6 * h * D + 3 * t * h * (h + 1) + h * h * h
  | 0, t, P, D => by simp [ordP]
  | h + 1, t, P, D => by
      have ih := ordP_closed h (t + 1) (P + D + t) (D + t)
      simp only [ordP]
      grind

theorem fixP_closed : ∀ (h P D A : Nat), 2 * fixP P D A h = 2 * P + 2 * h * D + A * h * (h + 1)
  | 0, P, D, A => by simp [fixP]
  | h + 1, P, D, A => by
      have ih := fixP_closed h (P + D + A) (D + A) A
      simp only [fixP]
      grind

/-- Phases 1–2: `3m` ordinary steps from `(t,P,D) = (0,0,1)`, then `2m` fixed steps with `A = 3m`.
Either all fixed steps succeed (length `5m`) or the first failure restarts at length `3m+1`, gap `1`;
both with endpoint `≤ X₂ = (39m³+9m)/2`. -/
theorem phase12 (c : Nat → Bool) (m : Nat) :
    ∃ X2 Y2, 2 * X2 = 39 * m ^ 3 + 9 * m ∧ 2 * Y2 + 3 * m = 21 * m ^ 2 + 2 ∧
      (Reach c (5 * m) X2 Y2 ∨ Reach c (3 * m + 1) X2 1) := by
  have r1 := Reach.ords (3 * m) 0 0 1 (reach_start c)
  have r2 := Reach.fixs (3 * m) (2 * m) (0 + 3 * m) _ _ r1
  have e1 := ordD_closed (3 * m) 0 1
  have e2 := ordP_closed (3 * m) 0 0 1
  have e3 := fixP_closed (2 * m) (ordP 0 0 1 (3 * m)) (ordD 0 1 (3 * m)) (3 * m)
  refine ⟨fixP (ordP 0 0 1 (3 * m)) (ordD 0 1 (3 * m)) (3 * m) (2 * m),
    ordD 0 1 (3 * m) + 2 * m * (3 * m), ?_, ?_, ?_⟩
  · grind
  · grind
  · have e5 : 0 + 3 * m + 2 * m = 5 * m := by omega
    rw [e5] at r2
    exact r2

/-- Ascending form on `ℕ`: length `8m`, endpoint `≤ 78m³+3m²+7m`. -/
theorem forced_asc (c : Nat → Bool) (m : Nat) (hm : 1 ≤ m) :
    ∃ γ y p g, Inv c γ (8 * m) y p g ∧ p ≤ 78 * m ^ 3 + 3 * m ^ 2 + 7 * m := by
  obtain ⟨X2, Y2, hX2, hY2, r | r⟩ := phase12 c m
  · -- all `2m` fixed steps succeeded: `3m` more ordinary steps from length `5m`
    have r3 := Reach.ords (3 * m) _ _ _ r
    have e4 := ordP_closed (3 * m) (5 * m) X2 Y2
    have hX3 : 6 * ordP (5 * m) X2 Y2 (3 * m) = 6 * (78 * m ^ 3 + 3 * m ^ 2 + 7 * m) := by grind
    obtain ⟨γ, y, p, g, hi, hp, -⟩ := r3
    rw [show 5 * m + 3 * m = 8 * m by omega] at hi
    exact ⟨γ, y, p, g, hi, by omega⟩
  · -- first failure: `5m - 1` ordinary steps from length `3m+1`, gap `1`
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have r3 := Reach.ords (5 * n + 4) _ _ _ r
    have e4 := ordP_closed (5 * n + 4) (3 * (n + 1) + 1) X2 1
    obtain ⟨γ, y, p, g, hi, hp, -⟩ := r3
    rw [show 3 * (n + 1) + 1 + (5 * n + 4) = 8 * (n + 1) by omega] at hi
    exact ⟨γ, y, p, g, hi, by grind⟩

theorem Inv.lt_of_lt {c : Nat → Bool} {γ : Bool} {t : Nat} {y : Nat → Nat} {p g : Nat}
    (h : Inv c γ t y p g) : ∀ {i j : Nat}, i < j → j < t → y i < y j := by
  intro i j hij hjt
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : i = j
    · subst hj; exact h.mono i hjt
    · have h1 := ih (by omega) (by omega)
      have h2 := h.mono j hjt
      omega

/-- Reflection into `Fin N`, extension of the colouring, truncation to `k ≤ 8m` terms. -/
theorem forced_fin_gen (k m N : Nat) (hk : k ≤ 8 * m) (hm : 1 ≤ m)
    (hN : 78 * m ^ 3 + 3 * m ^ 2 + 7 * m ≤ N) (col : Fin N → Fin 2) :
    ∃ x : Fin k → Fin N,
      ((∀ ⦃a b : Fin k⦄, a < b → (x a : Nat) < (x b : Nat)) ∧
        ∀ i j l : Fin k, (i : Nat) + 1 = j → (j : Nat) + 1 = l →
          (x i : Nat) + (x l : Nat) ≤ 2 * (x j : Nat)) ∧
      ∃ γ, ∀ i, col (x i) = γ := by
  let c : Nat → Bool := fun z =>
    if h : 1 ≤ z ∧ z ≤ N then decide (col ⟨N - z, by omega⟩ = 1) else false
  obtain ⟨γ, y, p, g, hi, hp⟩ := forced_asc c m hm
  have hyN : ∀ j, j < 8 * m → 1 ≤ y j ∧ y j ≤ N := fun j hj =>
    ⟨hi.pos j hj, by have := hi.le j hj; omega⟩
  refine ⟨fun i => ⟨N - y (8 * m - 1 - i.val), ?_⟩, ⟨?_, ?_⟩, (if γ then 1 else 0), ?_⟩
  · have := hyN (8 * m - 1 - i.val) (by have := i.isLt; omega)
    omega
  · intro a b hab
    have hab' : a.val < b.val := hab
    have ha := a.isLt
    have hb := b.isLt
    have qa := hyN (8 * m - 1 - a.val) (by omega)
    have qb := hyN (8 * m - 1 - b.val) (by omega)
    have hlt := hi.lt_of_lt (i := 8 * m - 1 - b.val) (j := 8 * m - 1 - a.val) (by omega) (by omega)
    show N - y (8 * m - 1 - a.val) < N - y (8 * m - 1 - b.val)
    omega
  · intro i j l hij hjl
    have hil := i.isLt
    have hjl' := j.isLt
    have hll := l.isLt
    have q2 := hyN (8 * m - 1 - i.val) (by omega)
    have q1 := hyN (8 * m - 1 - j.val) (by omega)
    have q0 := hyN (8 * m - 1 - l.val) (by omega)
    have hc := hi.conv (8 * m - 1 - l.val) (by omega)
    have e1 : 8 * m - 1 - l.val + 1 = 8 * m - 1 - j.val := by omega
    have e2 : 8 * m - 1 - l.val + 2 = 8 * m - 1 - i.val := by omega
    rw [e1, e2] at hc
    show N - y (8 * m - 1 - i.val) + (N - y (8 * m - 1 - l.val)) ≤ 2 * (N - y (8 * m - 1 - j.val))
    omega
  · intro i
    have hj : 8 * m - 1 - i.val < 8 * m := by have := i.isLt; omega
    have hcol := hi.col _ hj
    have hb := hyN _ hj
    have hcz : c (y (8 * m - 1 - i.val)) =
        decide (col ⟨N - y (8 * m - 1 - i.val), by omega⟩ = 1) := dif_pos hb
    rw [hcz] at hcol
    show col ⟨N - y (8 * m - 1 - i.val), _⟩ = if γ then 1 else 0
    revert hcol
    generalize col ⟨N - y (8 * m - 1 - i.val), _⟩ = v
    revert v
    cases γ <;> decide

/-- **Main theorem (reconstruction).** For `k ≥ 1`, with `m = ⌈k/8⌉ = (k+7)/8` and
`N = 78m³+3m²+7m`, every `col : Fin N → Fin 2` admits `x : Fin k → Fin N` that is a
descending wave (strictly increasing, `x i + x l ≤ 2 x j` for consecutive `i, j, l`)
and monochromatic. This is exactly the membership condition in `Erdos781.f`, with
`StrictMono` unfolded. -/
theorem forced_fin (k : Nat) (hk : 1 ≤ k) :
    ∀ col : Fin (78 * ((k + 7) / 8) ^ 3 + 3 * ((k + 7) / 8) ^ 2 + 7 * ((k + 7) / 8)) → Fin 2,
      ∃ x : Fin k → Fin (78 * ((k + 7) / 8) ^ 3 + 3 * ((k + 7) / 8) ^ 2 + 7 * ((k + 7) / 8)),
        ((∀ ⦃a b : Fin k⦄, a < b → (x a : Nat) < (x b : Nat)) ∧
          ∀ i j l : Fin k, (i : Nat) + 1 = j → (j : Nat) + 1 = l →
            (x i : Nat) + (x l : Nat) ≤ 2 * (x j : Nat)) ∧
        ∃ γ, ∀ i, col (x i) = γ :=
  fun col => forced_fin_gen k ((k + 7) / 8) _ (by omega) (by omega) (Nat.le_refl _) col

/-- Explicit cubic form: `256·N(⌈k/8⌉) ≤ 39(k+7)³ + 12(k+7)² + 224(k+7)`,
so `limsup N/k³ ≤ 39/256`. -/
theorem bound_cubic (k : Nat) :
    256 * (78 * ((k + 7) / 8) ^ 3 + 3 * ((k + 7) / 8) ^ 2 + 7 * ((k + 7) / 8)) ≤
      39 * (k + 7) ^ 3 + 12 * (k + 7) ^ 2 + 224 * (k + 7) := by
  have h8 : 8 * ((k + 7) / 8) ≤ k + 7 := Nat.mul_div_le (k + 7) 8
  generalize (k + 7) / 8 = m at h8 ⊢
  generalize k + 7 = K at h8 ⊢
  have h2 : (8 * m) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left h8 2
  have h3 : (8 * m) ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left h8 3
  grind

end Wave781
