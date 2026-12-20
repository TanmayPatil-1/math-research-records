import FractionalChords

-- SPDX-License-Identifier: Apache-2.0
/-!
# Few chords at fixed degeneracy

Tanmay Patil with OpenAI Codex, 20 December 2026.
See FIXED.md for sources, attribution and the proof guide.

Theorem Light.fixed_chords replaces the quadratic degeneracy bound in
Light.few_chords. Given r ≥ 2 and T > 1 with T (1 − 1/T)^r < 1, a graph
of degeneracy at most r can have fractional chromatic number strictly
greater than T with the same sparsity guarantees. The right degree stays
fixed at r through a finite number of stages. The final argument also
counts edges of every subgraph with bounded maximum degree.
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical
namespace Light

/-- The geometric mean is bounded by a positive arithmetic mean. -/
theorem compare_mean {I : Type} (S : Finset I) (a : I → ℝ) {m : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hm : 0 < m) (ht : ∑ i ∈ S, a i ≤ S.card * m) :
    (∏ i ∈ S, a i) ≤ m ^ S.card := by
  have he : (∑ i ∈ S, (a i / m - 1)) ≤ 0 := by
    rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ hm).mpr ht)
  apply (div_le_one (pow_pos hm S.card)).mp
  rw [← prod_const,← prod_div_distrib]
  apply le_trans (b := ∏ i ∈ S, Real.exp (a i / m - 1))
  · refine prod_le_prod (fun i hi => div_nonneg (ha i hi) hm.le) fun i _ => ?_
    linarith only [Real.add_one_le_exp (a i / m - 1)]
  rw [← Real.exp_sum]
  exact Real.exp_le_one_iff.mpr he

/-- Interpolate the power between 1 and q. -/
theorem pow_chord {q u : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (k : ℕ) : (1-u+u*q)^k ≤ 1-u + u*q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : 0 ≤ 1-u+u*q := add_nonneg (sub_nonneg.mpr hu') (mul_nonneg hu hq)
    rw [pow_succ,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih ht).trans
    have hh := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu'))
      (mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr (pow_le_one₀ (n := k) hq hq')))
    linarith only [hh]

/-- Payoff of the included mass plus the probability of missing every label. -/
theorem weighted_miss {I : Type} (S : Finset I) (w : I → ℝ)
    {T s : ℝ} (hT : 1 < T) (hs : 0 < s) (hst : s ≤ T)
    (hn : ∀ i ∈ S, 0 ≤ w i) (hw : ∀ i ∈ S, w i ≤ 1)
    (hsw : ∀ i ∈ S, w i ≤ s) (hS : 0 < S.card) :
    (∑ i ∈ S, w i) + (S.card : ℝ) * (∏ i ∈ S, (1-w i/s)) ≤
      (S.card : ℝ) * (1+(1-1/T)^S.card) := by
  let q := 1-1/T
  have hT' : 0 < T := lt_trans zero_lt_one hT
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hT').mpr hT)
  have hq' : q ≤ 1 := sub_le_self _ (by positivity)
  let u := (∑ i ∈ S, w i) / S.card
  have hC : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hu : 0 ≤ u := div_nonneg (sum_nonneg hn) hC.le
  have hu' : u ≤ 1 := by
    apply (div_le_one hC).mpr
    simpa using (sum_le_sum hw)
  have hu₀ : (S.card : ℝ) * u = ∑ i ∈ S, w i := mul_div_cancel₀ _ hC.ne'
  have hm : 0 < 1-u+u*q := by
    nlinarith only [hq,mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hq')]
  have hp : (∏ i ∈ S, (1 - w i/s)) ≤ (1-u+u*q)^S.card := by
    refine compare_mean _ _ (fun i hi => sub_nonneg.mpr ((div_le_one hs).mpr (hsw i hi))) hm ?_
    rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
    have hst' := div_le_div_of_nonneg_left (sum_nonneg hn) hs hst
    apply (sub_le_sub_left hst' _).trans
    rw [← hu₀]; unfold q
    exact le_of_eq (by ring)
  have hk := hp.trans (pow_chord hq.le hq' hu hu' _)
  have h1 := mul_le_of_le_one_left (pow_nonneg hq.le S.card) hu'
  rw [← hu₀,← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold q at *; linarith only [hk,h1]) hC.le

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

/-- A one-sided bound on the exponential moment of a zero-one variable. -/
def mark {U : Type} (P : U → Prop) (u : U) : ℝ := if P u then 1 else 0

theorem rise_exp {a : ℝ} (ha : 0 < a) : Real.exp (a/(1+a)) ≤ 1+a := by
  have hp : 0 < 1+a := by positivity
  have he : (1+a)⁻¹ ≤ Real.exp (-(a/(1+a))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [← one_div]
    field_simp
    linarith
  rw [Real.exp_neg] at he
  exact (inv_le_inv₀ hp (Real.exp_pos _)).mp he

variable {U : Type} [Fintype U]

def freq (μ : U → ℝ) (P : U → Prop) := ∑ u, μ u * mark P u

theorem freq_le (μ : U → ℝ) (hn : ∀ u, 0 ≤ μ u) (ht : ∑ u, μ u = 1) (P : U → Prop) :
    freq μ P ≤ 1 := by
  rw [← ht]; unfold freq
  refine sum_le_sum fun u _ => mul_le_of_le_one_right (hn u) ?_
  unfold mark; split <;> norm_num

theorem tilt_one (μ : U → ℝ) (hn : ∀ u, 0 ≤ μ u) (ht : ∑ u, μ u = 1) (P : U → Prop)
    {a : ℝ} (ha : 0 < a) :
    (∑ u, μ u * Real.exp (a/(1+a) * mark P u - a * freq μ P)) ≤ 1 := by
  have he : (∑ u, μ u * Real.exp (a/(1+a) * mark P u)) ≤ Real.exp (a * freq μ P) := by
    apply le_trans _ (Real.add_one_le_exp _)
    calc
      _ ≤ ∑ u, (a*(μ u * mark P u) + μ u) := by
        refine sum_le_sum fun u _ => ?_
        unfold mark; split
        · rw [mul_one,mul_one]
          linarith only [mul_le_mul_of_nonneg_left (rise_exp ha) (hn u)]
        · simp
      _ = _ := by rw [sum_add_distrib,← mul_sum,ht,freq]
  simp_rw [Real.exp_sub,← mul_div_assoc]
  rw [← sum_div]
  exact (div_le_one (Real.exp_pos _)).mpr he

variable {Y : Type} [Fintype Y]

def trial (μ : U → ℝ) (P : Y → U → Prop) (a : ℝ) (f : Y → U) : ℝ :=
  ∑ y, (a/(1+a) * mark (P y) (f y) - a * freq μ (P y))

theorem tilt_many (μ : U → ℝ) (hn : ∀ u, 0 ≤ μ u) (ht : ∑ u, μ u = 1) (P : Y → U → Prop)
    {a : ℝ} (ha : 0 < a) :
    (∑ f : Y → U, (∏ y, μ (f y)) * Real.exp (trial μ P a f)) ≤ 1 := by
  let g := fun y u => μ u * Real.exp (a/(1+a) * mark (P y) u - a * freq μ (P y))
  simp only [trial,Real.exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum g]
  exact prod_le_one (fun _ _ => sum_nonneg fun u _ => mul_nonneg (hn u) (Real.exp_pos _).le)
    fun y _ => tilt_one μ hn ht (P y) ha

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {Y U T : Type} [Fintype Y] [Fintype U] [Fintype T]

theorem small_trial (μ : U → ℝ) (hn : ∀ u, 0 ≤ μ u) (ht : ∑ u, μ u = 1)
    (P : T → Y → U → Prop) {n : ℕ} (hT : Fintype.card T ≤ 2^n)
    {a : ℝ} (ha : 0 < a) :
    ∃ f : Y → U, ∀ t : T, trial μ (P t) a f ≤ n := by
  let w := fun f : Y → U => ∏ y, μ (f y)
  let z := fun t f => Real.exp (trial μ (P t) a f)
  have hpos : ∀ f, 0 ≤ w f := fun _ => prod_nonneg fun _ _ => hn _
  have hsum : ∑ f, w f = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun (_ : Y) u => μ u)]
    simp [ht]
  have hupper : (∑ f, w f * ∑ t, z t f) ≤ Real.exp n := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply (sum_le_sum (fun t _ => tilt_many μ hn ht (P t) ha)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
    have hT' : (Fintype.card T : ℝ) ≤ 2^n := by exact_mod_cast hT
    apply hT'.trans
    have he := binary_cost n
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)] at he
    exact he
  by_contra! h
  have hlarge (f : Y → U) : Real.exp n < ∑ t, z t f := by
    obtain ⟨t,ht'⟩ := h f
    apply lt_of_lt_of_le (Real.exp_lt_exp.mpr ht')
    exact single_le_sum (f := fun t => z t f) (fun _ _ => (Real.exp_pos _).le) (mem_univ t)
  have hw : ∃ f, 0 < w f := by
    by_contra! hzero
    exact one_pos.not_ge (hsum ▸ (sum_nonpos (s := univ) (fun f _ => hzero f) :
      ∑ f, w f ≤ (0 : ℝ)))
  obtain ⟨f,hf'⟩ := hw
  have hf := mem_univ f
  have hlow : (∑ f, w f * Real.exp n) < ∑ f, w f * ∑ t, z t f :=
    sum_lt_sum (fun f _ => mul_le_mul_of_nonneg_left (hlarge f).le (hpos f))
      ⟨f,hf,mul_lt_mul_of_pos_left (hlarge f) hf'⟩
  rw [← sum_mul,hsum,one_mul] at hlow
  exact hlow.not_ge hupper

/-- All the tests have at most 2a times the sample size in excess of their
expected counts. The number of possible tests may grow exponentially. -/
theorem uniform_choice (μ : U → ℝ) (hn : ∀ u, 0 ≤ μ u) (ht : ∑ u, μ u = 1)
    (P : T → Y → U → Prop) {n : ℕ} (hT : Fintype.card T ≤ 2^n)
    {a : ℝ} (ha : 0 < a) (hsize : (1+a)*n ≤ a^2 * Fintype.card Y) :
    ∃ f : Y → U, ∀ t : T,
      (∑ y, mark (P t y) (f y)) ≤ (∑ y, freq μ (P t y)) + 2*a*Fintype.card Y := by
  obtain ⟨f,hf⟩ := small_trial μ hn ht P hT ha
  refine ⟨f,fun t => ?_⟩
  have he := hf t
  unfold trial at he
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at he
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+a by positivity)
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ (by positivity : (1:ℝ)+a ≠ 0)] at hh
  have hp : (∑ y, freq μ (P t y)) ≤ Fintype.card Y := by
    simpa using sum_le_sum (s := univ) fun y _ => freq_le μ hn ht (P t y)
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh,hsize,mul_le_mul_of_nonneg_left hp (sq_nonneg a)]

theorem wide_enough {a : ℝ} (ha : 0 < a) :
    ∃ B : ℕ, ∀ n m : ℕ, n*B ≤ m → (1+a)*n ≤ a^2*m := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((1+a)/a^2)
  refine ⟨B,fun n m hnm => ?_⟩
  have hB' := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hB
  have hh : (n : ℝ)*B ≤ m := by exact_mod_cast hnm
  linarith only [mul_le_mul_of_nonneg_right hB'.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X]
  {E : A → Y → Prop} {H : SimpleGraph X} {C : Finset ((A × X) ⊕ Y)}

def draws (A : Type) [Fintype A] (μ : X → ℝ) (f : A → X) : ℝ := ∏ i, μ (f i)

omit [Fintype X] in
theorem draws_nonneg {μ : X → ℝ} (hn : ∀ x, 0 ≤ μ x) (f : A → X) :
    0 ≤ draws A μ f := prod_nonneg fun _ _ => hn _

theorem draws_total {μ : X → ℝ} (ht : ∑ x, μ x = 1) :
    (∑ f : A → X, draws A μ f) = 1 := by
  unfold draws
  rw [← Fintype.prod_sum (fun (_ : A) x => μ x)]
  simp [ht]

def pattern (C : Finset ((A × X) ⊕ Y)) : Finset (A × X) :=
  univ.filter fun p => Sum.inl p ∈ C

def miss (E : A → Y → Prop) (S : Finset (A × X)) (y : Y) (f : A → X) : Prop :=
  ∀ a, E a y → (a,f a) ∉ S

theorem miss_product {μ : X → ℝ} (ht : ∑ x, μ x = 1) (E : A → Y → Prop)
    (C : Finset ((A × X) ⊕ Y)) (y : Y) :
    freq (draws A μ) (miss E (pattern C) y) =
      ∏ a ∈ univ.filter (fun a => E a y), (1-∑ x ∈ sector E C y a, μ x) := by
  let v := fun a x => if x ∈ sector E C y a then (0 : ℝ) else μ x
  have hv (f : A → X) :
      draws A μ f * mark (miss E (pattern C) y) f = ∏ a, v a (f a) := by
    by_cases h : miss E (pattern C) y f
    · rw [mark,if_pos h,mul_one]
      apply prod_congr rfl
      intro a _
      have hn : f a ∉ sector E C y a := by
        intro hh
        obtain ⟨he,hc⟩ := (mem_filter.mp hh).2
        exact h a he (mem_filter.mpr ⟨mem_univ _,hc⟩)
      exact (if_neg hn).symm
    · rw [mark,if_neg h,mul_zero]
      unfold miss at h
      push Not at h
      obtain ⟨a,he,ha⟩ := h
      have hx : f a ∈ sector E C y a :=
        mem_filter.mpr ⟨mem_univ _,he,(mem_filter.mp ha).2⟩
      exact (prod_eq_zero (mem_univ a) (show v a (f a) = 0 from if_pos hx)).symm
  unfold freq
  simp_rw [hv]
  rw [← Fintype.prod_sum v,prod_filter]
  refine prod_congr rfl fun a _ => ?_
  by_cases h : E a y
  · rw [if_pos h,eq_sub_iff_add_eq]
    have hs : ∑ x ∈ sector E C y a, μ x = ∑ x, if x ∈ sector E C y a then μ x else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hs, ← sum_add_distrib,← ht]
    exact sum_congr rfl fun x _ => by by_cases he : x ∈ sector E C y a <;> simp [v,he]
  · simp [h,v,sector,ht]

theorem hit_forbidden {f : Y → A → X}
    (h : Quiet (weave E H (fun p => f p.1 p.2)) C)
    (y : Y) (hy : Sum.inr y ∈ C) : miss E (pattern C) y (f y) := by
  intro a he ha
  exact h _ (mem_filter.mp ha).2 _ hy ⟨he,rfl⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
  {E : A → Y → Prop} {H : SimpleGraph X} {s T : ℝ} {r : ℕ}
  {f : Y → A → X} {w : X → ℝ} {C : Finset ((A × X) ⊕ Y)}

def drift (r : ℕ) (T : ℝ) := (1-1/T)^r

theorem priced_row (hT : 1 < T) (hs : 0 < s) (hst : s ≤ T)
    (he : Fixed E r) (hr : 0 < r) (hn : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = s)
    (hi : ∀ S, Quiet H S → (∑ x ∈ S, w x) ≤ 1)
    (hc : Quiet (weave E H (fun p => f p.1 p.2)) C) (y : Y) :
    (∑ v ∈ C, pay E w r y v) ≤ (r : ℝ)*(1+drift r T) +
      r*(mark (miss E (pattern C) y) (f y) -
        freq (draws A (fun x => w x/s)) (miss E (pattern C) y)) := by
  let m := fun a => ∑ x ∈ sector E C y a, w x
  let U := univ.filter fun a => E a y
  have hU : U.card = r := he y
  have heq : (∑ a, m a) = ∑ a ∈ U, m a := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro a _ ha
    have hh : ¬E a y := fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [m,sector,hh]
  have hnorm : ∑ x, w x/s = 1 := by rw [← sum_div,ht,div_self hs.ne']
  have hbound := weighted_miss U m hT hs hst
    (fun _ _ => sum_nonneg fun x _ => hn x)
    (fun a _ => hi _ (hc.sector y a)) (fun a _ => by
      rw [← ht]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x))
    (hU.symm ▸ hr)
  rw [hU,← heq] at hbound
  rw [pay_sum,miss_product hnorm]
  simp_rw [← sum_div]
  change (∑ a, m a) + (if Sum.inr y ∈ C then (r : ℝ) else 0) ≤
    (r : ℝ)*(1+(1-1/T)^r) + r*(mark (miss E (pattern C) y) (f y) -
    ∏ a ∈ U, (1-m a/s))
  have hsel : (if Sum.inr y ∈ C then (r : ℝ) else 0) ≤
      r * mark (miss E (pattern C) y) (f y) := by
    unfold mark
    split
    · rename_i hp
      rw [if_pos (hit_forbidden hc _ hp),mul_one]
    · split <;> positivity
  linarith only [hbound,hsel]

theorem priced_total (hT : 1 < T) (hs : 0 < s) (hst : s ≤ T)
    (he : Fixed E r) (hr : 0 < r) (hn : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = s)
    (hi : ∀ S, Quiet H S → (∑ x ∈ S, w x) ≤ 1)
    {a : ℝ}
    (hgood : ∀ S, (∑ y, mark (miss E S y) (f y)) ≤
      (∑ y, freq (draws A (fun x => w x/s)) (miss E S y)) + 2*a*Fintype.card Y)
    (hc : Quiet (weave E H (fun p => f p.1 p.2)) C) :
    (∑ v ∈ C, raw E w r v) ≤ (Fintype.card Y : ℝ)*r*(1+drift r T + 2*a) := by
  unfold raw
  rw [sum_comm]
  apply (sum_le_sum (s := univ) fun y _ => priced_row hT hs hst he hr hn ht hi hc y).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_sub_distrib]
  linarith only [mul_le_mul_of_nonneg_left (hgood (pattern C)) (Nat.cast_nonneg (α := ℝ) r)]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

theorem drift_nonneg {T : ℝ} (hT : 1 < T) (r : ℕ) : 0 ≤ drift r T :=
  pow_nonneg (sub_nonneg.mpr ((div_le_one (lt_trans zero_lt_one hT)).mpr hT.le)) r

/-- Fix the error tolerance a and a single score increment e that work
for every intermediate score through T. -/
theorem tune {T : ℝ} {r : ℕ} (hT : 1 < T) (h : T * drift r T < 1) :
    ∃ a e : ℝ, 0 < a ∧ 0 < e ∧
      ∀ s : ℝ, s ≤ T → (s+e)*(1+drift r T + 2*a) ≤ s+1 := by
  have ht : 0 < T := lt_trans zero_lt_one hT
  let a := (1-T*drift r T)/(4*T)
  have ha : 0 < a := div_pos (sub_pos.mpr h) (by positivity)
  let c := drift r T + 2*a
  have hc : 0 < c := add_pos_of_nonneg_of_pos (drift_nonneg hT r) (by positivity)
  have hsmall : T*c < 1 := by
    have he : a * (4*T) = 1-T*drift r T := div_mul_cancel₀ _ (by positivity)
    unfold c
    linarith only [h,he]
  let e := (1-T*c)/(1+c)
  have he : 0 < e := div_pos (sub_pos.mpr hsmall) (by positivity)
  refine ⟨a,e,ha,he,fun s hs => ?_⟩
  have hrem : e * (1+c) = 1-T*c := div_mul_cancel₀ _ (by positivity)
  rw [add_assoc]
  change (s+e)*(1+c) ≤ s+1
  linarith only [hrem, mul_le_mul_of_nonneg_right hs hc.le]

theorem rescale {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    {s M a e : ℝ} (hM : 0 < M) (hs : 0 < s) (he : 0 < e) (hk : (s+e)*a ≤ s+1)
    (hn : ∀ v, 0 ≤ w v) (ht : ∑ v, w v = M*(s+1))
    (hc : ∀ C, Quiet G C → (∑ v ∈ C, w v) ≤ M*a) :
    Score G (s+e) := by
  have hd : 0 < M*(s+1) := by positivity
  refine ⟨fun v => w v * (s+e)/(M*(s+1)),fun v => by have := hn v; positivity,?_,?_⟩
  · rw [← sum_div, ← sum_mul,ht, mul_comm, mul_div_cancel_right₀ _ hd.ne']
  · intro C hC
    rw [← sum_div, ← sum_mul,div_le_iff₀ hd,one_mul]
    apply (mul_le_mul_of_nonneg_right (hc C hC) (by positivity : 0 ≤ s+e)).trans
    linarith only [mul_le_mul_of_nonneg_left hk hM.le]

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
  {E : A → Y → Prop} {H : SimpleGraph X} {s T a e : ℝ} {r : ℕ}

theorem fixed_raise (hT : 1 < T) (hs : 0 < s) (hst : s ≤ T)
    (hr : 0 < r) (ha : 0 < a) (he : 0 < e)
    (hk : (s+e)*(1+drift r T + 2*a) ≤ s+1) (hM : 0 < Fintype.card Y)
    (hw : (1+a)*(Fintype.card A * Fintype.card X : ℕ) ≤ a^2 * Fintype.card Y)
    (hE : Fixed E r) (h : Score H s) :
    ∃ f : Y × A → X, Score (weave E H f) (s+e) := by
  obtain ⟨w,hn,ht,hi⟩ := h
  let μ := fun x => w x / s
  have hμ : ∀ x, 0 ≤ μ x := fun x => div_nonneg (hn x) hs.le
  have hμ' : ∑ x, μ x = 1 := by unfold μ; rw [← sum_div,ht,div_self hs.ne']
  have hcount : Fintype.card (Finset (A × X)) ≤ 2 ^ (Fintype.card A * Fintype.card X) := by
    rw [Fintype.card_finset,Fintype.card_prod]
  obtain ⟨f,hf⟩ := uniform_choice (draws A μ) (draws_nonneg hμ) (draws_total hμ')
    (miss E) hcount ha hw
  refine ⟨fun p => f p.1 p.2,rescale (M := (Fintype.card Y : ℝ)*r)
    (by positivity) hs he hk (raw_nonneg hn r) (raw_total hE ht) ?_⟩
  exact fun _ hc => priced_total hT hs hst hE hr hn ht hi hf hc

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {T s a e : ℝ} {r : ℕ} {c : ℚ}

/-- Use the same right degree in every round. The size ratio is chosen
only after fixing the number of vertices in the previous graph. -/
theorem fixed_step (hT : 1 < T) (hs : 0 < s) (hst : s ≤ T)
    (hr : 0 < r) (ha : 0 < a) (he : 0 < e)
    (hk : (s+e)*(1+drift r T + 2*a) ≤ s+1) (hc : 0 ≤ c) (h : Rich s c r) :
    Rich (s+e) (charge c (cost r)) r := by
  intro g L τ ht
  have hb := (cost_pos r).le
  obtain ⟨t,u,δ,h₁,h₂,h₃,h₄⟩ := tolerances hc hb ht
  obtain ⟨N,hN⟩ := need 1 δ h₃
  obtain ⟨X,iX,H,hw,hg,hthin,hD⟩ := h (g+N) L t h₁
  obtain ⟨B,hB⟩ := wide_enough ha
  obtain ⟨A,Y,iA,iY,E,hM,hsmall,hreg,hg',hnet⟩ :=
    get_network r ((Fintype.card X+1)*L) g (Fintype.card X*B) h₂
  rw [← Nat.mul_assoc] at hsmall
  obtain ⟨f,hf⟩ := fixed_raise hT hs hst hr ha he hk hM (hB _ _ hsmall) hreg hw
  have hg₀ : Short H g := fun W hn hn' => hg W hn (by omega)
  exact ⟨(A × X) ⊕ Y,inferInstance,weave E H f,hf,short_weave hg₀ hg' f,
    thin_weave hg hthin hnet hc hb h₃.le h₁.le h₂.le (hN (g+N) (by omega)) h₄ f,
    hD.weave hreg le_rfl f⟩

theorem first_rich (hr : 2 ≤ r) : Rich 1 1 r := by
  intro g L τ ht
  obtain ⟨V,iV,H,h0,h1,h2,h3⟩ := rich_start g L τ ht
  refine ⟨V,iV,H,h0,h1,h2,?_⟩
  intro W hw
  obtain ⟨x,hx,hd⟩ := h3 W hw
  exact ⟨x,hx,hd.trans hr⟩

theorem fixed_iterate (hT : 1 < T) (hr : 2 ≤ r) (ha : 0 < a) (he : 0 < e)
    (hk : ∀ s : ℝ, s ≤ T → (s+e)*(1+drift r T + 2*a) ≤ s+1) (n : ℕ) :
    ∃ (s : ℝ) (c : ℚ), 0 < c ∧ 0 < s ∧ Rich s c r ∧ (T < s ∨ s = 1+n*e) := by
  induction n with
  | zero => exact ⟨1,1,one_pos,one_pos,first_rich hr,Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨s,c,hc,hs,h,h'⟩ := ih
    rcases lt_or_ge T s with ht|ht
    · exact ⟨_,_,hc,hs,h,Or.inl ht⟩
    have hx := h'.resolve_left ht.not_gt
    exact ⟨s+e,_,charge_positive hc.le (cost_pos r).le,add_pos hs he,
      fixed_step hT hs ht (by omega) ha he (hk s ht) hc.le h,Or.inr (by rw [hx]; push_cast; ring)⟩

theorem fixed_rich (hT : 1 < T) (hr : 2 ≤ r) (hd : T * drift r T < 1) :
    ∃ (s : ℝ) (c : ℚ), 0 < c ∧ T < s ∧ Rich s c r := by
  obtain ⟨a,e,ha,he,hk⟩ := tune hT hd
  obtain ⟨n,hn⟩ := exists_nat_gt (T/e)
  obtain ⟨s,c,hc,_,h,hh⟩ := fixed_iterate hT hr ha he hk n
  refine ⟨s,c,hc,?_,h⟩
  rcases hh with hh|hh
  · exact hh
  · linarith only [hh,(div_lt_iff₀ he).mp hn]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {T : ℝ} {r : ℕ} {V : Type} {G : SimpleGraph V} {τ : ℚ}

/-- A strict fractional lower bound, certified by a single real number
independently of the fractional coloring. -/
def Above (G : SimpleGraph V) (T : ℝ) := ∃ s : ℝ, T < s ∧ Fractional G s

theorem Above.ordinary {N : ℕ} (h : Above G T) (hn : (N : ℝ) ≤ T) :
    ((N+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨s,hs,hf⟩ := h
  rw [le_chromaticNumber_iff_coloring]
  intro m C
  have hi : ∀ j, G.IsIndepSet {v | C v = j} :=
    fun _ _ hx _ hy _ he => C.valid he (Eq.trans hx (Eq.symm hy))
  have h' := hf (Fin m) (fun j => {v | C v = j}) (fun _ => 1) hi
    (fun _ => zero_le_one) (fun v => by simp; exact ⟨C v,by simp⟩)
  simp at h'
  have hh : (N : ℝ) < m := hn.trans_lt (hs.trans_le h')
  exact Nat.succ_le_of_lt (by exact_mod_cast hh)

theorem bounded_abundant (hT : 1 < T) (hr : 2 ≤ r) (hd : T * drift r T < 1)
    (g L b : ℕ) (ht : 0 < τ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Above G T ∧ Short G g ∧ LowDegree G r ∧ Sparse G L b τ := by
  obtain ⟨s,c,hc,hs,h⟩ := fixed_rich hT hr hd
  obtain ⟨K,hK⟩ := need (c*b+1+τ) (τ/2) (by positivity)
  obtain ⟨U,iU,H,hw,hshort,hthin,hdeg⟩ := h (g+K) L (τ/2) (by positivity)
  let e := (Fintype.equivFin U).symm
  have hg := hshort.pull e.toEmbedding
  refine ⟨Fintype.card U,H.comap e,⟨s,hs,hw.fractional.pull e⟩,?_,hdeg.pull e.toEmbedding,?_⟩
  · exact fun W hw hn => hg W hw (by omega)
  · exact (hthin.pull e.toEmbedding).sparse hg ht hc.le (hK (g+K) (by omega))

/-- A sufficient explicit bound using the natural logarithm. -/
theorem log_suffices (hT : 1 < T) (hr : 2 ≤ r) (h : T * Real.log T ≤ r) :
    T * drift r T < 1 := by
  have ht : 0 < T := lt_trans zero_lt_one hT
  have hq : 0 < 1-1/T := sub_pos.mpr ((div_lt_one ht).mpr hT)
  have hx : 1-1/T < Real.exp (-(1/T)) := by
    have ho := Real.add_one_lt_exp (by exact neg_ne_zero.mpr (one_div_ne_zero ht.ne') :
      -(1/T) ≠ 0)
    linarith only [ho]
  have hp : drift r T < Real.exp (-Real.log T) := by
    unfold drift
    apply lt_of_lt_of_le (pow_lt_pow_left₀ hx hq.le (show r ≠ 0 by omega))
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    rw [mul_neg,← mul_div_assoc,mul_one]
    exact neg_le_neg ((le_div_iff₀ ht).mpr (by rwa [mul_comm]))
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hp ht)
  rw [Real.exp_neg, Real.exp_log ht,mul_inv_cancel₀ ht.ne']

theorem hundred : (100 : ℝ)*drift 459 100 < 1 := by
  unfold drift
  norm_num
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast (show (100 : ℕ)*99^459 < 100^459 from by decide +kernel)

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G F : SimpleGraph V} {W : Finset V} {L b : ℕ} {τ : ℚ}

theorem edges_le (h : F ≤ G) (S : Finset V) :
    inducedEdgeCount F S ≤ inducedEdgeCount G S := by
  have hh := sum_le_sum (s := S) fun x _ => dn_mono (Subset.rfl : S ⊆ S) h x
  rw [dn_sum,dn_sum] at hh
  omega

theorem erase_vertex (G : SimpleGraph V) {v : V} (hv : v ∈ W) :
    inducedEdgeCount G W = dn G W v + inducedEdgeCount G (W.erase v) := by
  have he : dn G W v = dn G (W.erase v) v := by
    rw [dn_eq_sum,dn_eq_sum,← add_sum_erase _ _ hv]
    simp
  have h := dn_sum G W
  rw [← add_sum_erase _ _ hv,dn_pair G (W.erase v) W,← add_sum_erase _ _ hv,
    dn_sum] at h
  omega

/-- If a sparse set has a low-degree vertex in a chosen subgraph, peel it.
Only the final core needs the induced edge estimate. -/
theorem Sparse.all_edges (h : Sparse G L b τ) (ht : 0 ≤ τ) (hf : F ≤ G) :
    ∀ W : Finset V, W.Nonempty → Bounded F W L →
      (inducedEdgeCount F W : ℚ) ≤ (1+τ)*((W.card : ℚ)-1) := by
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro hw hl
    by_cases he : ∃ v ∈ W, dn F W v ≤ 1
    · obtain ⟨v,hv,hd⟩ := he
      rw [erase_vertex F hv, ← card_erase_add_one hv]
      by_cases hh : (W.erase v).Nonempty
      · have hi := ih _ (erase_ssubset hv) hh
          (fun x hx => (dn_mono (erase_subset v W) (le_refl F) x).trans
            (hl _ (mem_of_mem_erase hx)))
        push_cast
        linarith only [hi,ht,show (dn F W v : ℚ) ≤ 1 by exact_mod_cast hd]
      · have hem := not_nonempty_iff_eq_empty.mp hh
        have hh' : dn F W v = 0 := by
          rw [dn_eq_sum,← add_sum_erase _ _ hv,hem]
          simp
        have hz : inducedEdgeCount F ∅ = 0 := by
          have hzero := dn_sum F ∅
          simpa using hzero.symm
        rw [hh',hem,hz]
        simp
    · have hh : bad F W (fun _ => True) = 0 := by
        rw [bad_sum]
        refine sum_eq_zero fun x hx => if_neg ?_
        exact fun h => he ⟨x,hx,h.2⟩
      have hi : (inducedEdgeCount F W : ℚ) ≤ inducedEdgeCount G W := by
        exact_mod_cast edges_le hf W
      exact hi.trans (h W hw F hf hl (hh.le.trans (Nat.zero_le _)))

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

/-- Few chords and bounded densities, now with prescribed degeneracy.
For each fixed r, any T>1 with T(1−1/T)^r<1 is attainable strictly. -/
theorem fixed_chords {T : ℝ} {r : ℕ} (hT : 1 < T) (hr : 2 ≤ r)
    (hd : T * (1-1/T)^r < 1) (g p R L b : ℕ) {τ : ℚ} (ht : 0 < τ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Above G T ∧ LowDegree G r ∧ Uneven G R ∧ Sparse G L b τ ∧
      (∀ F ≤ G, ∀ W : Finset (Fin n), W.Nonempty → Bounded F W L →
        (inducedEdgeCount F W : ℚ) ≤ (1+τ)*((W.card : ℚ)-1)) ∧
      (∀ v, ∀ w : G.Walk v v, w.IsCycle → g < w.length ∧
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ)+1 ≤ τ*((w.length : ℚ)-1)) ∧
      (∀ u v, ∀ w : G.Walk u v, w.IsPath →
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) ≤ τ*w.length) ∧
      (∀ m ≤ p, ∀ (u v : Fin m → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) → (inducedEdgeCount G (path_vertices P) : ℚ) ≤
          (1+τ)*(((path_vertices P).card - 1 : ℕ) : ℚ)) := by
  let K := L+2*p+2+R*r
  obtain ⟨n,G,hf,hg,hD,hs⟩ := bounded_abundant hT hr hd g K (b+2*p+2)
    (lt_min ht (show (0 : ℚ) < 1/2 by norm_num))
  have he := hs.wider (min_le_left _ _)
  have ha : Sparse G L b τ := he.lower (by unfold K; omega) (by omega)
  have hK : 2 ≤ K := by unfold K; omega
  refine ⟨n,G,hf,hD,hs.uneven hD (by unfold K; omega) (min_le_right _ _),ha,
    fun _ h => ha.all_edges ht.le h,?_,?_,?_⟩
  · exact fun _ _ h => ⟨hg.girth h,he.cycle hK h⟩
  · exact fun _ _ _ h => he.path hK (by omega) h
  · exact fun _ hm _ _ _ hp => he.paths (by unfold K; omega) (by omega) hp

end Light
