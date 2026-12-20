import FewChords
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

-- SPDX-License-Identifier: Apache-2.0
/-!
# Arbitrarily large fractional chromatic number with few chords on paths and cycles

Tanmay Patil with OpenAI Codex, 20 December 2026. See NOTE.md for attribution.
The main theorem Light.few_chords gives simultaneous statements for one
finite graph. Light.abundant gives the bounded-degree witness formulation.

Choose a single endpoint for each incidence in a sparse bipartite graph,
after replacing every left vertex by a copy of the preceding graph. One
aggregate test per subset of vertices raises the fractional lower bound.
All choices of the endpoints have the required sparsity. Each occupied
small copy saves one edge and, unless it contains a defect, uses at least
two incidences. This pays for the projection to the bipartite graph.
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A Y X : Type}

def net (E : A → Y → Prop) : SimpleGraph (A ⊕ Y) where
  Adj u v := match u,v with
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
    | .inl a, .inr y => E a y
    | .inr y, .inl a => E a y
  symm := ⟨by rintro (_|_) (_|_) h <;> exact h⟩
  loopless := ⟨by rintro (_|_) h <;> exact h⟩

def Fixed [Fintype A] (E : A → Y → Prop) (r : ℕ) : Prop :=
  ∀ y, #(univ.filter fun a => E a y) = r

/-- Replace each left vertex a with a copy of H. Each right vertex
chooses one endpoint in each adjacent copy, specified by f. -/
def weave (E : A → Y → Prop) (H : SimpleGraph X) (f : Y × A → X) :
    SimpleGraph ((A × X) ⊕ Y) where
  Adj u v := match u,v with
    | .inl p, .inl q => p.1 = q.1 ∧ H.Adj p.2 q.2
    | .inr _, .inr _ => False
    | .inl p, .inr y => E p.1 y ∧ p.2 = f (y,p.1)
    | .inr y, .inl p => E p.1 y ∧ p.2 = f (y,p.1)
  symm := ⟨by
    rintro (p|y) (q|z) h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (p|y) h
    · exact H.loopless.irrefl _ h.2
    · exact h⟩

def Quiet {V : Type} (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, ¬G.Adj u v

/-- Dual lower bound for the fractional chromatic number. -/
def Score {V : Type} [Fintype V] (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v, w v = s ∧
    ∀ W, Quiet G W → (∑ v ∈ W, w v) ≤ 1

variable {E : A → Y → Prop} {H : SimpleGraph X} {f : Y × A → X}
  {C : Finset ((A × X) ⊕ Y)}

def sector [Fintype X] (E : A → Y → Prop) (C : Finset ((A × X) ⊕ Y)) (y : Y) (a : A) :
    Finset X := univ.filter fun x => E a y ∧ Sum.inl (a,x) ∈ C

def forbidden [Fintype X] (E : A → Y → Prop) (C : Finset ((A × X) ⊕ Y)) (p : Y × A) :
    Finset X := if Sum.inr p.1 ∈ C then sector E C p.1 p.2 else ∅

theorem Quiet.misses [Fintype X] (h : Quiet (weave E H f) C) :
    ∀ i, f i ∉ forbidden E C i := by
  rintro ⟨y,a⟩ hi
  by_cases hy : Sum.inr y ∈ C
  · have hx : f (y,a) ∈ sector E C y a := by simpa [forbidden,hy] using hi
    obtain ⟨he,hc⟩ := (mem_filter.mp hx).2
    exact h _ hc _ hy ⟨he,rfl⟩
  · simp [forbidden,hy] at hi

theorem Quiet.sector [Fintype X] (h : Quiet (weave E H f) C) (y : Y) (a : A) :
    Quiet H (Light.sector E C y a) := by
  intro x hx z hz e
  exact h _ (mem_filter.mp hx).2.2 _ (mem_filter.mp hz).2.2 ⟨rfl,e⟩

theorem over_subset {V : Type} [Fintype V] {R : Type} [AddCommMonoid R]
    (C : Finset V) (w : V → R) :
    ∑ x ∈ C, w x = ∑ x, if x ∈ C then w x else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {I X T : Type} [Fintype I] [Fintype X] [Fintype T]

/-- The mass of hitting none of the forbidden sets, sampled independently
with replacement, is bounded by exp of minus their total mass. -/
theorem miss_bound (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (B : I → Finset X) :
    (∑ f : I → X, ∏ i, if f i ∈ B i then 0 else μ (f i)) ≤
      Real.exp (-(∑ i, ∑ x ∈ B i, μ x)) := by
  rw [← Fintype.prod_sum (fun i x => if x ∈ B i then 0 else μ x),
    ← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod (fun i _ => sum_nonneg fun x _ => ?_) (fun i _ => ?_)
  · split
    · exact le_rfl
    · exact hμ _
  · have he : (∑ x, if x ∈ B i then 0 else μ x) + (∑ x ∈ B i, μ x) = 1 := by
      have hsum : (∑ x ∈ B i, μ x) = ∑ x, if x ∈ B i then μ x else 0 := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      rw [hsum, ← sum_add_distrib,← hs]
      exact sum_congr rfl fun x _ => by by_cases h : x ∈ B i <;> simp [h]
    linarith only [he,Real.add_one_le_exp (-(∑ x ∈ B i, μ x))]

theorem binary_cost (n : ℕ) : (2 : ℝ)^n * Real.exp (-(n : ℝ)) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_one (Real.exp_pos _)).mpr
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he n
  rwa [← Real.exp_nat_mul, mul_one] at hh

/-- With at most 2^n tests one choice keeps every missed test's total
designated mass at most n. Coordinates need not have disjoint value sets. -/
theorem choose_ports [Nonempty T] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (B : T → I → Finset X) (n : ℕ) (ht : Fintype.card T ≤ 2^n) :
    ∃ f : I → X, ∀ t, (∀ i, f i ∉ B t i) → (∑ i, ∑ x ∈ B t i, μ x) ≤ n := by
  let a (t : T) := ∑ i, ∑ x ∈ B t i, μ x
  let w (f : I → X) := ∏ i, μ (f i)
  let b (t : T) (f : I → X) :=
    if (n : ℝ) < a t then ∏ i, if f i ∈ B t i then 0 else μ (f i) else 0
  have hw : ∑ f, w f = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun (_ : I) x => μ x)]
    simp [hs]
  have hn : ∀ t f, 0 ≤ b t f := by
    intro t f
    unfold b
    split
    · exact prod_nonneg fun _ _ => by split <;> first | exact hμ _ | exact le_rfl
    · exact le_rfl
  have hsmall : ∀ t : T, ∑ f, b t f < Real.exp (-(n : ℝ)) := by
    intro t
    by_cases h : (n : ℝ) < a t
    · simp only [b,if_pos h]
      exact (miss_bound μ hμ hs (B t)).trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg h))
    · simp only [b, if_neg h, sum_const_zero]
      exact Real.exp_pos _
  by_contra! he
  have hcover : ∀ f, w f ≤ ∑ t, b t f := by
    intro f
    obtain ⟨t,hmiss,hbig⟩ := he f
    have hg : (n : ℝ) < a t := hbig
    have hed : w f = b t f := by
      simp only [b,if_pos hg,w]
      exact prod_congr rfl fun i _ => (if_neg (hmiss i)).symm
    rw [hed]
    exact single_le_sum (fun t _ => hn t f) (mem_univ t)
  have hcov := sum_le_sum (s := univ) (fun f _ => hcover f)
  rw [hw,sum_comm] at hcov
  have he' := hcov.trans_lt (sum_lt_sum_of_nonempty univ_nonempty fun t _ => hsmall t)
  rw [sum_const,card_univ,nsmul_eq_mul] at he'
  have hnat : (Fintype.card T : ℝ) ≤ 2^n := by exact_mod_cast ht
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hnat
    (Real.exp_pos _).le).trans (binary_cost n))) he'

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
  {E : A → Y → Prop} {H : SimpleGraph X} {f : Y × A → X}
  {s : ℝ} {r : ℕ} {w : X → ℝ} {C : Finset ((A × X) ⊕ Y)}

def pay (E : A → Y → Prop) (w : X → ℝ) (r : ℕ) (y : Y) : (A × X) ⊕ Y → ℝ
  | .inl p => if E p.1 y then w p.2 else 0
  | .inr z => if z = y then r else 0

def raw (E : A → Y → Prop) (w : X → ℝ) (r : ℕ) (v : (A × X) ⊕ Y) : ℝ :=
  ∑ y, pay E w r y v

omit [Fintype A] [Fintype X] in
theorem raw_nonneg (hw : ∀ x, 0 ≤ w x) (r : ℕ) (v : (A × X) ⊕ Y) : 0 ≤ raw E w r v := by
  refine sum_nonneg fun y _ => ?_
  cases v <;> simp only [pay] <;> split <;> first | exact hw _ | positivity

theorem pay_sum (E : A → Y → Prop) (C : Finset ((A × X) ⊕ Y)) (w : X → ℝ)
    (r : ℕ) (y : Y) :
    (∑ v ∈ C, pay E w r y v) =
      (∑ a, ∑ x ∈ sector E C y a, w x) + if Sum.inr y ∈ C then (r : ℝ) else 0 := by
  rw [over_subset, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [sector,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : Sum.inl (a,x) ∈ C <;> simp [pay,h]
  · rw [sum_eq_single y]
    · simp [pay]
    · intro z _ hz
      simp [pay,hz]
    · simp

omit [Fintype Y] in
theorem Fixed.sum_const (he : Fixed E r) (y : Y) (a : ℝ) :
    (∑ i, if E i y then a else 0) = r*a := by
  rw [← sum_filter,Finset.sum_const,he y,nsmul_eq_mul]

theorem raw_total (he : Fixed E r) (hs : ∑ x, w x = s) :
    (∑ v, raw E w r v) = Fintype.card Y * (r : ℝ) * (s+1) := by
  unfold raw
  rw [sum_comm]
  have hy : ∀ y, (∑ v, pay E w r y v) = (r : ℝ)*s + r := by
    intro y
    rw [pay_sum, if_pos (mem_univ _), ← he.sum_const y s]
    refine congrArg (· + (r : ℝ)) (sum_congr rfl fun a _ => ?_)
    by_cases ha : E a y <;> simp [sector,ha,hs]
  simp_rw [hy]
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

omit [Fintype Y] in
theorem sector_limit (he : Fixed E r) (h : Quiet (weave E H f) C)
    (hw : ∀ S, Quiet H S → (∑ x ∈ S, w x) ≤ 1) (y : Y) :
    (∑ a, ∑ x ∈ sector E C y a, w x) ≤ r := by
  calc
    _ ≤ ∑ a, if E a y then (1 : ℝ) else 0 := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : E a y
      · rw [if_pos ha]
        exact hw _ (h.sector y a)
      · simp [sector,ha]
    _ = _ := by rw [he.sum_const,mul_one]

theorem raw_bound (he : Fixed E r) (h : Quiet (weave E H f) C)
    (hw : ∀ S, Quiet H S → (∑ x ∈ S, w x) ≤ 1) :
    (∑ v ∈ C, raw E w r v) ≤ Fintype.card Y * (r : ℝ) +
      ∑ p, ∑ x ∈ forbidden E C p, w x := by
  unfold raw
  rw [sum_comm,Fintype.sum_prod_type]
  have hc : Fintype.card Y * (r : ℝ) = ∑ _y : Y, (r : ℝ) := by simp
  rw [hc, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [pay_sum]
  by_cases hy : Sum.inr y ∈ C
  · simp [forbidden,hy,add_comm]
  · simpa [forbidden,hy] using sector_limit he h hw y

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
  {E : A → Y → Prop} {H : SimpleGraph X} {s : ℝ} {r : ℕ}

theorem small_total (h : Fintype.card A * Fintype.card X ≤ Fintype.card Y) :
    Fintype.card (Finset ((A × X) ⊕ Y)) ≤ 2^(2*Fintype.card Y) := by
  rw [Fintype.card_finset,Fintype.card_sum,Fintype.card_prod]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_score {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    {M : ℝ} (hM : 0 < M) (hs : 0 < s) (hr : 4*s^2+2*s ≤ r)
    (hn : ∀ v, 0 ≤ w v) (ht : ∑ v, w v = M*r*(s+1))
    (hc : ∀ C, Quiet G C → (∑ v ∈ C, w v) ≤ M*(r+2*s)) :
    Score G (s+1/2) := by
  have hp : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr
  have hd : 0 < M*r*(s+1) := by positivity
  refine ⟨fun v => w v * (s+1/2)/(M*r*(s+1)),fun v => by have := hn v; positivity,?_,?_⟩
  · rw [← sum_div, ← sum_mul,ht, mul_comm, mul_div_cancel_right₀ _ hd.ne']
  · intro C hC
    rw [← sum_div, ← sum_mul,div_le_iff₀ hd,one_mul]
    apply (mul_le_mul_of_nonneg_right (hc C hC) (by positivity : 0 ≤ s+1/2)).trans
    linarith only [mul_le_mul_of_nonneg_left hr hM.le]

theorem raise_score (he : Fixed E r) (hM : 0 < Fintype.card Y)
    (hsmall : Fintype.card A * Fintype.card X ≤ Fintype.card Y) (hs : 0 < s)
    (hr : 4*s^2+2*s ≤ r) (h : Score H s) :
    ∃ f : Y × A → X, Score (weave E H f) (s+1/2) := by
  obtain ⟨w,hw,hw',hi⟩ := h
  let μ := fun x => w x / s
  have hμ : ∀ x, 0 ≤ μ x := fun x => div_nonneg (hw x) hs.le
  have hμ' : ∑ x, μ x = 1 := by unfold μ; rw [← sum_div,hw',div_self hs.ne']
  obtain ⟨f,hf⟩ := choose_ports μ hμ hμ' (forbidden (X := X) E) _
    (small_total hsmall)
  refine ⟨f,scale_score (M := Fintype.card Y) (by positivity) hs hr
    (raw_nonneg hw r) (raw_total he hw') ?_⟩
  intro C hC
  apply (raw_bound he hC hi).trans
  have hu := hf C hC.misses
  unfold μ at hu
  simp_rw [← sum_div] at hu
  rw [Fintype.sum_prod_type] at hu
  push_cast at hu
  have hmass := (div_le_iff₀ hs).mp hu
  rw [Fintype.sum_prod_type]
  linarith only [hmass]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {r : ℕ}

namespace Board

variable (H : Board r)

def A : Finset H.V := univ \ H.B

theorem not_right (a : H.A) : a.val ∉ H.B := (mem_sdiff.mp a.property).2

def merge : H.A ⊕ H.B ↪ H.V where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (a|y) (b|z) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact absurd ((show a.val = z.val from he) ▸ z.property) (H.not_right a)
    · exact absurd ((show b.val = y.val from he.symm) ▸ y.property) (H.not_right b)
    · exact congrArg Sum.inr (Subtype.ext he)

def wiring (a : H.A) (y : H.B) : Prop := H.G.Adj a.val y.val

theorem as_net : net H.wiring = H.G.comap H.merge := by
  ext (a|y) (b|z)
  · refine ⟨fun he => False.elim he,fun he => ?_⟩
    exact H.not_right a ((H.parts (show H.G.Adj a.val b.val from he)).mpr (H.not_right b))
  · exact Iff.rfl
  · exact H.G.adj_comm b.val y.val
  · refine ⟨fun he => False.elim he,fun he => ?_⟩
    exact (H.parts (show H.G.Adj y.val z.val from he)).mp y.property z.property

theorem fixed : Fixed H.wiring r := by
  intro y
  have h : (univ : Finset H.A).map (Function.Embedding.subtype _) = univ \ H.B :=
    show _ = H.A by ext; simp
  have he := H.reg y.val y.property
  rw [H.parts.right _ y.property,← h,dn_eq_sum,sum_map] at he
  have hj : ∀ a : H.A, H.G.Adj y.val a.val ↔ H.wiring a y :=
    fun a => H.G.adj_comm _ _
  have ha : ∑ a : H.A, (if H.wiring a y then (1 : ℕ) else 0) = r := by
    simpa only [Function.Embedding.coe_subtype,hj] using he
  simpa using ha

end Board

theorem get_network (r L g X : ℕ) {τ : ℚ} (ht : 0 < τ) :
    ∃ (A Y : Type) (_ : Fintype A) (_ : Fintype Y) (E : A → Y → Prop),
      0 < Fintype.card Y ∧ Fintype.card A * X ≤ Fintype.card Y ∧ Fixed E r ∧
      Short (net E) g ∧ Thin (net E) L τ (cost r) := by
  obtain ⟨N,h⟩ := high_girth_boards r L (X+1) g (by omega) ht
  obtain ⟨H,hc,hl,hg,ht'⟩ := h (N+1) (by omega)
  have hright : Fintype.card H.B = N+1 := (Fintype.card_coe _).trans hc
  have hleft : Fintype.card H.A = H.left := Fintype.card_coe _
  refine ⟨H.A,H.B,inferInstance,inferInstance,H.wiring,by omega,?_,H.fixed,?_,?_⟩
  · rw [hright,hleft]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hl
  · rw [H.as_net]
    exact hg.pull _
  · rw [H.as_net]
    exact ht'.pull _

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X] {E : A → Y → Prop}
  {H : SimpleGraph X} {f : Y × A → X} {F : SimpleGraph ((A × X) ⊕ Y)}

def layer (S : Finset (A × X)) (a : A) : Finset X :=
  univ.filter fun x => (a,x) ∈ S

omit [Fintype A] in
theorem mem_layer {S : Finset (A × X)} {a : A} {x : X} :
    x ∈ layer S a ↔ (a,x) ∈ S := by simp [layer]

def active (S : Finset (A × X)) : Finset A :=
  univ.filter fun a => (layer S a).Nonempty

theorem mem_active {S : Finset (A × X)} {a : A} :
    a ∈ active S ↔ (layer S a).Nonempty := by simp [active]

theorem active_of_mem {S : Finset (A × X)} {a : A} {x : X} (h : (a,x) ∈ S) :
    a ∈ active S := mem_active.mpr ⟨_,mem_layer.mpr h⟩

theorem sum_layers (S : Finset (A × X)) {R : Type} [AddCommMonoid R] (w : A × X → R) :
    ∑ p ∈ S, w p = ∑ a ∈ active S, ∑ x ∈ layer S a, w (a,x) := by
  rw [over_subset, Fintype.sum_prod_type]
  symm
  refine (sum_subset (subset_univ (active S)) ?_).trans ?_
  · intro a _ ha
    rw [mem_active, not_nonempty_iff_eq_empty] at ha
    simp [ha]
  · refine sum_congr rfl fun a _ => ?_
    rw [layer,sum_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem card_layers (S : Finset (A × X)) :
    S.card = ∑ a ∈ active S, (layer S a).card := by
  simpa using sum_layers S (fun _ => 1 : A × X → ℕ)

theorem card_active (S : Finset (A × X)) : (active S).card ≤ S.card := by
  rw [card_layers]
  simpa using (sum_le_sum (s := active S) fun a ha =>
    (show 1 ≤ (layer S a).card from card_pos.mpr (mem_active.mp ha)))

def fiber (F : SimpleGraph ((A × X) ⊕ Y)) (a : A) : SimpleGraph X :=
  F.comap (fun x => Sum.inl (a,x))

omit [Fintype A] [Fintype X] in
theorem fiber_le (h : F ≤ weave E H f) (a : A) : fiber F a ≤ H :=
  fun {_ _} e => (h e).2

theorem dn_fiber (h : F ≤ weave E H f) (S : Finset (A × X)) (a : A) (x : X) :
    dn (F.comap Sum.inl) S (a,x) = dn (fiber F a) (layer S a) x := by
  rw [dn_eq_sum, sum_layers, dn_eq_sum]
  by_cases ha : a ∈ active S
  · rw [sum_eq_single_of_mem a ha]
    · rfl
    · intro b _ hba
      refine sum_eq_zero fun z _ => if_neg fun e => ?_
      exact hba (h e).1.symm
  · have he : layer S a = ∅ := not_nonempty_iff_eq_empty.mp (mt mem_active.mpr ha)
    rw [he,sum_empty]
    refine sum_eq_zero fun b hb => sum_eq_zero fun z _ => if_neg fun e => ?_
    exact ha ((show b = a from (h e).1.symm) ▸ hb)

theorem dn_expand (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y)
    (a : A) (x : X) :
    dn F (S.disjSum T) (.inl (a,x)) =
      dn (fiber F a) (layer S a) x + xdeg F T (a,x) := by
  rw [dn_l,dn_fiber h]

theorem edge_layers (E : A → Y → Prop) (H : SimpleGraph X) (f : Y × A → X)
    (S : Finset (A × X)) :
    inducedEdgeCount ((weave E H f).comap Sum.inl) S =
      ∑ a ∈ active S, inducedEdgeCount H (layer S a) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [← dn_sum, sum_layers, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← dn_sum]
  have he : fiber (weave E H f) a = H := by
    ext x y
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  exact sum_congr rfl fun x _ => by rw [dn_fiber (le_refl _),he]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} {E : A → Y → Prop} {H : SimpleGraph X}
  {f : Y × A → X} {F : SimpleGraph ((A × X) ⊕ Y)}

theorem net_l (E : A → Y → Prop) (P : Finset A) (T : Finset Y) (a : A) :
    dn (net E) (P.disjSum T) (.inl a) = ∑ y ∈ T, if E a y then 1 else 0 := by
  rw [dn_eq_sum,sum_disjSum]
  have hn : ∀ x : A, ¬(net E).Adj (.inl a) (.inl x) := fun _ h => h
  simp only [hn,↓reduceIte,sum_const_zero,zero_add]
  rfl

theorem net_r (E : A → Y → Prop) (P : Finset A) (T : Finset Y) (y : Y) :
    dn (net E) (P.disjSum T) (.inr y) = ∑ a ∈ P, if E a y then 1 else 0 := by
  rw [dn_eq_sum,sum_disjSum]
  have hn : ∀ z : Y, ¬(net E).Adj (.inr y) (.inr z) := fun _ h => h
  simp only [hn,↓reduceIte,sum_const_zero,add_zero]
  rfl

theorem count_net (E : A → Y → Prop) (P : Finset A) (T : Finset Y) :
    inducedEdgeCount (net E) (P.disjSum T) = ∑ a ∈ P, ∑ y ∈ T, if E a y then 1 else 0 := by
  have hd := dn_sum (net E) (P.disjSum T)
  rw [sum_disjSum] at hd
  simp only [net_l,net_r] at hd
  rw [sum_comm (s := T)] at hd
  omega

def projected (S : Finset (A × X)) (F : SimpleGraph ((A × X) ⊕ Y)) (f : Y × A → X)
    (a : A) (y : Y) : Prop :=
  (a,f (y,a)) ∈ S ∧ F.Adj (.inl (a,f (y,a))) (.inr y)

theorem project_sub (h : F ≤ weave E H f) (S : Finset (A × X)) :
    net (projected S F f) ≤ net E := by
  rintro (a|y) (b|z) e
  · exact e
  · exact (h e.2).1
  · exact (h e.2).1
  · exact e

variable [Fintype A] [Fintype X]

omit [Fintype A] in
theorem one_port (h : F ≤ weave E H f) (S : Finset (A × X)) (a : A) (y : Y) :
    (∑ x ∈ layer S a, if F.Adj (.inl (a,x)) (.inr y) then 1 else 0 : ℕ) =
      if projected S F f a y then 1 else 0 := by
  by_cases hx : f (y,a) ∈ layer S a
  · rw [sum_eq_single_of_mem _ hx]
    · simp only [projected,mem_layer.mp hx,true_and]
    · intro x _ hx'
      apply if_neg
      intro he
      have hi : E a y ∧ x = f (y,a) := h he
      exact hx' hi.2
  · rw [if_neg (show ¬projected S F f a y from fun h' => hx (mem_layer.mpr h'.1))]
    refine sum_eq_zero fun x hx' => if_neg fun e => ?_
    have hi : E a y ∧ x = f (y,a) := h e
    exact hx (hi.2 ▸ hx')

theorem project_left (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y) (a : A) :
    dn (net (projected S F f)) ((active S).disjSum T) (.inl a) =
      ∑ x ∈ layer S a, xdeg F T (a,x) := by
  rw [net_l]
  simp only [xdeg,dn_eq_sum,sum_map]
  rw [sum_comm (s := layer S a)]
  exact sum_congr rfl fun y _ => (one_port h S a y).symm

theorem project_right (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y) (y : Y) :
    dn (net (projected S F f)) ((active S).disjSum T) (.inr y) =
      dn F (S.disjSum T) (.inr y) := by
  have hn : ∀ z : Y, ¬F.Adj (.inr y) (.inr z) := fun _ e => h e
  rw [net_r,dn_eq_sum,sum_disjSum,sum_layers]
  simp only [hn,↓reduceIte,sum_const_zero,add_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [← one_port h]
  exact sum_congr rfl fun x _ => by rw [F.adj_comm]

theorem links_layers (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y) :
    links F S T = inducedEdgeCount (net (projected S F f)) ((active S).disjSum T) := by
  rw [links,sum_layers,count_net]
  exact sum_congr rfl fun a _ => (project_left h S T a).symm.trans (net_l _ _ _ _)

theorem weave_count (E : A → Y → Prop) (H : SimpleGraph X) (f : Y × A → X)
    (S : Finset (A × X)) (T : Finset Y) :
    inducedEdgeCount (weave E H f) (S.disjSum T) ≤
      (∑ a ∈ active S, inducedEdgeCount H (layer S a)) +
        inducedEdgeCount (net E) ((active S).disjSum T) := by
  have hl : (weave E H f).comap Sum.inr = (⊥ : SimpleGraph Y) := by ext; rfl
  rw [count_split,hl,empty_count,add_zero,edge_layers,links_layers (le_refl _)]
  refine Nat.add_le_add_left ?_ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [← dn_sum,← dn_sum]
  exact sum_le_sum fun _ _ => dn_mono Subset.rfl (project_sub (le_refl _) S) _

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X] {E : A → Y → Prop}
  {H : SimpleGraph X} {f : Y × A → X} {F : SimpleGraph ((A × X) ⊕ Y)}
  {S : Finset (A × X)} {T : Finset Y} {L g : ℕ}

def loss (F : SimpleGraph ((A × X) ⊕ Y)) (S : Finset (A × X)) (T : Finset Y) (a : A) : ℕ :=
  tally (layer S a) (fun x => dn F (S.disjSum T) (.inl (a,x))) (fun _ => True)

def missing (F : SimpleGraph ((A × X) ⊕ Y)) (S : Finset (A × X)) (T : Finset Y) : ℕ :=
  tally T (fun y => dn F (S.disjSum T) (.inr y)) (fun _ => True)

def ports (F : SimpleGraph ((A × X) ⊕ Y)) (S : Finset (A × X)) (T : Finset Y) (a : A) : ℕ :=
  ∑ x ∈ layer S a, xdeg F T (a,x)

theorem total_loss (F : SimpleGraph ((A × X) ⊕ Y)) (S : Finset (A × X)) (T : Finset Y) :
    bad F (S.disjSum T) (fun _ => True) = (∑ a ∈ active S, loss F S T a) + missing F S T := by
  rw [bad_split,tally,sum_layers]
  rfl

theorem ports_sum (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y) :
    ∑ a ∈ active S, ports F S T a = inducedEdgeCount (net (projected S F f)) ((active S).disjSum T) := by
  rw [← links_layers h,links,sum_layers]
  rfl

theorem projected_bad (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y) :
    bad (net (projected S F f)) ((active S).disjSum T) (fun _ => True) =
      (∑ a ∈ active S, if ports F S T a ≤ 1 then 1 else 0) + missing F S T := by
  rw [bad_split]
  unfold missing tally ports
  simp only [project_left h,project_right h,true_and]

theorem local_loss (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y) (a : A) :
    bad (fiber F a) (layer S a) (fun _ => True) ≤ loss F S T a + ports F S T a :=
  tally_local (fun x => (dn_expand h S T a x).le) _

theorem local_bounded (h : F ≤ weave E H f) (hl : Bounded F (S.disjSum T) L) (a : A) :
    Bounded (fiber F a) (layer S a) L := by
  intro x hx
  have he := hl _ (inl_mem_disjSum.mpr (mem_layer.mp hx))
  rw [dn_expand h] at he
  omega

theorem projected_bounded (h : F ≤ weave E H f) (hl : Bounded F (S.disjSum T) L) :
    Bounded (net (projected S F f)) ((active S).disjSum T) ((Fintype.card X + 1)*L) := by
  rintro (a|y) hv
  · rw [project_left h]
    calc
      _ ≤ ∑ _x ∈ layer S a, L := by
        refine sum_le_sum fun x hx => ?_
        have he := hl _ (inl_mem_disjSum.mpr (mem_layer.mp hx))
        rw [dn_expand h] at he
        omega
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right L ((card_le_univ _).trans (Nat.le_succ _))
  · rw [project_right h]
    exact (hl _ (inr_mem_disjSum.mpr (inr_mem_disjSum.mp hv))).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem terminal_charge (h : F ≤ weave E H f) (S : Finset (A × X)) (T : Finset Y) :
    2*T.card ≤ inducedEdgeCount (net (projected S F f)) ((active S).disjSum T) +
      2*missing F S T := by
  have ht : ∀ y ∈ T, 2 ≤ dn F (S.disjSum T) (.inr y) +
      2*(if True ∧ dn F (S.disjSum T) (.inr y) ≤ 1 then 1 else 0) := by
    intro y _
    simp only [true_and]
    split <;> omega
  have hh := sum_le_sum ht
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum] at hh
  simp_rw [← project_right h S T] at hh
  rw [count_net,sum_comm]
  simp only [net_r,true_and] at hh
  simpa only [missing,tally,true_and,← project_right h S T,net_r] using hh

theorem cycle_exit (h : F ≤ weave E H f) (hg : Short H g)
    {a : A} (ha : a ∈ active S) (hn : (layer S a).card ≤ g) (T : Finset Y) :
    2 ≤ ports F S T a ∨ 1 ≤ loss F S T a := by
  by_cases hd : 1 ≤ loss F S T a
  · exact .inr hd
  left
  have hb : ∀ x ∈ layer S a, 2 ≤ dn (fiber F a) (layer S a) x + xdeg F T (a,x) := by
    intro x hx
    rw [← dn_expand h]
    by_contra! he
    apply hd
    unfold loss
    rw [tally_card]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
  have hh := sum_le_sum hb
  rw [sum_const,smul_eq_mul,sum_add_distrib, dn_sum] at hh
  have he : inducedEdgeCount (fiber F a) (layer S a) ≤ inducedEdgeCount H (layer S a) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [← dn_sum,← dn_sum]
    exact sum_le_sum fun _ _ => dn_mono Subset.rfl (fiber_le h a) _
  have := hg _ (mem_active.mp ha) hn
  unfold ports
  omega

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

def toll (c : ℚ) : ℚ := 2*c+1

def charge (c b : ℚ) : ℚ := toll c*(b+1)

theorem toll_positive {c : ℚ} (hc : 0 ≤ c) : 0 < toll c := by unfold toll; positivity
theorem charge_positive {c b : ℚ} (hc : 0 ≤ c) (hb : 0 ≤ b) : 0 < charge c b :=
  mul_pos (toll_positive hc) (by positivity)

/-- The combined charge for one occupied copy. A forest leaves one unit
unspent. If it uses fewer than two ports then it has a defect. Large
copies charge their one additional unit to the girth allowance. -/
theorem block_charge {c δ t : ℚ} (hc : 0 ≤ c) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    {n a d e : ℕ} (he : (e : ℚ) ≤ (1+t)*n+c*((d+a : ℕ) : ℚ))
    (hs : (e+1 ≤ n ∧ (2 ≤ a ∨ 1 ≤ d)) ∨ 1 ≤ δ*n) :
    ((if a ≤ 1 then 1 else 0 : ℕ) : ℚ) ≤ d+δ*n ∧
      (e : ℚ) + toll c ≤ (1+t)*n+c*a+toll c*(d+δ*n) := by
  have hn : 0 ≤ δ*n := by positivity
  have hm := toll_positive hc
  have h1 : (toll c) * (δ*n) ≥ 0 := mul_nonneg hm.le hn
  have h2 : 0 ≤ c*a := by positivity
  have h3 : 0 ≤ toll c*d := by positivity
  have h4 : 0 ≤ t*n := by positivity
  rcases hs with ⟨hf,ha|ha⟩ | hl
  · have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    have hf' : (e : ℚ)+1 ≤ n := by exact_mod_cast hf
    rw [if_neg (show ¬a ≤ 1 by omega),Nat.cast_zero]
    refine ⟨by positivity,?_⟩
    unfold toll at *
    linarith only [hf',h1,h3,h4,mul_le_mul_of_nonneg_left ha' hc]
  · have ha' : (1 : ℚ) ≤ d := by exact_mod_cast ha
    have hf' : (e : ℚ)+1 ≤ n := by exact_mod_cast hf
    constructor
    · split <;> push_cast <;> linarith
    · linarith only [hf',h1,h2,h4,mul_le_mul_of_nonneg_left ha' hm.le]
  · constructor
    · split <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℚ) d]
    · push_cast at he
      have hh := mul_le_mul_of_nonneg_left hl hm.le
      unfold toll at *
      linarith only [he,hh,Nat.cast_nonneg (α := ℚ) d,show 0 ≤ c*d by positivity]

/-- Accounting for all copies at once. Here m counts occupied copies, z
counts projected witness edges and q counts projected induced edges. -/
theorem lift_arith {t u δ τ c b : ℚ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hbudget : t + toll c*u + charge c b*δ ≤ τ)
    {x y m d j e q z a : ℕ}
    (hm : m ≤ x) (hdeg : 2*y ≤ z + 2*j) (hle : z ≤ q)
    (hproj : (a : ℚ) ≤ d+δ*x)
    (hnet : (q : ℚ) ≤ (1+u)*((m+y : ℕ) : ℚ)+b*((a+j : ℕ) : ℚ))
    (hcopy : (e : ℚ) + m*toll c ≤ (1+t)*x+c*z+toll c*(d+δ*x)) :
    ((e+q : ℕ) : ℚ) ≤ (1+τ)*((x+y : ℕ) : ℚ)+charge c b*((d+j : ℕ) : ℚ) := by
  have hm' : (m : ℚ) ≤ x := by exact_mod_cast hm
  have hdeg' : (2 : ℚ)*y ≤ z + 2*(j : ℚ) := by exact_mod_cast hdeg
  have hle' : (z : ℚ) ≤ q := by exact_mod_cast hle
  have hq : (q : ℚ) ≤ (m : ℚ)+y +
      (u*((x : ℚ)+y) + b*((d : ℚ)+j+δ*((x : ℚ)+y))) := by
    push_cast at hnet
    have ha : (a : ℚ) ≤ d+δ*((x : ℚ)+y) := by
      linarith only [hproj,show 0 ≤ δ*(y : ℚ) by positivity]
    linarith only [hnet,mul_le_mul_of_nonneg_left ha hb,mul_le_mul_of_nonneg_left hm' hu]
  have hz : (z : ℚ) ≤ 2*m +
      2*(u*((x : ℚ)+y) + b*((d : ℚ)+j+δ*((x : ℚ)+y))) + 2*j := by
    linarith only [hq,hdeg',hle']
  have hh := mul_le_mul_of_nonneg_left hz hc
  have hpay := mul_le_mul_of_nonneg_right hbudget (show (0 : ℚ) ≤ x+(y : ℚ) by positivity)
  have hrem : 0 ≤ toll c*(δ*y) := mul_nonneg (toll_positive hc).le (by positivity)
  unfold charge toll at *
  push_cast
  linarith only [hcopy,hq,hh,hpay,hrem,show 0 ≤ t*y by positivity,Nat.cast_nonneg (α := ℚ) j]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X] {E : A → Y → Prop}
  {H : SimpleGraph X} {f : Y × A → X} {F : SimpleGraph ((A × X) ⊕ Y)}
  {S : Finset (A × X)} {T : Finset Y} {L g : ℕ}

variable {c δ t : ℚ}

theorem per_copy (h : F ≤ weave E H f) (hl : Bounded F (S.disjSum T) L)
    (hs : Short H g) (ht : Thin H L t c)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) (ht' : 0 ≤ t) (hsize : 1 ≤ δ*g)
    {a : A} (ha : a ∈ active S) :
    ((if ports F S T a ≤ 1 then 1 else 0 : ℕ) : ℚ) ≤ loss F S T a + δ*(layer S a).card ∧
    (inducedEdgeCount H (layer S a) : ℚ) + toll c ≤
      (1+t)*(layer S a).card + c*ports F S T a + toll c*(loss F S T a+δ*(layer S a).card) := by
  refine block_charge hc hd ht' ?_ ?_
  · exact (ht _ _ (fiber_le h a) (local_bounded h hl a)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (local_loss h _ _ a)) hc) _)
  · rcases le_or_gt (layer S a).card g with hn|hn
    · exact .inl ⟨hs _ (mem_active.mp ha) hn,cycle_exit h hs ha hn T⟩
    · exact .inr (hsize.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) hd))

theorem sum_copies (h : F ≤ weave E H f) (hl : Bounded F (S.disjSum T) L)
    (hs : Short H g) (ht : Thin H L t c)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) (ht' : 0 ≤ t) (hsize : 1 ≤ δ*g) :
    let z := inducedEdgeCount (net (projected S F f)) ((active S).disjSum T)
    let d := ∑ a ∈ active S, loss F S T a
    let e := ∑ a ∈ active S, inducedEdgeCount H (layer S a)
    let u : ℕ := ∑ a ∈ active S, if ports F S T a ≤ 1 then 1 else 0
    (u : ℚ) ≤ d + δ*S.card ∧
      (e : ℚ) + (active S).card*toll c ≤ (1+t)*S.card + c*z + toll c*(d + δ*S.card) := by
  have hp := fun a (ha : a ∈ active S) => per_copy h hl hs ht hc hd ht' hsize ha
  have h1 := sum_le_sum fun a ha => (hp a ha).1
  have h2 := sum_le_sum fun a ha => (hp a ha).2
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← Nat.cast_sum] at h1 h2
  rw [← card_layers] at h1 h2
  rw [ports_sum h] at h2
  exact ⟨h1,h2⟩

theorem thin_weave {b u τ : ℚ}
    (hs : Short H g) (ht : Thin H L t c)
    (he : Thin (net E) ((Fintype.card X + 1)*L) u b)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ δ) (ht' : 0 ≤ t) (hu : 0 ≤ u)
    (hsize : 1 ≤ δ*g) (hbudget : t + toll c*u + charge c b*δ ≤ τ)
    (f : Y × A → X) : Thin (weave E H f) L τ (charge c b) := by
  intro W
  obtain ⟨S,T,rfl⟩ : ∃ (S : Finset (A × X)) (T : Finset Y), W = S.disjSum T :=
    ⟨_,_,toLeft_disjSum_toRight.symm⟩
  intro F h hl
  have hcost := sum_copies h hl hs ht hc hd ht' hsize
  have hp := he _ _ (project_sub h S) (projected_bounded h hl)
  rw [card_disjSum,projected_bad h] at hp
  have hle : inducedEdgeCount (net (projected S F f)) ((active S).disjSum T) ≤
      inducedEdgeCount (net E) ((active S).disjSum T) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [← dn_sum,← dn_sum]
    exact sum_le_sum fun _ _ => dn_mono Subset.rfl (project_sub h S) _
  rw [card_disjSum,total_loss]
  exact (Nat.cast_le.mpr (weave_count E H f S T)).trans
    (lift_arith hc hb hd ht' hu hbudget (card_active S) (terminal_charge h S T)
      hle hcost.1 hp hcost.2)

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A X Y : Type} [Fintype A] [Fintype X] {E : A → Y → Prop}
  {H : SimpleGraph X} {f : Y × A → X} {F : SimpleGraph ((A × X) ⊕ Y)}
  {S : Finset (A × X)} {T : Finset Y} {L g : ℕ}

theorem short_weave (hs : Short H g) (he : Short (net E) g) (f : Y × A → X) :
    Short (weave E H f) g := by
  intro W
  obtain ⟨S,T,rfl⟩ : ∃ (S : Finset (A × X)) (T : Finset Y), W = S.disjSum T :=
    ⟨_,_,toLeft_disjSum_toRight.symm⟩
  intro hn hw
  rw [card_disjSum] at hw ⊢
  have hl : ∀ a ∈ active S, inducedEdgeCount H (layer S a) + 1 ≤ (layer S a).card := by
    intro a ha
    apply hs _ (mem_active.mp ha)
    have ht : (layer S a).card ≤ ∑ b ∈ active S, (layer S b).card :=
      single_le_sum (f := fun b => (layer S b).card) (fun _ _ => Nat.zero_le _) ha
    rw [← card_layers] at ht
    omega
  have hsum := sum_le_sum hl
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_layers] at hsum
  have hne : ((active S).disjSum T).Nonempty := by
    obtain ⟨(⟨a,x⟩|y),h⟩ := hn
    · exact ⟨.inl a,inl_mem_disjSum.mpr (active_of_mem (inl_mem_disjSum.mp h))⟩
    · exact ⟨.inr y,inr_mem_disjSum.mpr (inr_mem_disjSum.mp h)⟩
  have hc := he _ hne (by rw [card_disjSum]; have := card_active S; omega)
  rw [card_disjSum] at hc
  have := weave_count E H f S T
  omega

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

def LowDegree {V : Type} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, dn G S x ≤ D

theorem LowDegree.pull {V U : Type} {G : SimpleGraph V} {D : ℕ} (h : LowDegree G D)
    (f : U ↪ V) : LowDegree (G.comap f) D := by
  intro S hs
  obtain ⟨x,hx,hd⟩ := h (S.map f) hs.map
  obtain ⟨x,hxS,rfl⟩ := mem_map.mp hx
  rw [dn_embed (G.comap f) f (fun _ _ => Iff.rfl)] at hd
  exact ⟨x,hxS,hd⟩

theorem LowDegree.weave {A X Y : Type} [Fintype A] [Fintype X] {E : A → Y → Prop}
    {H : SimpleGraph X} {r D : ℕ} (hh : LowDegree H D) (he : Fixed E r) (hd : D ≤ r)
    (f : Y × A → X) : LowDegree (Light.weave E H f) r := by
  intro W
  obtain ⟨S,T,rfl⟩ : ∃ (S : Finset (A × X)) (T : Finset Y), W = S.disjSum T :=
    ⟨_,_,toLeft_disjSum_toRight.symm⟩
  intro hn
  by_cases ht : T.Nonempty
  · obtain ⟨y,hy⟩ := ht
    refine ⟨.inr y,inr_mem_disjSum.mpr hy,?_⟩
    have h := le_refl (Light.weave E H f)
    rw [← project_right h]
    apply (dn_mono (disjSum_mono (subset_univ _) Subset.rfl) (project_sub h S) _).trans
    rw [net_r]
    have hs := he y
    simpa using hs.le
  rw [not_nonempty_iff_eq_empty] at ht
  subst T
  obtain ⟨(⟨a,x⟩|y),hy⟩ := hn
  · obtain ⟨z,hz,hd'⟩ := hh _ (mem_active.mp (active_of_mem (inl_mem_disjSum.mp hy)))
    refine ⟨.inl (a,z),inl_mem_disjSum.mpr (mem_layer.mp hz),?_⟩
    rw [dn_expand (le_refl _)]
    have hz' : xdeg (Light.weave E H f) ∅ (a,z) = 0 := by simp [xdeg,dn]
    rw [hz',add_zero]
    exact (dn_mono Subset.rfl (fiber_le (le_refl _) a) _).trans (hd'.trans hd)
  · exact (notMem_empty y (inr_mem_disjSum.mp hy)).elim

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

def Rich (s : ℝ) (c : ℚ) (D : ℕ) : Prop :=
  ∀ (g L : ℕ) (τ : ℚ), 0 < τ → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Score G s ∧ Short G g ∧ Thin G L τ c ∧ LowDegree G D

theorem rich_start : Rich 1 1 2 := by
  intro g L τ ht
  refine ⟨Unit,inferInstance,⊥,?_,?_,?_,?_⟩
  · refine ⟨fun _ => 1,fun _ => zero_le_one,by simp,fun W _ => ?_⟩
    simpa using (show W.card ≤ 1 by simpa using card_le_univ W)
  · intro W h _
    rw [empty_count]
    exact card_pos.mpr h
  · intro W F _ _
    rw [empty_count, Nat.cast_zero]
    positivity
  · rintro W ⟨v,hv⟩
    exact ⟨v,hv,by rw [empty_dn]; omega⟩

theorem tolerances {c b τ : ℚ} (hc : 0 ≤ c) (hb : 0 ≤ b) (ht : 0 < τ) :
    ∃ t u δ : ℚ, 0 < t ∧ 0 < u ∧ 0 < δ ∧ t + toll c*u + charge c b*δ ≤ τ := by
  have h := toll_positive hc
  have hh := charge_positive hc hb
  refine ⟨τ/3,τ/3/toll c,τ/3/charge c b,by positivity,by positivity,by positivity,?_⟩
  rw [mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ hh.ne']
  linarith

theorem rich_next {c : ℚ} {s : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    {D : ℕ} (h : Rich s c D) {r : ℕ} (hd : D ≤ r) (hr : 4*s^2+2*s ≤ r) :
    Rich (s+1/2) (charge c (cost r)) r := by
  intro g L τ ht
  have hb := (cost_pos r).le
  obtain ⟨t,u,δ,h₁,h₂,h₃,h₄⟩ := tolerances hc hb ht
  obtain ⟨N,hN⟩ := need 1 δ h₃
  obtain ⟨X,iX,H,hw,hg,hthin,hD⟩ := h (g+N) L t h₁
  obtain ⟨A,Y,iA,iY,E,hM,hsmall,hreg,hg',he⟩ :=
    get_network r ((Fintype.card X+1)*L) g (Fintype.card X) h₂
  obtain ⟨f,hf⟩ := raise_score hreg hM hsmall hs hr hw
  have hg₀ : Short H g := fun W hn hn' => hg W hn (by omega)
  exact ⟨(A × X) ⊕ Y,inferInstance,weave E H f,hf,short_weave hg₀ hg' f,
    thin_weave hg hthin he hc hb h₃.le h₁.le h₂.le (hN (g+N) (by omega)) h₄ f,hD.weave hreg hd f⟩

theorem rich_all (k : ℕ) : ∃ c : ℚ, 0 < c ∧ Rich (1 + (k : ℝ)/2) c ((k+1)*(k+2)) := by
  induction k with
  | zero =>
    exact ⟨1,one_pos,by simpa using rich_start⟩
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih
    let s : ℝ := 1 + (k : ℝ)/2
    let r := (k+1+1)*(k+1+2)
    have hd : (k+1)*(k+2) ≤ r := Nat.mul_le_mul (by omega) (by omega)
    have hr : 4*s^2+2*s ≤ (r : ℝ) := by
      unfold s r
      push_cast
      exact le_of_eq (by ring)
    rw [Nat.cast_succ,show 1 + ((k : ℝ)+1)/2 = s + 1/2 by unfold s; ring]
    exact ⟨_,charge_positive hc.le (cost_pos r).le,
      rich_next hc.le (show 0 < s by unfold s; positivity) h hd hr⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G F : SimpleGraph V} {L b g : ℕ} {τ c : ℚ}

/-- Every nonempty set carrying a bounded-degree subgraph with at most b
vertices of degree below two has at most (1+τ)(|W|−1) induced edges. -/
def Sparse (G : SimpleGraph V) (L b : ℕ) (τ : ℚ) : Prop :=
  ∀ W : Finset V, W.Nonempty → ∀ F ≤ G, Bounded F W L →
    bad F W (fun _ => True) ≤ b → (inducedEdgeCount G W : ℚ) ≤ (1+τ)*((W.card : ℚ)-1)

theorem Thin.sparse (ht : Thin G L (τ/2) c) (hg : Short G g)
    (hp : 0 < τ) (hc : 0 ≤ c) (hsize : c*b+1+τ ≤ τ/2*g) :
    Sparse G L b τ := by
  intro W hw F hF hl hb
  rcases le_total W.card g with hs | hs
  · have h' : ((inducedEdgeCount G W : ℚ)+1) ≤ W.card := by exact_mod_cast hg W hw hs
    have hpos : (1 : ℚ) ≤ W.card := by exact_mod_cast (show 1 ≤ W.card from card_pos.mpr hw)
    linarith only [h',mul_le_mul_of_nonneg_left hpos hp.le]
  · have he := ht W F hF hl
    have hb' := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℚ)).mpr hb) hc
    have hs' := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℚ)).mpr hs)
      (show 0 ≤ τ/2 by positivity)
    linarith only [he,hb',hs',hsize]

theorem Sparse.lower (h : Sparse G L b τ) {L' b' : ℕ} (hL : L' ≤ L) (hb : b' ≤ b) :
    Sparse G L' b' τ := fun W hw F hf hd he =>
  h W hw F hf (fun x hx => (hd x hx).trans hL) (he.trans hb)

theorem Sparse.cycle [Fintype V] (h : Sparse G L b τ) (hL : 2 ≤ L)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    ({e : Sym2 V | p.IsChord e}.ncard : ℚ)+1 ≤ τ*((p.length : ℚ)-1) := by
  have hb : bad p.toSubgraph.spanningCoe p.support.toFinset (fun _ => True) = 0 := by
    rw [bad_sum]
    refine sum_eq_zero fun x hx => ?_
    rw [cycle_degree hp hx]
    exact if_neg (by simp)
  have hi := h _ ⟨v,List.mem_toFinset.mpr p.start_mem_support⟩ _ p.toSubgraph.spanningCoe_le
    (fun _ hx => (cycle_degree hp hx).le.trans hL) (hb.le.trans (Nat.zero_le _))
  rw [cycle_size hp, ← chord_count hp] at hi
  push_cast at hi
  linarith only [hi]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V U : Type} {G : SimpleGraph V} {s : ℝ}

def Fractional (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ (C : Type) [Fintype C] (A : C → Set V) (μ : C → ℝ),
    (∀ c, G.IsIndepSet (A c)) → (∀ c, 0 ≤ μ c) →
    (∀ v, 1 ≤ ∑ c ∈ univ.filter (fun c => v ∈ A c), μ c) → s ≤ ∑ c, μ c

theorem Score.fractional [Fintype V] (hs : Score G s) : Fractional G s := by
  intro C iC A μ hi hn hc
  obtain ⟨w,hw,ht,hq⟩ := hs
  have hb : ∀ c : C, (∑ v, if v ∈ A c then w v else 0) ≤ 1 := by
    intro c
    rw [← sum_filter]
    refine hq _ ?_
    exact fun x hx y hy h => hi c (mem_filter.mp hx).2 (mem_filter.mp hy).2 h.ne h
  calc
    s = ∑ v, w v := ht.symm
    _ ≤ ∑ v, w v * ∑ c ∈ univ.filter (fun c => v ∈ A c), μ c :=
      sum_le_sum fun v _ => le_mul_of_one_le_right (hw v) (hc v)
    _ = ∑ c, μ c * ∑ v, if v ∈ A c then w v else 0 := by
      simp only [sum_filter,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
      by_cases h : v ∈ A c <;> simp [h,mul_comm]
    _ ≤ _ := sum_le_sum fun c _ => mul_le_of_le_one_right (hn c) (hb c)

theorem Fractional.weaken {u : ℝ} (h : Fractional G s) (hu : u ≤ s) : Fractional G u :=
  fun C _ A μ hi hn hc => hu.trans (h C A μ hi hn hc)

theorem Fractional.pull (h : Fractional G s) (e : U ≃ V) : Fractional (G.comap e) s := by
  intro C iC A μ hi hn hc
  apply h C (fun c => {v | e.symm v ∈ A c}) μ _ hn
  · exact fun v => hc (e.symm v)
  · intro c x hx y hy _ he
    have he' : (G.comap e).Adj (e.symm x) (e.symm y) := by simpa using he
    exact hi c hx hy he'.ne he'

theorem Fractional.ordinary {N : ℕ} (h : Fractional G N) : (N : ℕ∞) ≤ G.chromaticNumber := by
  rw [le_chromaticNumber_iff_coloring]
  intro m C
  have hi : ∀ j, G.IsIndepSet {v | C v = j} :=
    fun _ _ hx _ hy _ he => C.valid he (Eq.trans hx (Eq.symm hy))
  have h' := h (Fin m) (fun j => {v | C v = j}) (fun _ => 1) hi
    (fun _ => zero_le_one) (fun v => by simp; exact ⟨C v,by simp⟩)
  simp at h'
  exact_mod_cast h'

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G : SimpleGraph V} {L b R D : ℕ} {τ : ℚ}

/-- The bound depends only on the requested chromatic threshold. -/
def limit (N : ℕ) : ℕ := (2*N+1)*(2*N+2)

theorem abundant (N g L b : ℕ) {τ : ℚ} (ht : 0 < τ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Fractional G N ∧ (N : ℕ∞) ≤ G.chromaticNumber ∧ Short G g ∧
      LowDegree G (limit N) ∧ Sparse G L b τ := by
  obtain ⟨c,hc,h⟩ := rich_all (2*N)
  obtain ⟨K,hK⟩ := need (c*b+1+τ) (τ/2) (by positivity)
  obtain ⟨U,iU,H,hw,hshort,hthin,hdeg⟩ := h (g+K) L (τ/2) (by positivity)
  let e := (Fintype.equivFin U).symm
  have hfrac : Fractional (H.comap e) N :=
    (hw.fractional.pull e).weaken (by push_cast; linarith)
  have hg := hshort.pull e.toEmbedding
  refine ⟨Fintype.card U,H.comap e,hfrac,hfrac.ordinary,?_,hdeg.pull e.toEmbedding,?_⟩
  · exact fun W hw hn => hg W hw (by omega)
  · exact (hthin.pull e.toEmbedding).sparse hg ht hc.le (hK (g+K) (by omega))

theorem Sparse.wider (h : Sparse G L b τ) {ε : ℚ} (he : τ ≤ ε) :
    Sparse G L b ε := by
  intro W hw F hf hl hd
  have h1 : (1 : ℚ) ≤ W.card := by exact_mod_cast (show 1 ≤ W.card from card_pos.mpr hw)
  exact (h _ hw F hf hl hd).trans (mul_le_mul_of_nonneg_right (add_le_add_right he _)
    (sub_nonneg.mpr h1))

/-- Subgraphs of minimum degree at least three necessarily have a vertex
of degree more than R times that of another vertex. -/
def Uneven (G : SimpleGraph V) (R : ℕ) : Prop :=
  ∀ (W : Finset V), W.Nonempty → ∀ F ≤ G, (∀ x ∈ W, 3 ≤ dn F W x) →
    ∃ x ∈ W, ∃ y ∈ W, R * dn F W x < dn F W y

theorem Sparse.uneven (h : Sparse G L b τ) (hl : LowDegree G D)
    (hR : R*D ≤ L) (ht : τ ≤ 1/2) : Uneven G R := by
  intro W hw F hf hd
  obtain ⟨x,hx,hx'⟩ := hl _ hw
  have hh := (dn_mono Subset.rfl hf x).trans hx'
  refine ⟨x,hx,?_⟩
  by_contra! hu
  have hb : Bounded F W L := fun y hy =>
    (hu y hy).trans ((Nat.mul_le_mul_left R hh).trans hR)
  have hz : bad F W (fun _ => True) = 0 := by
    rw [bad_sum]
    refine sum_eq_zero fun v hv => ?_
    rw [if_neg]
    exact fun h' => absurd (hd v hv) (by have := h'.2; omega)
  have he := (h.wider ht) W hw F hf hb (hz.le.trans (Nat.zero_le _))
  have hm := sum_le_sum (s := W) (fun v hv => (hd v hv).trans (dn_mono Subset.rfl hf v))
  rw [sum_const,smul_eq_mul,dn_sum] at hm
  have hg : (W.card : ℚ)*3 ≤ 2*(inducedEdgeCount G W : ℚ) := by exact_mod_cast hm
  linarith only [hg,he]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G : SimpleGraph V} {W : Finset V} {u v x : V}
  {p : G.Walk u v}

theorem walk_degree (p : G.Walk u v) (h : ∀ z ∈ p.support, z ∈ W) (x : V) :
    dn p.toSubgraph.spanningCoe W x = (p.toSubgraph.neighborSet x).ncard := by
  rw [dn, ← Set.ncard_coe_finset]
  congr 1
  ext z
  exact ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr
    ⟨h _ (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert (p.toSubgraph.adj_symm hz))),hz⟩⟩

theorem off_ends (hp : p.IsPath) (hx : x ∈ p.support) (hu : x ≠ u) (hv : x ≠ v) :
    (p.toSubgraph.neighborSet x).ncard = 2 := by
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  apply hp.ncard_neighborSet_toSubgraph_internal_eq_two
  · intro e
    subst i
    exact hu p.getVert_zero
  · exact lt_of_le_of_ne hi (fun e => hv (e ▸ p.getVert_length))

theorem path_max (hp : p.IsPath) (x : V) :
    (p.toSubgraph.neighborSet x).ncard ≤ 2 := by
  by_cases hx : x ∈ p.support
  · by_cases hn : p.Nil
    · cases hn
      simp [Walk.toSubgraph,Subgraph.neighborSet]
    by_cases hu : x = u
    · rw [hu,hp.neighborSet_toSubgraph_startpoint hn,Set.ncard_singleton]
      omega
    by_cases hv : x = v
    · rw [hv,hp.neighborSet_toSubgraph_endpoint hn,Set.ncard_singleton]
      omega
    exact (off_ends hp hx hu hv).le
  · have he : p.toSubgraph.neighborSet x = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ e =>
        hx (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert e))
    simp [he]

def union_graph {m : ℕ} (F : Fin m → SimpleGraph V) : SimpleGraph V where
  Adj x y := ∃ i, (F i).Adj x y
  symm := ⟨fun _ _ ⟨i,h⟩ => ⟨i,h.symm⟩⟩
  loopless := ⟨fun x ⟨i,h⟩ => (F i).loopless.irrefl x h⟩

theorem union_degree {m : ℕ} (F : Fin m → SimpleGraph V) (W : Finset V) (x : V) :
    dn (union_graph F) W x ≤ ∑ i, dn (F i) W x := by
  have he : W.filter ((union_graph F).Adj x) ⊆ univ.biUnion (fun i => W.filter ((F i).Adj x)) := by
    intro z hz
    obtain ⟨hw,i,hi⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
  exact (card_le_card he).trans card_biUnion_le

def path_vertices {m : ℕ} {u v : Fin m → V} (P : ∀ i, G.Walk (u i) (v i)) : Finset V :=
  univ.biUnion fun i => (P i).support.toFinset

theorem path_witness {m : ℕ} {u v : Fin m → V} {P : ∀ i, G.Walk (u i) (v i)}
    (hp : ∀ i, (P i).IsPath) :
    ∃ F ≤ G, Bounded F (path_vertices P) (2*m) ∧
      bad F (path_vertices P) (fun _ => True) ≤ 2*m := by
  let L := fun i => (P i).toSubgraph.spanningCoe
  let F := union_graph L
  have hs : ∀ i, ∀ z ∈ (P i).support, z ∈ path_vertices P := fun i z hz =>
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hz⟩
  refine ⟨F,?_,?_,?_⟩
  · rintro _ _ ⟨i,h⟩
    exact (P i).toSubgraph.spanningCoe_le h
  · intro x _
    apply (union_degree L _ x).trans
    have h : ∀ i ∈ (univ : Finset (Fin m)), dn (L i) (path_vertices P) x ≤ 2 :=
      fun i _ => (walk_degree (P i) (hs i) x).le.trans (path_max (hp i) x)
    simpa [mul_comm] using sum_le_sum h
  · let Z := univ.image u ∪ univ.image v
    have he : Z.card ≤ 2*m := by
      have h := (card_union_le (univ.image u) (univ.image v)).trans
        (Nat.add_le_add card_image_le card_image_le)
      simpa [two_mul] using h
    have hk : ∀ x ∈ path_vertices P, dn F (path_vertices P) x ≤ 1 → x ∈ Z := by
      intro x hx hd
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      by_contra hn
      have hu : x ≠ u i := fun eq => hn (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩))
      have hv : x ≠ v i := fun eq => hn (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩))
      have hf : L i ≤ F := fun _ _ h => ⟨i,h⟩
      have ht := (dn_mono Subset.rfl hf x).trans hd
      unfold L at ht
      rw [walk_degree _ (hs i),off_ends (hp i) (List.mem_toFinset.mp hi) hu hv] at ht
      omega
    rw [bad_sum]
    simp only [true_and,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card fun _ hx => hk _ (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans he

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
  {τ : ℚ} {L b : ℕ}

theorem path_chords [Fintype V] (h : p.IsPath) :
    {e : Sym2 V | p.IsChord e}.ncard + p.length ≤ inducedEdgeCount G p.support.toFinset := by
  let C := {e : Sym2 V | p.IsChord e}.toFinset
  have hd : Disjoint C p.edges.toFinset := Finset.disjoint_left.mpr fun _ hc he =>
    (Set.mem_toFinset.mp hc).2.1 (List.mem_toFinset.mp he)
  have he : C ∪ p.edges.toFinset ⊆ G.edgeFinset ∩ p.support.toFinset.sym2 := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro ha
      simp only [mem_inter,mem_edgeFinset,mem_edgeSet,mk_mem_sym2_iff,List.mem_toFinset]
      rcases mem_union.mp ha with ha|ha
      · have hx : p.IsChord s(x,y) := by simpa [C] using ha
        exact ⟨hx.1,hx.2.2⟩
      · rw [List.mem_toFinset] at ha
        exact ⟨p.edges_subset_edgeSet ha,p.fst_mem_support_of_mem_edges ha,
          p.snd_mem_support_of_mem_edges ha⟩
  have hc := card_le_card he
  rw [card_union_of_disjoint hd,List.toFinset_card_of_nodup h.edges_nodup,
    Walk.length_edges,← count_inter] at hc
  rw [Set.ncard_eq_toFinset_card']
  exact hc

theorem Sparse.paths (h : Sparse G L b τ) {m : ℕ} (hL : 2*m ≤ L) (hb : 2*m ≤ b)
    {u v : Fin m → V} {P : ∀ i, G.Walk (u i) (v i)} (hp : ∀ i, (P i).IsPath) :
    (inducedEdgeCount G (path_vertices P) : ℚ) ≤
      (1+τ)*(((path_vertices P).card - 1 : ℕ) : ℚ) := by
  obtain ⟨F,hf,hd,he⟩ := path_witness hp
  by_cases hw : (path_vertices P).Nonempty
  · rw [Nat.cast_sub (show 1 ≤ (path_vertices P).card from card_pos.mpr hw),Nat.cast_one]
    exact (h.lower hL hb) _ hw F hf hd he
  · rw [not_nonempty_iff_eq_empty.mp hw,p642_eemp]
    simp

theorem Sparse.path [Fintype V] (h : Sparse G L b τ) (hL : 2 ≤ L) (hb : 2 ≤ b)
    (hp : p.IsPath) : ({e : Sym2 V | p.IsChord e}.ncard : ℚ) ≤ τ*p.length := by
  let P : ∀ _ : Fin 1, G.Walk u v := fun _ => p
  have ht : path_vertices P = p.support.toFinset := by ext; simp [path_vertices,P]
  have he := h.paths (m := 1) (u := fun _ => u) (v := fun _ => v) (P := P)
    (by omega) (by omega) (fun _ => hp)
  rw [ht,List.toFinset_card_of_nodup hp.support_nodup,p.length_support,Nat.add_sub_cancel] at he
  have ha := (Nat.cast_le (α := ℚ)).mpr (path_chords hp)
  push_cast at ha
  linarith only [he,ha]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G : SimpleGraph V}

/-- Large fractional chromatic number, girth and degree ratios are
compatible with arbitrarily small chord fractions. The last conclusion
also bounds edges between paths, even if the paths overlap. -/
theorem few_chords (N g p R : ℕ) {τ : ℚ} (ht : 0 < τ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Fractional G N ∧ (N : ℕ∞) ≤ G.chromaticNumber ∧
      LowDegree G (limit N) ∧ Uneven G R ∧
      (∀ v, ∀ w : G.Walk v v, w.IsCycle → g < w.length ∧
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ)+1 ≤ τ*((w.length : ℚ)-1)) ∧
      (∀ u v, ∀ w : G.Walk u v, w.IsPath →
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) ≤ τ*w.length) ∧
      (∀ m ≤ p, ∀ (u v : Fin m → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) → (inducedEdgeCount G (path_vertices P) : ℚ) ≤
          (1+τ)*(((path_vertices P).card - 1 : ℕ) : ℚ)) := by
  let L := 2*p + 2 + R*limit N
  obtain ⟨n,G,hf,ho,hg,hd,hs⟩ := abundant N g L (2*p+2)
    (lt_min ht (show (0 : ℚ) < 1/2 by norm_num))
  have he := hs.wider (min_le_left _ _)
  have hL : 2 ≤ L := by unfold L; omega
  refine ⟨n,G,hf,ho,hd,hs.uneven hd (by unfold L; omega) (min_le_right _ _),?_,?_,?_⟩
  · exact fun _ _ h => ⟨hg.girth h,he.cycle hL h⟩
  · exact fun _ _ _ h => he.path hL (by omega) h
  · exact fun _ hm _ _ _ hp => he.paths (by unfold L; omega) (by omega) hp

theorem Uneven.no_regular {R d : ℕ} (h : Uneven G R) (hr : 1 ≤ R) (hd : 3 ≤ d)
    (W : Finset V) (hw : W.Nonempty) (F : SimpleGraph V) (hf : F ≤ G)
    (hreg : ∀ x ∈ W, dn F W x = d) : False := by
  obtain ⟨x,hx,y,hy,he⟩ := h W hw F hf (fun x hx => hd.trans (hreg x hx).ge)
  rw [hreg _ hx,hreg _ hy] at he
  exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left d hr)) he

end Light
