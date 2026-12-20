import Proof579
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.FinCases

/-!
# The exact coefficient for a class of octahedron constructions

SPDX-License-Identifier: Apache-2.0

Tanmay Patil with OpenAI Codex, 20 December 2026.
This is a companion to Proof579, which credits Jordan with OpenAI Codex
for the original disproof of Erdős problem 579.

The main results are a finite bound on the cross rate under a masking
hypothesis, optimality of the limiting coefficient 1/16 under this
hypothesis, and the unconditional lower bound 1/16 + c/208 for every
fixed allowed independence fraction c in (0,1]. The restricted upper
bound does not apply to arbitrary octahedron-free graphs.
-/

open Finset Function
open scoped Classical
noncomputable section

/- Bessel's inequality on the space of labels. -/

namespace Octa

variable {L I : Type} [Fintype L] [Nonempty L]

def moment (f g : L → ℝ) := uni fun l => f l * g l

omit [Nonempty L] in
theorem moment_symm (f g : L → ℝ) : moment f g = moment g f := by
  simp only [moment,mul_comm (f _)]

omit [Nonempty L] in
theorem moment_nonneg (f : L → ℝ) : 0 ≤ moment f f :=
  uni_nn fun _ => mul_self_nonneg _

omit [Nonempty L] in
theorem moment_sub (f g h : L → ℝ) :
    moment f (fun l => g l - h l) = moment f g - moment f h := by
  simp only [moment,mul_sub,uni_sub]

omit [Nonempty L] in
theorem moment_sum (S : Finset I) (f : L → ℝ) (a : I → ℝ) (g : I → L → ℝ) :
    moment f (fun l => ∑ i ∈ S, a i * g i l) = ∑ i ∈ S, a i * moment f (g i) := by
  simp only [moment,mul_sum,mul_left_comm (f _),uni_sum,uni_mul]

omit [Nonempty L] in
theorem bessel (S : Finset I) (f : L → ℝ) (g : I → L → ℝ)
    (h : ∀ i j, moment (g i) (g j) = mark (i=j)) :
    (∑ i ∈ S, (moment f (g i))^2) ≤ moment f f := by
  let a := fun i => moment f (g i)
  let w := fun l => ∑ i ∈ S, a i * g i l
  have hw (i : I) (hi : i ∈ S) : moment w (g i) = a i := by
    rw [moment_symm]
    unfold w
    rw [moment_sum]
    simp [h,mark,hi]
  have hf : moment f w = ∑ i ∈ S, a i^2 := by
    unfold w a
    rw [moment_sum]
    simp only [sq]
  have he : moment w w = ∑ i ∈ S, a i^2 := by
    conv => lhs; rhs; unfold w
    rw [moment_sum]
    exact sum_congr rfl fun i hi => by rw [hw i hi,sq]
  have hn := moment_nonneg (fun l => f l - w l)
  rw [moment_sub,moment_symm _ f,moment_symm _ w,moment_sub,moment_sub,
    moment_symm w f,hf,he] at hn
  change (∑ i ∈ S, a i^2) ≤ moment f f
  linarith only [hn]

def bitAt (X : L → Point I) (i : I) (l : L) := mark (X l i = true)

def centered (X : L → Point I) (i : I) (l : L) := 2 * bitAt X i l - 1

structure Fair (X : L → Point I) : Prop where
  half : ∀ i, uni (bitAt X i) = 1/2
  pair : ∀ ⦃i j⦄, i ≠ j → moment (bitAt X i) (bitAt X j) = 1/4

omit [Nonempty L] in
theorem moment_self (U : L → Point I) (i : I) :
    moment (bitAt U i) (bitAt U i) = uni (bitAt U i) := by
  unfold moment
  congr 1
  funext l
  rcases mark_bit (U l i = true) with h|h <;> simp [bitAt,h]

theorem Fair.orthogonal {X : L → Point I} (hf : Fair X) (i j : I) :
    moment (centered X i) (centered X j) = mark (i=j) := by
  have h (l : L) : centered X i l * centered X j l =
      4*(bitAt X i l*bitAt X j l) - 2*bitAt X i l - 2*bitAt X j l + 1 := by
    unfold centered; ring
  unfold moment
  simp only [h,uni_add,uni_sub,uni_mul,uni_const,hf.half]
  rw [← moment]
  by_cases hij : i = j
  · subst j
    rw [moment_self,hf.half,mark_yes rfl]
    norm_num
  · rw [hf.pair hij,mark_no hij]
    norm_num

end Octa

namespace Octa

variable {I L : Type} [Fintype L] [Nonempty L] {U X : L → Point I} {t δ : ℝ}

theorem moment_mean (f : L → ℝ) : (uni f)^2 ≤ moment f f := by
  have hh := moment_nonneg (fun l => f l - uni f)
  let c := fun _ : L => uni f
  have hc : moment c f = uni f * uni f := uni_mul (uni f) f
  have hc' : moment c c = uni f * uni f := uni_const (A := L) (uni f * uni f)
  change 0 ≤ moment (fun l => f l - c l) (fun l => f l - c l) at hh
  rw [moment_sub,moment_symm _ f,moment_symm _ c,moment_sub,moment_sub,moment_symm f c,
    hc,hc'] at hh
  linarith only [hh]

theorem sparse_events (S : Finset I) (f : I → L → ℝ)
    (hf : ∀ i ∈ S, t ≤ uni (f i)) (hb : ∀ i ∈ S, moment (f i) (f i) ≤ 1)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → moment (f i) (f j) ≤ δ)
    (ht : 0 < t) (hd : 0 ≤ δ) (hdt : δ < t^2) :
    (#S : ℝ) ≤ 1 / (t^2-δ) := by
  let w := fun l => ∑ i ∈ S, f i l
  have hE : (#S : ℝ) * t ≤ uni w := by
    unfold w
    rw [uni_sum S f]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  have h1 : (#S : ℝ)^2 * t^2 ≤ moment w w := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hE 2).trans (moment_mean w)
  have h2 (g : L → ℝ) : moment g w = ∑ i ∈ S, moment g (f i) := by
    simpa only [one_mul] using moment_sum S g (fun _ => 1) f
  have h3 (i : I) (hi : i ∈ S) : moment w (f i) ≤ 1 + #S * δ := by
    rw [moment_symm,h2]
    have he : ∀ j ∈ S, moment (f i) (f j) ≤ mark (i=j) + δ := by
      intro j hj
      by_cases hij : i=j
      · subst j
        rw [mark_yes rfl]
        exact (hb i hi).trans (le_add_of_nonneg_right hd)
      · rw [mark_no hij,zero_add]
        exact hc i hi j hj hij
    refine (sum_le_sum he).trans_eq ?_
    rw [sum_add_distrib]
    simp [mark,hi]
  have h4 : moment w w ≤ #S * (1 + #S * δ) := by
    rw [h2]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h3
  rw [le_div_iff₀ (sub_pos.mpr hdt)]
  rcases (Nat.cast_nonneg (α := ℝ) (#S)).eq_or_lt with hz|hz
  · simp [← hz]
  apply le_of_mul_le_mul_left _ hz
  linarith only [h1,h4]

omit [Nonempty L] in
theorem cross_moment (U X : L → Point I) (i j : I) :
    moment (bitAt U i) (centered X j) =
    2 * moment (bitAt U i) (bitAt X j) - uni (bitAt U i) := by
  simp only [moment,centered,mul_sub,mul_one,mul_left_comm (bitAt U i _)
    2,uni_sub,uni_mul]

omit [Nonempty L] in
theorem mixed_bit (ha : ∀ l, U l ≤ X l) (i j : I) :
    moment (bitAt U i) (bitAt X j) + moment (bitAt U j) (bitAt X i) ≤
    moment (bitAt X i) (bitAt X j) + moment (bitAt U i) (bitAt U j) := by
  have hp (i : I) (l : L) : bitAt U i l ≤ bitAt X i l := by
    apply mark_mono
    intro hi
    exact top_unique (hi ▸ ha l i : true ≤ X l i)
  unfold moment
  rw [← uni_add,← uni_add]
  exact uni_mono fun l => by
    linarith only [mul_nonneg (sub_nonneg.mpr (hp i l)) (sub_nonneg.mpr (hp j l))]

omit [Nonempty L] in
theorem edge_split (ha : ∀ l, U l ≤ X l) (hf : Fair X) {i j : I} (hne : i ≠ j)
    (hi : 1/4 + 2*t < uni (bitAt U i)) (hj : 1/4 + 2*t < uni (bitAt U j)) :
    t < moment (bitAt U i) (bitAt U j) ∨
    t < -moment (bitAt U i) (centered X j) ∨
    t < -moment (bitAt U j) (centered X i) := by
  have hm := mixed_bit ha i j
  rw [hf.pair hne] at hm
  rw [cross_moment,cross_moment]
  by_contra! h
  linarith only [h.1,h.2.1,h.2.2,hi,hj,hm]

theorem few_corr (hf : Fair X) (U : L → Point I) (i : I) (S : Finset I) (ht : 0 < t)
    (hc : ∀ j ∈ S, t < -moment (bitAt U i) (centered X j)) :
    (#S : ℝ) ≤ 1 / t^2 := by
  rw [le_div_iff₀ (by positivity)]
  have h : ∀ j ∈ S, t^2 ≤ moment (bitAt U i) (centered X j)^2 := by
    intro j hj
    simpa only [neg_sq] using pow_le_pow_left₀ ht.le (hc j hj).le 2
  have hw := bessel S (bitAt U i) (centered X) hf.orthogonal
  rw [moment_self] at hw
  simpa only [sum_const,nsmul_eq_mul] using
    ((sum_le_sum h).trans hw).trans (uni_le (fun _ => mark_le _))

end Octa

/- A sparse induced graph has a large independent set. -/

namespace Octa

variable {I : Type} {G : RelOn I} {S : Finset I} {d : ℝ}

def VoidSet (G : RelOn I) (S : Finset I) := ∀ i ∈ S, ∀ j ∈ S, ¬G i j

def out (G : RelOn I) (S : Finset I) (i : I) := S.filter (G i)

def Cheap (G : RelOn I) (S : Finset I) (d : ℝ) := ∀ T ⊆ S, T.Nonempty →
    ∃ i ∈ T, (#(out G T i) : ℝ) ≤ d

theorem Cheap.large (h : Cheap G S d) (hs : ∀ ⦃x y⦄, G x y → G y x)
    (hl : ∀ x, ¬G x x) :
    ∃ U ⊆ S, VoidSet G U ∧ (#S : ℝ) ≤ (1+d) * #U := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · exact ⟨∅,empty_subset _,by simp [VoidSet],by simp [he]⟩
    obtain ⟨i,hi,hd⟩ := h S (Subset.refl _) hn
    let T := S \ insert i (out G S i)
    have ht : T ⊆ S := sdiff_subset
    have hl' : i ∉ T := fun hx => (mem_sdiff.mp hx).2 (mem_insert_self _ _)
    have ht' : T ⊂ S := ⟨ht,fun hk => hl' (hk hi)⟩
    obtain ⟨U,hu,hg,he⟩ := ih T ht' fun W hw => h W (hw.trans ht)
    have hne : i ∉ U := fun h => hl' (hu h)
    have hev {j : I} (hj : j ∈ U) : ¬G i j := fun g =>
      (mem_sdiff.mp (hu hj)).2 (mem_insert_of_mem (mem_filter.mpr ⟨ht (hu hj),g⟩))
    refine ⟨insert i U,insert_subset hi (hu.trans ht),?_,?_⟩
    · intro x hx y hy
      rcases mem_insert.mp hx with hxi|hx'
      · subst x
        rcases mem_insert.mp hy with hyi|hy'
        · subst y; exact hl _
        · exact hev hy'
      · rcases mem_insert.mp hy with hyi|hy'
        · subst y; exact fun g => hev hx' (hs g)
        · exact hg x hx' y hy'
    · have hw : #S ≤ #T + (#(out G S i) + 1) := by
        have hw' := card_le_card (show S ⊆ T ∪ insert i (out G S i) from fun j hj => by
          by_cases ha : j ∈ insert i (out G S i)
          · exact mem_union_right _ ha
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,ha⟩))
        exact hw'.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
      rw [card_insert_of_notMem hne,Nat.cast_add,Nat.cast_one]
      have hx : (#S : ℝ) ≤ #T + ((#(out G S i) : ℝ) + 1) := by exact_mod_cast hw
      linarith only [he,hx,hd]

end Octa

namespace Octa

variable {I : Type} {G F H : RelOn I} {S : Finset I} {d a b : ℝ}

theorem out_sum (G : RelOn I) (S : Finset I) (i : I) :
    (#(out G S i) : ℝ) = ∑ j ∈ S, mark (G i j) := by rw [sum_mark]; rfl

theorem cheap_criterion (h : ∀ T ⊆ S, (∑ i ∈ T, (#(out G T i) : ℝ)) ≤ #T * d) :
    Cheap G S d := by
  intro T hT hn
  by_contra! hn'
  have ht := sum_lt_sum_of_nonempty hn hn'
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.not_ge (h T hT)

theorem split_cheap
    (he : ∀ i ∈ S, ∀ j ∈ S, G i j → F i j ∨ H i j ∨ H j i)
    (hf : ∀ i ∈ S, (#(out F S i) : ℝ) ≤ a)
    (hh : ∀ i ∈ S, (#(out H S i) : ℝ) ≤ b) :
    Cheap G S (a + 2*b) := by
  apply cheap_criterion
  intro T hT
  have ha (i : I) (hi : i ∈ T) : (#(out F T i) : ℝ) ≤ a :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hT))).trans (hf i (hT hi))
  have hb (i : I) (hi : i ∈ T) : (#(out H T i) : ℝ) ≤ b :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hT))).trans (hh i (hT hi))
  have hn := sum_le_sum ha
  have hn' := sum_le_sum hb
  simp only [out_sum,sum_const,nsmul_eq_mul] at hn hn' ⊢
  have hx (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T) :
      mark (G i j) ≤ mark (F i j) + mark (H i j) + mark (H j i) := by
    have h1 := mark_nn (F i j)
    have h2 := mark_nn (H i j)
    have h3 := mark_nn (H j i)
    by_cases hg : G i j
    · rw [mark_yes hg]
      rcases he i (hT hi) j (hT hj) hg with h|h|h <;> rw [mark_yes h] <;> linarith
    · rw [mark_no hg]
      exact add_nonneg (add_nonneg h1 h2) h3
  refine (sum_le_sum fun i hi => sum_le_sum (hx i hi)).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => mark (H j i))]
  linarith only [hn,hn']

theorem rare_empty [Fintype I] (h : Hits G d) (hs : VoidSet G S) :
    (#S : ℝ) < d * size I := by
  by_contra! hw
  obtain ⟨x,hx,y,hy,hxy⟩ := h S hw
  exact hs x hx y hy hxy

theorem rare_cheap [Fintype I] (h : Hits G d) (hc : Cheap G S a)
    (hs : ∀ ⦃x y⦄, G x y → G y x) (hl : ∀ x, ¬G x x) (ha : 0 ≤ a) :
    (#S : ℝ) ≤ (1+a) * (d * size I) := by
  obtain ⟨U,_,hu,he⟩ := hc.large hs hl
  exact he.trans (mul_le_mul_of_nonneg_left (rare_empty h hu).le (by positivity))

end Octa

/- Control of vertices with large inclusion probability. -/

namespace Octa

variable {I L : Type} [Fintype L] [Nonempty L] {U X : L → Point I} {G : RelOn I} {t δ : ℝ}

def RareStars (G : RelOn I) (U : L → Point I) (δ : ℝ) :=
  ∀ ⦃x y b⦄, Star G x y b →
    uni (fun l => mark (U l b = true ∧ U l x = true ∧ U l y = true)) ≤ δ

theorem hits_star (h : Hits (OK G U) δ) : RareStars G U δ := by
  intro x y b hs
  rw [uni_mark,div_le_iff₀ (size_pos L)]
  refine (rare_empty h ?_).le
  intro i hi j hj hk
  obtain ⟨hb,hx,hy⟩ := (mem_filter.mp hi).2
  obtain ⟨_,hx',hy'⟩ := (mem_filter.mp hj).2
  exact hk ⟨x,y,b,hs,hx,hy,hx',hy',Or.inl hb⟩

def heavy (G : RelOn I) (U : L → Point I) (t : ℝ) : RelOn I :=
  fun i j => G i j ∧ t < moment (bitAt U i) (bitAt U j)

theorem few_heavy (hr : RareStars G U δ) (ht : 0 < t) (hd : 0 ≤ δ) (hdt : δ < t^2)
    (i : I) (S : Finset I) : (#(out (heavy G U t) S i) : ℝ) ≤ 1 / (t^2-δ) := by
  let f := fun j (l : L) => mark (U l i = true ∧ U l j = true)
  refine sparse_events _ f ?_ ?_ ?_ ht hd hdt
  · intro j hj
    simp only [f,mark_and]
    exact (mem_filter.mp hj).2.2.le
  · intro j _
    exact uni_le fun l => by
      unfold f
      rcases mark_bit (U l i = true ∧ U l j = true) with h|h <;> simp [h]
  · intro j hj k hk hne
    refine (uni_mono ?_).trans (hr (x := j) (y := k) (b := i)
      ⟨hne,(mem_filter.mp hj).2.1,(mem_filter.mp hk).2.1⟩)
    intro l
    unfold f
    rw [← mark_and]
    exact mark_mono fun h => ⟨h.1.1,h.1.2,h.2.2⟩

def busy [Fintype I] (U : L → Point I) (t : ℝ) : Finset I :=
  univ.filter fun i => 1/4 + 2*t < uni (bitAt U i)

theorem cheap_busy [Fintype I] (ha : ∀ l, U l ≤ X l) (hf : Fair X)
    (hr : RareStars G U δ) (hl : ∀ i, ¬G i i)
    (ht : 0 < t) (hd : 0 ≤ δ) (hdt : δ < t^2) :
    Cheap G (busy U t) (1/(t^2-δ) + 2*(1/t^2)) := by
  refine split_cheap (F := heavy G U t)
    (H := fun i j => t < -moment (bitAt U i) (centered X j)) ?_
    (fun i _ => few_heavy hr ht hd hdt i _) ?_
  · intro i hi j hj hg
    have hne : i ≠ j := by rintro rfl; exact hl i hg
    rcases edge_split ha hf hne (mem_filter.mp hi).2 (mem_filter.mp hj).2 with he|he
    · exact Or.inl ⟨hg,he⟩
    · exact Or.inr he
  · intro i _
    exact few_corr hf U i _ ht fun _ hj => (mem_filter.mp hj).2

theorem mask_limit [Fintype I] [Nonempty I]
    (ha : ∀ l, U l ≤ X l) (hf : Fair X)
    (hr : RareStars G U δ) (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    {ε : ℝ} (hg : Hits G ε)
    (ht : 0 < t) (hd : 0 ≤ δ) (hdt : δ < t^2) :
    uni (fun l => uni fun i => bitAt U i l) ≤
      1/4 + 2*t + ε*(1 + 2/t^2 + 1/(t^2-δ)) := by
  have hc := cheap_busy ha hf hr hl ht hd hdt
  have hx := rare_cheap hg hc hs hl (by have := sub_pos.mpr hdt; positivity)
  have hy (i : I) : uni (bitAt U i) ≤ (1/4+2*t) + mark (i ∈ busy U t) := by
    by_cases hi : i ∈ busy U t
    · rw [mark_yes hi]
      exact (uni_le fun _ => mark_le _).trans (le_add_of_nonneg_left (by positivity))
    · rw [mark_no hi,add_zero]
      exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [uni_swap (fun l i => bitAt U i l)]
  refine (uni_mono hy).trans ?_
  rw [uni_add,uni_const,uni_mem]
  apply add_le_add_right
  rw [fraction,div_le_iff₀ (size_pos I)]
  exact hx.trans_eq (by ring)

theorem ok_limit [Fintype I] [Nonempty I]
    (ha : ∀ l, U l ≤ X l) (hf : Fair X)
    (hk : Hits (OK G U) δ) (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    (hg : Hits G δ) (ht : 0 < t) (hd : 0 ≤ δ) (hdt : δ < t^2) :
    uni (fun l => uni fun i => bitAt U i l) ≤
      1/4 + 2*t + δ*(1 + 2/t^2 + 1/(t^2-δ)) :=
  mask_limit ha hf (hits_star hk) hs hl hg ht hd hdt

end Octa

namespace Octa

variable {I L : Type} [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]
    {G : RelOn I} {U X : L → Point I} {t x : ℝ}

def remnant (U : L → Point I) (t : ℝ) (i : I) :=
  max (uni (bitAt U i) - (1/4+2*t)) 0

omit [Nonempty I] [Nonempty L] in
theorem remnant_step (U : L → Point I) {t : ℝ} (i : I) :
    remnant U t i ≤ t/4 * mark (i ∈ busy U t) + remnant U (9/8*t) i := by
  unfold remnant
  by_cases hi : i ∈ busy U t
  · have h := le_max_left (uni (bitAt U i) - (1/4+2*(9/8*t))) 0
    rw [mark_yes hi,mul_one]
    have h' := (mem_filter.mp hi).2
    rw [max_eq_left (sub_nonneg.mpr h'.le)]
    linarith only [h]
  · have h : uni (bitAt U i) ≤ 1/4+2*t :=
      le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [max_eq_right (sub_nonpos.mpr h),mark_no hi,mul_zero,zero_add]
    exact le_max_right _ _

theorem busy_fraction (ha : ∀ l, U l ≤ X l) (hf : Fair X)
    (hr : RareStars G U (2*x^2)) (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    (hg : Hits G (x^2)) (hx : 0 < x) (ht : 2*x ≤ t) (ht' : t < 3/8) :
    fraction (busy U t) ≤ 17/4 * (x^2/t^2) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hr' : 4*x^2 ≤ t^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) ht 2]
  have hdt : 2*x^2 < t^2 := by linarith only [hr',sq_pos_of_pos hx]
  have h₁ : 1/(t^2-2*x^2) ≤ 2/t^2 := by
    rw [div_le_div_iff₀ (sub_pos.mpr hdt) (by positivity)]
    linarith only [hr']
  have h₂ : 1 ≤ (1/4)/t^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le ht'.le 2]
  have hc := cheap_busy ha hf hr hl hp (by positivity) hdt
  have hv := rare_cheap hg hc hs hl (by have := sub_pos.mpr hdt; positivity)
  rw [fraction,div_le_iff₀ (size_pos I)]
  refine hv.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (size_nn I)
  have hh : 1 + (1/(t^2-2*x^2) + 2*(1/t^2)) ≤ (17/4)/t^2 := by
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg x)).trans_eq (by ring)

theorem remnant_bound (ha : ∀ l, U l ≤ X l) (hf : Fair X)
    (hr : RareStars G U (2*x^2)) (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    (hg : Hits G (x^2)) (hx : 0 < x) (ht : 2*x ≤ t) (k : ℕ) (hk : 3/8 ≤ (9/8)^k*t) :
    uni (remnant U t) ≤ 10*x^2/t := by
  induction k generalizing t
  all_goals
    have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
    by_cases hh : 3/8 ≤ t
    · refine uni_le fun i => ?_
      have hq : uni (bitAt U i) ≤ 1 := uni_le fun _ => mark_le _
      unfold remnant
      apply max_le _ (by positivity)
      exact le_trans (by linarith only [hh,hq] : _ ≤ (0:ℝ)) (by positivity)
  · simp only [pow_zero,one_mul] at hk
    exact (hh hk).elim
  · rename_i n ih
    rw [pow_succ,mul_assoc] at hk
    have h := ih (t := 9/8*t) (by linarith only [ht,hp]) hk
    have he := busy_fraction ha hf hr hs hl hg hx ht (lt_of_not_ge hh)
    refine (uni_mono (remnant_step U (t:=t))).trans ?_
    rw [uni_add,uni_mul,uni_mem]
    refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) h).trans ?_
    field_simp
    nlinarith [sq_nonneg x]

theorem sharp_mask (ha : ∀ l, U l ≤ X l) (hf : Fair X)
    (hr : RareStars G U (2*x^2)) (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    (hg : Hits G (x^2)) (hx : 0 < x) :
    uni (fun l => uni fun i => bitAt U i l) ≤ 1/4 + 9*x := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((3/8)/(2*x)) (by norm_num : (1:ℝ) < 9/8)
  have h := remnant_bound ha hf hr hs hl hg hx le_rfl k ((div_lt_iff₀ (by positivity)).mp hk).le
  have hh (i : I) : uni (bitAt U i) ≤ 1/4 + 2*(2*x) + remnant U (2*x) i := by
    unfold remnant
    linarith only [le_max_left (uni (bitAt U i) - (1/4+2*(2*x))) 0]
  rw [uni_swap (fun l i => bitAt U i l)]
  refine (uni_mono hh).trans ?_
  rw [uni_add,uni_const]
  exact (add_le_add le_rfl h).trans_eq (by field_simp; ring)

end Octa

/- Two stars and an independent-set bound in the actual graph. -/

namespace Octa

open SimpleGraph

variable {V L I : Type} {F : SimpleGraph V}

theorem pattern_forces {f : Fin 3 → Fin 2 → V} (h : Pattern F.Adj f) : ¬ K222.Free F := by
  let a : K222 →g F := ⟨fun x => f x.1 x.2,by
    intro x y he
    exact h.cross (show x.1 ≠ y.1 from he) _ _⟩
  intro hF
  refine hF ⟨⟨a,?_⟩⟩
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  change f i s = f j t at he
  by_cases hn : i=j
  · subst j
    have hne := h.sep i
    fin_cases s <;> fin_cases t
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  · exact ((h.cross hn s t).ne he).elim

def side (F : SimpleGraph V) (a : L → V) : RelOn L := fun i j => F.Adj (a i) (a j)

theorem side_symm {a : L → V} {i j : L} (h : side F a i j) : side F a j i :=
  SimpleGraph.Adj.symm h

theorem side_loop (F : SimpleGraph V) (a : L → V) (i : L) : ¬side F a i i :=
  fun h => (show F.Adj (a i) (a i) from h).ne rfl

def splitSix (p q r x y b : V) (i : Fin 3) (s : Fin 2) : V :=
  if i = 0 then (if s = 0 then p else q)
  else if i = 1 then (if s = 0 then x else y)
  else if s = 0 then r else b

theorem two_stars {p q r x y b : V} (hpq : p ≠ q) (hxy : x ≠ y)
    (hrp : F.Adj r p) (hrq : F.Adj r q) (hbx : F.Adj b x) (hby : F.Adj b y)
    (hpx : F.Adj p x) (hpy : F.Adj p y) (hpb : F.Adj p b)
    (hqx : F.Adj q x) (hqy : F.Adj q y) (hqb : F.Adj q b)
    (hrx : F.Adj r x) (hry : F.Adj r y) (hrb : F.Adj r b) :
    ¬ K222.Free F := by
  apply pattern_forces (f := splitSix p q r x y b)
  constructor
  · intro i
    fin_cases i <;> simp [splitSix,hpq,hxy,hrb.ne]
  · intro i j hn s t
    fin_cases i <;> fin_cases j <;> simp [splitSix] at hn ⊢
    all_goals split_ifs <;> first | assumption | exact SimpleGraph.Adj.symm (by assumption)

variable [Fintype L] [Nonempty L] {a : L → V} {b : I → V} {U X : L → Point I} {δ ε t : ℝ}

theorem rare_in_graph (hF : K222.Free F) (ha : Injective a) (hb : Injective b)
    (he : ∀ l i, U l i = true → F.Adj (a l) (b i)) (hg : Hits (side F a) δ) :
    RareStars (side F b) U (2 * δ) := by
  intro x y w hw
  let S := univ.filter (fun l => U l w = true ∧ U l x = true ∧ U l y = true)
  have hs (l : L) (hl : l ∈ S) :
      F.Adj (a l) (b w) ∧ F.Adj (a l) (b x) ∧ F.Adj (a l) (b y) := by
    obtain ⟨hz,hx,hy⟩ := (mem_filter.mp hl).2
    exact ⟨he _ _ hz,he _ _ hx,he _ _ hy⟩
  have hc : Cheap (side F a) S 1 := by
    intro T ht hn
    obtain ⟨r,hr⟩ := hn
    refine ⟨r,hr,?_⟩
    norm_cast
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hq
    obtain ⟨hpb,hpx,hpy⟩ := hs p (ht h₁)
    obtain ⟨hqb,hqx,hqy⟩ := hs q (ht h₃)
    obtain ⟨hrb,hrx,hry⟩ := hs r (ht hr)
    exact two_stars (F := F) (ha.ne hpq) (hb.ne hw.1) h₂ h₄ hw.2.1 hw.2.2
      hpx hpy hpb hqx hqy hqb hrx hry hrb hF
  rw [uni_mark,div_le_iff₀ (size_pos L)]
  exact (rare_cheap hg hc (fun _ _ he' => side_symm he') (side_loop _ _) zero_le_one).trans_eq
    (by ring)

theorem masked_graph_limit [Fintype I] [Nonempty I]
    (hF : K222.Free F) (ha : Injective a) (hb : Injective b)
    (he : ∀ l i, U l i = true → F.Adj (a l) (b i))
    (hg : Hits (side F a) δ) (hh : Hits (side F b) ε)
    (hx : ∀ l, U l ≤ X l) (hf : Fair X)
    (ht : 0 < t) (hd : 0 ≤ δ) (hdt : 2*δ < t^2) :
    uni (fun l => uni fun i => bitAt U i l) ≤
      1/4 + 2*t + ε*(1 + 2/t^2 + 1/(t^2-2*δ)) :=
  mask_limit hx hf (rare_in_graph hF ha hb he hg) (fun _ _ he' => side_symm he')
    (side_loop _ _) hh ht (by positivity) hdt

end Octa

/- Finite monotone coupling by Hall's theorem. -/

namespace Octa

variable {L I : Type} [Fintype L] [Nonempty L] [Fintype I] {U : L → Point I}

theorem fair_bits : Fair (id : Point I → Point I) := by
  constructor
  · intro i
    exact (uni_coord (id : Bool → Bool) i).trans rate_bool
  · intro i j h
    let f := fun x : Point I => mark (x i = true) * mark (x j = true)
    change uni f = 1/4
    rw [← uni_refresh i]
    have he (x : Point I) :
        uni (fun b => f (update x i b)) = (1/2)*mark (x j = true) := by
      simp only [f,update_self,update_of_ne h.symm]
      rw [mul_comm (1/2:ℝ)]
      simp only [mul_comm _ (mark (x j = true))]
      rw [uni_mul]
      exact congrArg (fun a => mark (x j = true)*a) rate_bool
    simp only [he,uni_mul]
    have hh : uni (fun x : Point I => mark (x j = true)) = 1/2 :=
      (uni_coord (id : Bool → Bool) j).trans rate_bool
    rw [hh]; norm_num

omit [Nonempty L] in
theorem fair_uniform {X : L → Point I}
    (h : ∀ f : FieldOn I, uni (fun l => f (X l)) = uni f) : Fair X := by
  constructor
  · intro i
    exact (h (bitAt id i)).trans (fair_bits.half i)
  · intro i j hn
    exact (h fun x => bitAt id i x * bitAt id j x).trans (fair_bits.pair hn)

def admissible (U : L → Point I) (z : L × Point I) : Finset (L × Point I) :=
  univ.filter fun w => U z.1 ≤ w.2

theorem Hall_fair (hd : Dominated (1/2) U) (S : Finset (L × Point I)) :
    #S ≤ #(S.biUnion (admissible U)) := by
  let H : Family I := {x | ∃ z ∈ S, U z.1 ≤ x}
  have hH : Upper H := by
    rintro x y ⟨z,hz,hx⟩ h
    exact ⟨z,hz,hx.trans h⟩
  have h₁ : fraction S ≤ uni (fun l => flag H (U l)) := by
    rw [← uni_mem]
    refine (uni_mono (g := fun z : L × Point I => flag H (U z.1))
      (fun z => mark_mono fun hz => ⟨z,hz,le_rfl⟩)).trans_eq ?_
    rw [uni_prod]
    simp only [uni_const]
  have h₂ : mass (1/2) (flag H) ≤ fraction (S.biUnion (admissible U)) := by
    rw [mass_half,← uni_mem]
    have h₃ : uni (flag H) = uni (fun z : L × Point I => flag H z.2) := by
      rw [uni_prod_rev (A := L) (B := Point I)]
      simp only [uni_const]
    rw [h₃]
    refine uni_mono fun z => mark_mono ?_
    rintro ⟨w,hw,hz⟩
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have h := h₁.trans ((hd _ hH).trans h₂)
  rw [fraction,fraction,div_le_div_iff_of_pos_right (size_pos _)] at h
  exact_mod_cast h

theorem fair_extension (hd : Dominated (1/2) U) :
    ∃ X : L × Point I → Point I, Fair X ∧ ∀ z, U z.1 ≤ X z := by
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (admissible U)).mp (Hall_fair hd)
  let e : Equiv.Perm (L × Point I) := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  refine ⟨fun z => (e z).2,fair_uniform ?_,fun z => (mem_filter.mp (ha z)).2⟩
  intro g
  rw [uni_perm e (fun z => g z.2),uni_prod_rev]
  simp only [uni_const]

variable [Nonempty I] {G : RelOn I} {t δ ε p : ℝ}

theorem dominated_limit (hd : Dominated p U) (hp : Prob p) (hp' : p ≤ 1/2)
    (hr : RareStars G U δ) (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    (hg : Hits G ε) (ht : 0 < t) (hδ : 0 ≤ δ) (hdt : δ < t^2) :
    uni (fun l => uni fun i => bitAt U i l) ≤
      1/4 + 2*t + ε*(1 + 2/t^2 + 1/(t^2-δ)) := by
  have hh : Dominated (1/2) U := fun H hH => (hd H hH).trans
    (avg_mono_bias hp (show Prob (1/2) by constructor <;> norm_num) hp' hH.mono univ le_rfl)
  obtain ⟨X,hx,hu⟩ := fair_extension hh
  let V := fun z : L × Point I => U z.1
  have hv : RareStars G V δ := by
    intro i j k hk
    rw [uni_prod]
    simp only [V,uni_const]
    exact hr hk
  have h := mask_limit (U := V) hu hx hv hs hl hg ht hδ hdt
  rw [uni_prod] at h
  simpa only [bitAt,V,uni_const] using h

end Octa

namespace Octa

open SimpleGraph

variable {L I V : Type} [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
    {G : RelOn I} {U : L → Point I} {x p : ℝ}

/-- The label is a subset of a random set whose individual inclusion bits
are fair and pairwise independent. Extra randomness is allowed. -/
def SubFair (U : L → Point I) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (X : L × M → Point I),
    Fair X ∧ ∀ z, U z.1 ≤ X z

omit [Nonempty I] in
theorem Dominated.subFair (hd : Dominated p U) (hp : Prob p) (hp' : p ≤ 1/2) :
    SubFair U := by
  have hh : Dominated (1/2) U := fun H hH => (hd H hH).trans
    (avg_mono_bias hp (show Prob (1/2) by constructor <;> norm_num) hp' hH.mono univ le_rfl)
  obtain ⟨X,hx,hu⟩ := fair_extension hh
  exact ⟨Point I,inferInstance,inferInstance,X,hx,hu⟩

def crossRate (U : L → Point I) := uni (fun l => uni fun i => bitAt U i l)

theorem subfair_rate (hd : SubFair U) (hr : RareStars G U (2*x^2))
    (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    (hg : Hits G (x^2)) (hx : 0 < x) :
    crossRate U ≤ 1/4+9*x := by
  obtain ⟨M,inst,hne,X,hf,hu⟩ := hd
  let W := fun z : L × M => U z.1
  have hw : RareStars G W (2*x^2) := by
    intro i j k hk
    rw [uni_prod]
    simp only [W,uni_const]
    exact hr hk
  have h := sharp_mask (U := W) hu hf hw hs hl hg hx
  rw [uni_prod] at h
  simpa only [crossRate,bitAt,W,uni_const] using h

theorem subfair_ok (hd : SubFair U) (hk : Hits (OK G U) (x^2))
    (hs : ∀ ⦃i j⦄, G i j → G j i) (hl : ∀ i, ¬G i i)
    (hg : Hits G (x^2)) (hx : 0 < x) :
    crossRate U ≤ 1/4+9*x := by
  apply subfair_rate hd _ hs hl hg hx
  intro i j k h
  exact (hits_star hk h).trans (by linarith only [sq_nonneg x])

omit [Nonempty L] in
theorem hits_side [Finite V] {F : SimpleGraph V} {a : L → V} (ha : Injective a)
    (h : (F.indepNum : ℝ) < x * size L) : Hits (side F a) x := by
  intro S hs
  by_contra! he
  have ht : F.IsIndepSet (S.map ⟨a,ha⟩) := by
    intro u hu v hv _ h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact he i hi j hj h
  have hS := ht.card_le_indepNum
  rw [card_map] at hS
  exact (h.trans_le hs).not_ge (Nat.cast_le.mpr hS)

theorem masked_octahedron [Finite V] {F : SimpleGraph V} {a : L → V} {b : I → V}
    (hF : K222.Free F) (ha : Injective a) (hb : Injective b)
    (he : ∀ l i, U l i = true → F.Adj (a l) (b i))
    (hd : SubFair U) (hx : 0 < x)
    (hg : (F.indepNum : ℝ) < x^2 * size L) (hh : (F.indepNum : ℝ) < x^2 * size I) :
    crossRate U ≤ 1/4+9*x :=
  subfair_rate hd (rare_in_graph hF ha hb he (hits_side ha hg))
    (fun _ _ he' => side_symm he') (side_loop _ _) (hits_side hb hh) hx

end Octa

/- The upper bound in the restricted class. -/

namespace Octa

variable {I : Type} [Fintype I] {G : RelOn I} {δ d c x : ℝ}

theorem Robust.hits (h : Robust G δ) : Hits G (3*δ) := by
  obtain ⟨H,_,hh,_,hr⟩ := h.lift (M := Unit)
  intro S hs
  have he : 3*δ * size (I × Unit) ≤ (#(S ×ˢ (univ : Finset Unit)) : ℝ) := by
    simpa [size,size_prod,Fintype.card_prod] using hs
  obtain ⟨i,hi,j,hj,hg⟩ := hr _ he
  exact ⟨i.1,(mem_product.mp hi).1,j.1,(mem_product.mp hj).1,hh hg⟩

theorem Hits.raise {α : Type} [Fintype α] {H : RelOn α} (h : Hits H δ) (hle : δ ≤ c) :
    Hits H c := fun S hs => h S ((mul_le_mul_of_nonneg_right hle (size_nn α)).trans hs)

/-- A coefficient obtained by the two equal sides, with a mask contained in a
pairwise independent fair random set. The coefficient counts only cross edges. -/
def Feasible (d δ : ℝ) : Prop := ∃ (I L : Type) (_ : Fintype I) (_ : Fintype L)
    (_ : Nonempty I) (_ : Nonempty L) (G : RelOn I) (U : L → Point I),
    Robust G δ ∧ SubFair U ∧ Hits (OK G U) δ ∧ 4*d ≤ crossRate U

theorem Feasible.mono {d' : ℝ} (h : Feasible d δ) (hh : d' ≤ d) :
    Feasible d' δ := by
  obtain ⟨I,L,fi,fl,hi,hl,G,U,hg,hd,hk,hr⟩ := h
  exact ⟨I,L,fi,fl,hi,hl,G,U,hg,hd,hk,(mul_le_mul_of_nonneg_left hh (by norm_num)).trans hr⟩

theorem Feasible.witness (h : Feasible d δ) (hδ : 0 < δ) (hc : 3*δ ≤ c)
    (hδ' : 3*δ ≤ 1) (N : ℕ) : Witness d c N := by
  obtain ⟨I,L,fi,fl,hi,hl,G,U,hg,_,hk,hr⟩ := h
  have he : uni (fun l => uni (fun i => mark (U l i = true))) = (2*crossRate U)/2 :=
    (show crossRate U = 2*crossRate U/2 by ring)
  exact balanced_lift hg hk he (by linarith only [hr]) hc hδ hδ' N

theorem Feasible.bound (h : Feasible d δ) (hδ : 0 < δ) (hx : 0 < x) (he : 3*δ ≤ x^2) :
    4*d ≤ 1/4+9*x := by
  obtain ⟨I,L,fi,fl,hi,hl,G,U,hg,hd,hk,hr⟩ := h
  exact hr.trans (subfair_ok hd (hk.raise (by linarith only [hδ,he])) hg.sparse.symm
      hg.sparse.loop (hg.hits.raise he) hx)

theorem upper_asymptotic (h : ∀ δ, 0 < δ → 3*δ ≤ 1 → Feasible d δ) : d ≤ 1/16 := by
  by_contra! hd
  let x := min ((4*d-1/4)/10) 1
  have hx : 0 < x := lt_min (by linarith only [hd]) zero_lt_one
  have hx' : x ≤ 1 := min_le_right _ _
  have hδ : 0 < x^2/3 := by positivity
  have hδ' : 3*(x^2/3) ≤ 1 := by linarith only [pow_le_pow_left₀ hx.le hx' 2]
  have he := (h _ hδ hδ').bound hδ hx (by linarith)
  have hw : x ≤ (4*d-1/4)/10 := min_le_left _ _
  linarith only [hw,he,hx]

end Octa

/- A mixture that attains the endpoint. -/

namespace Octa

variable {L I : Type} [Fintype L] [Nonempty L] [Fintype I] {G : RelOn I} {U : L → Point I}
  {δ : ℝ} {k : ℕ}

abbrev Extra (L I : Type) (k : ℕ) := Option (Fin k) × Point I × L

def boost (k : ℕ) (U : L → Point I) : Extra L I k → Point I
  | (none,x,_) => x
  | (some _,_,l) => U l

theorem uni_option (f : Option (Fin k) → ℝ) :
    uni f = (f none + ∑ i, f (some i)) / (k+1:ℝ) := by
  simp [uni,size,Fintype.sum_option,Fintype.card_option]

theorem boost_uni (k : ℕ) (U : L → Point I) (f : FieldOn I) :
    uni (fun z => f (boost k U z)) = (uni f + k*uni (fun l => f (U l))) / (k+1:ℝ) := by
  rw [uni_prod,uni_option]
  simp only [boost,uni_prod (A := Point I) (B := L),uni_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem boost_dom (k : ℕ) (hd : Dominated (1/2) U) :
    Dominated (1/2) (boost k U) := by
  intro H hh
  have he := hd H hh
  rw [mass_half] at he
  rw [boost_uni,mass_half,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)]

theorem boost_hits (hh : Hits (OK G U) δ) (hd : 0 < δ) (hk : 1 ≤ δ * (k+1:ℝ)) :
    Hits (OK G (boost k U)) (2*δ) := by
  intro S hs
  by_contra! hn
  let w := fun j (x : Point I) (l : L) => mark ((j,x,l) ∈ S)
  have h₁ (j : Fin k) (x : Point I) : uni (w (some j) x) ≤ δ := by
    have he : VoidSet (OK G U) (univ.filter fun l => (some j,x,l) ∈ S) := by
      intro l hl m hm
      exact hn (some j,x,l) (mem_filter.mp hl).2 (some j,x,m) (mem_filter.mp hm).2
    unfold w
    rw [uni_mark,div_le_iff₀ (size_pos L)]
    exact (rare_empty hh he).le
  have h₂ := sum_le_sum (s := univ) fun j _ => uni_le (h₁ j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  have h₀ : uni (fun x => uni (w none x)) ≤ 1 :=
    uni_le fun _ => uni_le fun _ => mark_le _
  have hS : 2*δ ≤ uni (fun z => mark (z ∈ S)) := by
    rw [uni_mem,fraction,le_div_iff₀ (size_pos _)]
    exact hs
  rw [uni_prod,uni_option] at hS
  simp only [uni_prod (A := Point I) (B := L)] at hS
  rw [le_div_iff₀ (by positivity)] at hS
  unfold w at h₀ h₂
  linarith only [h₀,h₂,hS,hd,hk]

theorem fair_cross [Nonempty I] :
    uni (fun x : Point I => uni (fun i => mark (x i = true))) = 1/2 := by
  rw [uni_swap]
  have he (i : I) : uni (fun x : Point I => mark (x i = true)) = 1/2 :=
    (uni_coord (id : Bool → Bool) i).trans rate_bool
  simp only [he,uni_const]

theorem boost_rate [Nonempty I]
    (he : uni (fun l => uni fun i => mark (U l i = true)) = (k : ℝ)/(2*k+1)/2) :
    uni (fun z => uni fun i => mark (boost k U z i = true)) =
      ((k:ℝ)+1)/(2*k+1)/2 := by
  rw [boost_uni k U (fun x => uni fun i => mark (x i = true)),fair_cross,he]
  field_simp
  ring

end Octa

namespace Octa

variable {δ d c : ℝ} {k : ℕ}

theorem integer_rate (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ k : ℕ, Bias (rate (takeBit k)) ∧ rate (takeBit k) < 1/2 ∧
    1 ≤ (c/6)*(k+1:ℝ) ∧ 4*(1/16+c/208) ≤ ((k:ℝ)+1)/(2*k+1)/2 := by
  let k := ⌊6/c⌋₊
  have h₁ : (k:ℝ) ≤ 6/c := Nat.floor_le (by positivity)
  have h₂ : 6/c < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hc] at h₁
  rw [div_lt_iff₀ hc] at h₂
  have h₃ : 1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ hc
    linarith only [h₂,hc']
  have h₄ : 0 < 2*(k:ℝ)+1 := by positivity
  refine ⟨k,?_⟩
  rw [takeBit_rate]
  refine ⟨⟨(le_div_iff₀ h₄).mpr ?_,(div_le_iff₀ h₄).mpr ?_⟩,(div_lt_iff₀ h₄).mpr ?_,
    ?_,?_⟩
  · linarith only [h₃]
  · linarith
  · linarith
  · linarith only [h₂]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ h₄]
    linarith only [h₁,hc']

theorem boost_feasible {I L : Type} [Fintype I] [Fintype L] [Nonempty I] [Nonempty L]
    {U : L → Point I} {G : RelOn I} (hr : Robust G (c/3))
    (hd : 0 < c/6) (hk : 1 ≤ (c/6)*(k+1:ℝ)) (hH : Hits (OK G U) (c/6))
    (hD : Dominated (1/2) U)
    (hR : uni (fun l => uni fun i => mark (U l i = true)) = (k:ℝ)/(2*k+1)/2)
    (hq : 4*d ≤ ((k:ℝ)+1)/(2*k+1)/2) : Feasible d (c/3) := by
  have hB := boost_dom k hD
  refine ⟨I,Extra L I k,inferInstance,inferInstance,inferInstance,inferInstance,G,boost k U,
    hr,hB.subFair prob_half le_rfl,(boost_hits hH hd hk).raise (by linarith only [hd]),?_⟩
  exact hq.trans_eq (boost_rate hR).symm

theorem boosted_profile {D I : Type} [Fintype D] [Nonempty D] [Fintype I] [Nonempty I]
    {γ : ℝ} {G : RelOn I}
    (v : I → Point D) (hr : Robust G (c/3)) (hv : Balanced v)
    (ha : ∀ ⦃i j⦄, G i j → Apart γ (v i) (v j))
    (hw : Bound (rate (takeBit k)) γ (c/6))
    (hp : Bias (rate (takeBit k))) (hp' : rate (takeBit k) < 1/2)
    (hd : 0 < c/6) (hk : 1 ≤ (c/6)*(k+1:ℝ))
    (hq : 4*d ≤ ((k:ℝ)+1)/(2*k+1)/2) : Feasible d (c/3) := by
  let U := screen v (takeBit k)
  have hU : Dominated (rate (takeBit k)) U := screen_dom v _
  have hD : Dominated (1/2) U := fun H hH => (hU H hH).trans
    (avg_mono_bias hp.prob prob_half hp'.le hH.mono univ le_rfl)
  have hH := hw G U hr.sparse.thin hU (screen_rare v (takeBit k) ha)
  have hR := screen_density v (takeBit k) hv
  rw [takeBit_rate] at hR
  exact boost_feasible hr hd hk hH hD hR hq

theorem finite_endpoint (hc : 0 < c) (hc' : c ≤ 1) : Feasible (1/16+c/208) (c/3) := by
  obtain ⟨k,hp,hp',hk,hq⟩ := integer_rate hc hc'
  have hd : 0 < c/6 := by positivity
  have he : 0 < c/3 := by positivity
  obtain ⟨γ,hg,hw⟩ := profile_bound hp hp' hd
  obtain ⟨D,fd,nd,hs⟩ := many_bits hg he
  obtain ⟨m,hm,G,ha,hr⟩ := robust_lift (cube_hits hg he hs) (fun _ _ => apart_symm)
    he (by linarith only [hc'])
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let v : Point D × Fin m → Point D := Prod.fst
  have hv : Balanced v := by
    intro i
    rw [uni_prod]
    simp only [uni_const,v]
    exact cube_balanced i
  exact boosted_profile v hr hv ha (@hw) hp hp' hd hk hq

/-- Exact optimum of the restricted cross-edge construction. -/
theorem mask_optimum :
    (∀ δ, 0 < δ → 3*δ ≤ 1 → Feasible d δ) ↔ d ≤ 1/16 := by
  refine ⟨upper_asymptotic,?_⟩
  intro h δ hd hd'
  have he := finite_endpoint (by positivity : 0 < 3*δ) hd'
  rw [show 3*δ/3 = δ by ring] at he
  exact he.mono (by linarith only [h,hd])

/-- In the original graph problem the coefficient 1/16 is attained and
exceeded by a positive multiple of the allowed independence ratio. -/
theorem density_linear (hc : 0 < c) (hc' : c ≤ 1) (N : ℕ) :
    Witness (1/16+c/208) c N :=
  (finite_endpoint hc hc').witness (by positivity) (by linarith) (by linarith) N

end Octa

namespace Octa

/-- An unconditional quantitative result, with the same forbidden graph
as in the Formal Conjectures catalogue and ordinary unordered edge count. -/
theorem octahedron_finite (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ F : SimpleGraph (Fin n), Erdos579.octahedron.Free F ∧
      (1/16+c/208) * (n : ℝ)^2 ≤ F.edgeFinset.card ∧ (F.indepNum : ℝ) < c*n :=
  density_linear hc hc' N

end Octa
