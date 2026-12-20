/-
Erdős 614. The first three savings for k ≥ 57.
Tanmay Patil with OpenAI Codex, December 2026. MIT license.
See THREE.md for a proof outline, sources and verification.
-/
import LocalStars

/-!
# The local-star minimum through the third saving

Stars614.through_three gives the exact minimum on graphs with n vertices when
k ≥ 57 and k+2 ≤ n ≤ 3k-1. From the baseline in LocalStars, subtract one
at each of n = 2k+1, n = ⌈5k/2⌉ and n = 3k-1. The first range with a
two-edge saving is in second_interval. The endpoint is in third_correction.

The only local dependency is LocalStars.lean in this directory.
-/

/-! ## Parity with one or two prescribed omissions -/

open Finset
namespace Stars614.Cycles
variable {α β : Type} [DecidableEq α]
  {F : β → Finset α} {L M X Y Z P : Finset α} {T : Finset β}

/-- Each edge has two ends, possibly after contracting the distinguished set. -/
def Double (F : β → Finset α) (T : Finset β) (L : Finset α) : Prop :=
  ∀ D ⊆ L, (∑ t ∈ T, #(D ∩ F t)) = 2*#D

def Balanced (F : β → Finset α) (T : Finset β) (D : Finset α) : Prop :=
  ∀ t ∈ T, #(D ∩ F t) % 2 = 0

theorem Double.sub (h : Double F T L) (hm : M ⊆ L) : Double F T M :=
  fun D hd => h D (hd.trans hm)

theorem Balanced.diff (h : Balanced F T X) (g : Balanced F T Y) :
    Balanced F T (delta X Y) := by
  intro t ht
  rw [← delta_inter]
  exact delta_mod ((h t ht).trans (g t ht).symm)

theorem Double.one [DecidableEq β] (h : Double F T L) (hl : #T ≤ #L) (hp : 0 < #L) :
    ∃ D ⊆ L, 0 < #D ∧ Balanced F T D := by
  have ht : 0 < #T := by
    by_contra! he
    have hh := h L Subset.rfl
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he),sum_empty] at hh
    omega
  obtain ⟨v,hv⟩ := card_pos.mp ht
  let f (D : Finset α) := (T.erase v).filter fun t => #(D ∩ F t) % 2 = 1
  have hm : #(T.erase v).powerset < #L.powerset := by
    rw [card_powerset,card_powerset,card_erase_of_mem hv]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  obtain ⟨A,hA,B,hB,hne,hab⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hm (f := f)
    (fun d _ => mem_powerset.mpr (filter_subset _ _))
  have hs := delta_sub (mem_powerset.mp hA) (mem_powerset.mp hB)
  have he (t) (ht' : t ∈ T.erase v) : #(delta A B ∩ F t)%2 = 0 := by
    have he' : t ∈ f A ↔ t ∈ f B := by rw [hab]
    simp only [f,mem_filter,ht',true_and] at he'
    rw [← delta_inter]
    exact delta_mod (by omega)
  refine ⟨delta A B,hs,delta_pos hne,?_⟩
  intro t ht'
  by_cases heq : t = v
  · subst t
    have hz : (∑ i ∈ T.erase v, #(delta A B ∩ F i)) % 2 = 0 := by
      rw [sum_nat_mod,sum_eq_zero he]
      rfl
    have hh := h (delta A B) hs
    rw [← sum_erase_add _ _ hv] at hh
    omega
  exact he t (mem_erase.mpr ⟨heq,ht'⟩)

theorem Double.three [DecidableEq β] (h : Double F T L) (hl : #T+2 ≤ #L) :
    ∃ X ⊆ L, ∃ Y ⊆ L, ∃ Z ⊆ L, Balanced F T X ∧ Balanced F T Y ∧ Balanced F T Z ∧
      0 < #X ∧ 0 < #Y ∧ 0 < #Z ∧ 0 < #(delta X Y) ∧ 0 < #(delta X Z) ∧
      0 < #(delta Y Z) ∧ 0 < #(delta (delta X Y) Z) := by
  have ht : 0 < #T := by
    by_contra! he
    have hh := h L Subset.rfl
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he),sum_empty] at hh
    omega
  obtain ⟨X,hx,hX,hx'⟩ := h.one (by omega) (by omega)
  obtain ⟨x,hx₀⟩ := card_pos.mp hX
  have hlx := card_erase_add_one (hx hx₀)
  have hs : L.erase x ⊆ L := erase_subset _ _
  obtain ⟨Y,hy,hY,hy'⟩ := (h.sub hs).one (by omega) (by omega)
  obtain ⟨y,hy₀⟩ := card_pos.mp hY
  have hly := card_erase_add_one (hy hy₀)
  have hs' : (L.erase x).erase y ⊆ L.erase x := erase_subset _ _
  obtain ⟨Z,hz,hZ,hz'⟩ := (h.sub (hs'.trans hs)).one (by omega) (by omega)
  have nx : x ∉ Y := fun he => notMem_erase _ _ (hy he)
  have n₁ : x ∉ Z := fun he => notMem_erase _ _ (hs' (hz he))
  have n₂ : y ∉ Z := fun he => notMem_erase _ _ (hz he)
  have hi : x ∈ delta X Y := mem_delta.mpr (Or.inl ⟨hx₀,nx⟩)
  exact ⟨X,hx,Y,hy.trans hs,Z,hz.trans (hs'.trans hs),hx',hy',hz',hX,hY,hZ,
    card_pos.mpr ⟨x,hi⟩,card_pos.mpr ⟨x,mem_delta.mpr (Or.inl ⟨hx₀,n₁⟩)⟩,
    card_pos.mpr ⟨y,mem_delta.mpr (Or.inl ⟨hy₀,n₂⟩)⟩,
    card_pos.mpr ⟨x,mem_delta.mpr (Or.inl ⟨hi,n₁⟩)⟩⟩

theorem odd_pair (h : Double F T L) (hx : X ⊆ L) (hb : ¬ Balanced F T X) :
    2 ≤ ∑ t ∈ T, #(X ∩ F t) % 2 := by
  unfold Balanced at hb
  push Not at hb
  obtain ⟨v,hv,hv'⟩ := hb
  have hp := single_le_sum (f := fun t => #(X ∩ F t) % 2)
    (fun t _ => Nat.zero_le _) hv
  have hs : (∑ i ∈ T, #(X ∩ F i) % 2) % 2 = 0 := by
    rw [← sum_nat_mod, h _ hx]
    omega
  omega

end Stars614.Cycles

/-! ## Counting eight membership classes -/

open Finset
namespace Stars614.Cycles
variable {α : Type} [DecidableEq α] {L X Y Z D : Finset α}

/-- The membership classes of three independent even edge sets. Each nonzero
class would have to occur if every nonempty even set weighed more than half. -/
def cell (L X Y Z : Finset α) (x y z : Bool) :=
  L.filter fun e => decide (e ∈ X) = x ∧ decide (e ∈ Y) = y ∧ decide (e ∈ Z) = z

def mass (L : Finset α) (w : α → ℕ) (D : Finset α) :=
  ∑ e ∈ L, if e ∈ D then w e else 0

def indicator (T : Finset α) (e : α) : ℕ := if e ∈ T then 1 else 0

theorem mass_card (T : Finset α) (hd : D ⊆ L) :
    mass L (indicator T) D = #(D ∩ T) := by
  have hh : D ∩ T = L.filter (fun e => e ∈ D ∧ e ∈ T) := by
    ext e
    exact ⟨fun h => mem_filter.mpr ⟨hd (mem_inter.mp h).1,mem_inter.mp h⟩,
      fun h => mem_inter.mpr (mem_filter.mp h).2⟩
  rw [hh,card_filter,mass]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ D <;> simp [he,indicator]

theorem mass_weight (P : Finset α) (hd : D ⊆ L) :
    mass L (fun e => 1 + indicator P e) D = #D + #(D ∩ P) := by
  have hh := mass_card L hd
  rw [inter_eq_left.mpr hd] at hh
  rw [← hh,← mass_card P hd,mass,mass,mass,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  by_cases he' : e ∈ D <;> simp [he',indicator,he]

def Counts (L X Y Z : Finset α) (f : Finset α → ℕ) : Prop :=
    f L = f (cell L X Y Z false false false) +
      f (cell L X Y Z true false false) +
      f (cell L X Y Z false true false) +
      f (cell L X Y Z true true false) +
      f (cell L X Y Z false false true) +
      f (cell L X Y Z true false true) +
      f (cell L X Y Z false true true) +
      f (cell L X Y Z true true true) ∧
    f X = f (cell L X Y Z true false false) +
      f (cell L X Y Z true true false) +
      f (cell L X Y Z true false true) +
      f (cell L X Y Z true true true) ∧
    f Y = f (cell L X Y Z false true false) +
      f (cell L X Y Z true true false) +
      f (cell L X Y Z false true true) +
      f (cell L X Y Z true true true) ∧
    f (delta X Y) = f (cell L X Y Z true false false) +
      f (cell L X Y Z false true false) +
      f (cell L X Y Z true false true) +
      f (cell L X Y Z false true true) ∧
    f Z = f (cell L X Y Z false false true) +
      f (cell L X Y Z true false true) +
      f (cell L X Y Z false true true) +
      f (cell L X Y Z true true true) ∧
    f (delta X Z) = f (cell L X Y Z true false false) +
      f (cell L X Y Z true true false) +
      f (cell L X Y Z false false true) +
      f (cell L X Y Z false true true) ∧
    f (delta Y Z) = f (cell L X Y Z false true false) +
      f (cell L X Y Z true true false) +
      f (cell L X Y Z false false true) +
      f (cell L X Y Z true false true) ∧
    f (delta (delta X Y) Z) = f (cell L X Y Z true false false) +
      f (cell L X Y Z false true false) +
      f (cell L X Y Z false false true) +
      f (cell L X Y Z true true true)

set_option maxHeartbeats 900000 in
theorem counts (w : α → ℕ) : Counts L X Y Z (mass L w) := by
  unfold Counts
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [mass,← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    simp only [cell,mem_filter,he,true_and,mem_delta]
    by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;> by_cases hz : e ∈ Z <;> simp [hx,hy,hz]

theorem twice_small {n : ℕ} (h : n%2 = 0) (h' : n ≤ 2) : n = 0 ∨ n = 2 := by omega

theorem degree_two {a b c d e f g h : ℕ} (ht : a+b+c+d+e+f+g+h = 2)
    (hx : b+d+f+h = 0 ∨ b+d+f+h = 2) (hy : c+d+g+h = 0 ∨ c+d+g+h = 2)
    (hz : e+f+g+h = 0 ∨ e+f+g+h = 2) :
    b%2+c%2+d%2+e%2+f%2+g%2+h%2 = 0 := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 2 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 0 ∧ c = 2 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 2 ∧ h = 0 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 2 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 2 ∧ g = 0 ∧ h = 0 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 0 ∧ c = 0 ∧ d = 2 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]
  · obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ :
      b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 2 := by omega
    rw [hb,hc,hd,he,hf,hg,hh]

theorem small_degree {a b c d e f g h : ℕ}
    (ht : 2 ≤ a+b+c+d+e+f+g+h)
    (hx : (b+d+f+h)%2 = 0) (hy : (c+d+g+h)%2 = 0) (hz : (e+f+g+h)%2 = 0) :
    b%2+c%2+d%2+e%2+f%2+g%2+h%2 + 6 ≤ 3*(a+b+c+d+e+f+g+h) := by
  by_cases hh : 3 ≤ a+b+c+d+e+f+g+h
  · have hbound := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.mod_le b 2) (Nat.mod_le c 2)) (Nat.mod_le d 2))
      (Nat.mod_le e 2)) (Nat.mod_le f 2)) (Nat.mod_le g 2)) (Nat.mod_le h 2)
    exact (Nat.add_le_add_right hbound _).trans (by omega)
  have he : a+b+c+d+e+f+g+h = 2 := by omega
  have h1 := twice_small hx (by omega)
  have h2 := twice_small hy (by omega)
  have h3 := twice_small hz (by omega)
  rw [degree_two he h1 h2 h3,he]

theorem local_count (t : Finset α) (hx : X ⊆ L) (hy : Y ⊆ L) (hz : Z ⊆ L)
    (ht : 2 ≤ #(L ∩ t)) (he : #(X ∩ t)%2 = 0) (hf : #(Y ∩ t)%2 = 0)
    (hg : #(Z ∩ t)%2 = 0) :
    #((cell L X Y Z true false false) ∩ t)%2 +
    #((cell L X Y Z false true false) ∩ t)%2 +
    #((cell L X Y Z true true false) ∩ t)%2 +
    #((cell L X Y Z false false true) ∩ t)%2 +
    #((cell L X Y Z true false true) ∩ t)%2 +
    #((cell L X Y Z false true true) ∩ t)%2 +
    #((cell L X Y Z true true true) ∩ t)%2 + 6 ≤ 3*#(L ∩ t) := by
  obtain ⟨a,b,c,_,e,_,_,_⟩ := counts (L := L) (X := X) (Y := Y) (Z := Z) (indicator t)
  have hc (i j k) : cell L X Y Z i j k ⊆ L := filter_subset _ _
  simp only [mass_card t (Subset.rfl : L ⊆ L),mass_card t hx,mass_card t hy,mass_card t hz,
    mass_card t (hc _ _ _)] at a b c e
  rw [a] at ht ⊢
  rw [b] at he
  rw [c] at hf
  rw [e] at hg
  exact small_degree ht he hf hg

end Stars614.Cycles

/-! ## An even edge set with at most half the weight -/

open Finset
namespace Stars614.Cycles

/-- If all seven nontrivial sums exceed half the total, all seven nonzero
membership classes have positive weight and none alone exceeds half. -/
theorem seven_large {a b c d e f g h t : ℕ}
    (he : t = a+b+c+d+e+f+g+h)
    (h1 : t < 2*(b+d+f+h)) (h2 : t < 2*(c+d+g+h)) (h3 : t < 2*(b+c+f+g))
    (h4 : t < 2*(e+f+g+h)) (h5 : t < 2*(b+d+e+g)) (h6 : t < 2*(c+d+e+f))
    (h7 : t < 2*(b+c+e+h)) :
    (0 < b ∧ 2*b ≤ t) ∧ (0 < c ∧ 2*c ≤ t) ∧ (0 < d ∧ 2*d ≤ t) ∧
    (0 < e ∧ 2*e ≤ t) ∧ (0 < f ∧ 2*f ≤ t) ∧ (0 < g ∧ 2*g ≤ t) ∧ (0 < h ∧ 2*h ≤ t) := by
  have p1 : a < b := by linarith only [he,h1,h3,h5,h7]
  have p2 : a < c := by linarith only [he,h2,h3,h6,h7]
  have p3 : a < d := by linarith only [he,h1,h2,h5,h6]
  have p4 : a < e := by linarith only [he,h4,h5,h6,h7]
  have p5 : a < f := by linarith only [he,h1,h3,h4,h6]
  have p6 : a < g := by linarith only [he,h2,h3,h4,h5]
  have p7 : a < h := by linarith only [he,h1,h2,h4,h7]
  have b1 : 2*b ≤ t := by omega
  have b2 : 2*c ≤ t := by omega
  have b3 : 2*d ≤ t := by omega
  have b4 : 2*e ≤ t := by omega
  have b5 : 2*f ≤ t := by omega
  have b6 : 2*g ≤ t := by omega
  have b7 : 2*h ≤ t := by omega
  exact ⟨⟨by omega,b1⟩,⟨by omega,b2⟩,⟨by omega,b3⟩,⟨by omega,b4⟩,⟨by omega,b5⟩,
    ⟨by omega,b6⟩,⟨by omega,b7⟩⟩

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {F : β → Finset α} {L M X Y Z P : Finset α} {T : Finset β}

theorem Double.branch (h : Double F T L) (hl : #L = #T+2) (ht : ∀ t ∈ T, 2 ≤ #(L ∩ F t))
    (P : Finset α) :
    ∃ D ⊆ L, 0 < #D ∧ Balanced F T D ∧ 2*(#D + #(D ∩ P)) ≤ #L + #(L ∩ P) := by
  by_contra! hn
  let w := fun e => 1 + indicator P e
  have heavy (D) (hd : D ⊆ L) (hp : 0 < #D) (he : Balanced F T D) :
      mass L w L < 2*mass L w D := by
    unfold w
    rw [mass_weight P (Subset.rfl : L ⊆ L),mass_weight P hd]
    exact hn D hd hp he
  obtain ⟨X,hx,Y,hy,Z,hz,ex,ey,ez,px,py,pz,pxy,pxz,pyz,pxyz⟩ := h.three hl.ge
  have h1 := heavy _ hx px ex
  have h2 := heavy _ hy py ey
  have h3 := heavy _ (delta_sub hx hy) pxy (ex.diff ey)
  have h4 := heavy _ hz pz ez
  have h5 := heavy _ (delta_sub hx hz) pxz (ex.diff ez)
  have h6 := heavy _ (delta_sub hy hz) pyz (ey.diff ez)
  have h7 := heavy _ (delta_sub (delta_sub hx hy) hz) pxyz ((ex.diff ey).diff ez)
  obtain ⟨u,a,b,c,d,e,f,g⟩ := counts (L := L) (X := X) (Y := Y) (Z := Z) w
  rw [a] at h1
  rw [b] at h2
  rw [c] at h3
  rw [d] at h4
  rw [e] at h5
  rw [f] at h6
  rw [g] at h7
  obtain ⟨p1,p2,p3,p4,p5,p6,p7⟩ := seven_large u h1 h2 h3 h4 h5 h6 h7
  have odd (i j k) (hp : 0 < mass L w (cell L X Y Z i j k) ∧
      2*mass L w (cell L X Y Z i j k) ≤ mass L w L) :
      2 ≤ ∑ t ∈ T, #(cell L X Y Z i j k ∩ F t)%2 := by
    have hs : cell L X Y Z i j k ⊆ L := filter_subset _ _
    have hc : 0 < #(cell L X Y Z i j k) := by
      by_contra! h0
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      simpa [mass,he] using hp.1
    exact odd_pair h hs (fun he => (heavy _ hs hc he).not_ge hp.2)
  have hsum := sum_le_sum (s := T) (fun t hv =>
    local_count (F t) hx hy hz (ht t hv) (ex t hv) (ey t hv) (ez t hv))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,h L Subset.rfl] at hsum
  have o1 := odd _ _ _ p1
  have o2 := odd _ _ _ p2
  have o3 := odd _ _ _ p3
  have o4 := odd _ _ _ p4
  have o5 := odd _ _ _ p5
  have o6 := odd _ _ _ p6
  have o7 := odd _ _ _ p7
  omega

theorem Double.half (h : Double F T L) (hl : #L = #T+2) (P : Finset α) :
    ∃ D ⊆ L, 0 < #D ∧ Balanced F T D ∧ 2*(#D + #(D ∩ P)) ≤ #L + #(L ∩ P) := by
  induction T using Finset.strongInductionOn generalizing L with
  | _ T ih =>
    by_cases ht : ∀ t ∈ T, 2 ≤ #(L ∩ F t)
    · exact h.branch hl ht P
    push Not at ht
    obtain ⟨v,hv,hd⟩ := ht
    have hb := card_erase_add_one hv
    have hm := card_sdiff_add_card_inter L (F v)
    obtain ⟨M,hM,hm'⟩ := exists_subset_card_eq (show #(T.erase v)+2 ≤ #(L \ F v) by omega)
    have hsub := hM.trans sdiff_subset
    have hz (D : Finset α) (hs : D ⊆ M) : #(D ∩ F v) = 0 := by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨he₁,he₂⟩ := mem_inter.mp he
      exact (mem_sdiff.mp (hM (hs he₁))).2 he₂
    have hh : Double F (T.erase v) M := by
      intro D hs
      have he := h _ (hs.trans hsub)
      rw [← sum_erase_add _ _ hv,hz D hs,add_zero] at he
      exact he
    obtain ⟨D,hs,hp,he,hw⟩ := ih _ (erase_ssubset hv) hh hm'
    refine ⟨D,hs.trans hsub,hp,?_,hw.trans (Nat.add_le_add (card_le_card hsub)
      (card_le_card (inter_subset_inter hsub Subset.rfl)))⟩
    intro t ht
    by_cases hv' : t = v
    · subst t
      rw [hz D hs]
    exact he t (mem_erase.mpr ⟨hv',ht⟩)

end Stars614.Cycles

/-! ## Short supports with and without a contracted root -/

open Finset
namespace Stars614.Cycles
variable {V : Type} [DecidableEq V] {S U A : Finset V} {X D L : Finset (Sym2 V)}

def ends (S : Finset V) (v : V) := S.image fun w => s(v,w)

theorem ends_count (S : Finset V) (D : Finset (Sym2 V)) (v : V) :
    #(D ∩ ends S v) = #(nbr S D v) := by
  have hh : D ∩ ends S v = (nbr S D v).image (fun w => s(v,w)) := by
    ext e
    constructor
    · intro he
      obtain ⟨hd,hv⟩ := mem_inter.mp he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hd⟩,rfl⟩
    intro he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨hs,hd⟩ := mem_filter.mp hw
    exact mem_inter.mpr ⟨hd,mem_image.mpr ⟨w,hs,rfl⟩⟩
  rw [hh,card_image_of_injective _ (show Function.Injective (fun w => s(v,w)) from
    fun _ _ h => Sym2.congr_right.mp h)]

theorem ordinary (hl : L ⊆ pairs S) : Double (ends S) S L := by
  intro D hd
  simp only [ends_count]
  exact nbr_sum (hd.trans hl)

/-- A graph with two more edges than vertices contains a nonempty
minimum-degree-two subgraph of order at most half its vertex count plus one. -/
theorem half_support (hc : #S+2 ≤ ec X S) :
    ∃ T ⊆ S, 0 < #T ∧ 2*#T ≤ #S+2 ∧ Supported X T := by
  obtain ⟨L,hl,hL⟩ := exists_subset_card_eq (show #S+2 ≤ #(pairs S \ X) from hc)
  obtain ⟨D,hd,hp,he,hw⟩ := (ordinary (hl.trans sdiff_subset)).half hL ∅
  simp only [inter_empty,card_empty,Nat.add_zero] at hw
  have hy := hd.trans hl
  have hh (v) (hv : v ∈ S) : #(nbr S D v)%2 = 0 := by rw [← ends_count];exact he v hv
  have ht := active_support (U := ∅) hy (by simpa)
  have hn : D ⊆ (pairs S \ X) \ (pairs ∅ \ X) := by simpa [pairs] using hy
  have hpos := active_pos hn hp
  simp only [sdiff_empty] at ht hpos
  refine ⟨active S S D,filter_subset _ _,hpos,by omega,?_⟩
  exact fun w hw => by simpa [holes] using ht.2 w hw

/-- In the exterior, count both ends of internal edges and only the
exterior end of an edge that meets the distinguished block. -/
theorem exterior_sum (hs : U ⊆ S) (hd : D ⊆ pairs S \ pairs U) :
    ∑ v ∈ S \ U, #(nbr S D v) = #D + #(D ∩ pairs (S \ U)) := by
  let Y := pairs S \ D
  have hn (v) (hv : v ∈ S \ U) : nbr S D v = holes Y S v := by
    have hv' := (mem_sdiff.mp hv).1
    ext w
    simp only [Y,nbr,mem_filter,mem_holes,mem_sdiff,mem_pairs,hv',true_and]
    constructor
    · exact fun ⟨hw,he⟩ => ⟨hw,(mem_pairs.mp (mem_sdiff.mp (hd he)).1).2.2.symm, fun h => h.2 he⟩
    · exact fun ⟨hw,hn,h⟩ => ⟨hw,by by_contra hh;exact h ⟨⟨hw,hn.symm⟩,hh⟩⟩
  rw [sum_congr rfl (fun v hv => congrArg card (hn v hv))]
  have hS : ec Y S = #D := by
    unfold ec Y
    rw [Finset.sdiff_sdiff_eq_self (hd.trans sdiff_subset)]
  have hU : ec Y U = 0 := by
    apply card_eq_zero.mpr
    apply sdiff_eq_empty_iff_subset.mpr
    intro e he
    exact mem_sdiff.mpr ⟨pairs_mono hs he,fun hm => (mem_sdiff.mp (hd hm)).2 he⟩
  have hA : ec Y (S \ U) = #(D ∩ pairs (S \ U)) := by
    have h : pairs (S \ U) \ Y = D ∩ pairs (S \ U) := by
      ext e
      simp only [Y,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨by by_contra hh;exact h.2 ⟨pairs_mono sdiff_subset h.1,hh⟩, h.1⟩,
        fun h => ⟨h.2,fun hh => hh.2 h.1⟩⟩
    rw [ec,h]
  have hc := cut_right Y (S \ U) (show Disjoint (S \ U) U from disjoint_sdiff_self_left)
  rw [sdiff_union_of_subset hs,twice_ec] at hc
  have hh := expand Y hs
  change cut Y (S \ U) S = _
  omega

def ports (S U : Finset V) : Option V → Finset (Sym2 V)
  | none => pairs S \ pairs (S \ U)
  | some v => ends S v

def tags (A : Finset V) : Finset (Option V) := insert none (A.image some)

theorem tags_card (A : Finset V) : #(tags A) = #A+1 := by
  rw [tags,card_insert_of_notMem (by simp),card_image_of_injective _ (by
    exact fun _ _ he => Option.some.inj he)]

theorem rooted (hs : U ⊆ S) (hl : L ⊆ pairs S \ pairs U) :
    Double (ports S U) (tags (S \ U)) L := by
  intro D hd
  have hD := hd.trans hl
  rw [tags,sum_insert (by simp),sum_image (by exact fun _ _ _ _ he => Option.some.inj he)]
  have he : D ∩ ports S U none = D \ pairs (S \ U) := by
    ext e
    simp only [ports,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(mem_sdiff.mp (hD h.1)).1,h.2⟩⟩
  rw [he]
  simp only [ports,ends_count]
  rw [exterior_sum hs hD]
  have := card_sdiff_add_card_inter D (pairs (S \ U))
  omega

theorem half_relative (hs : U ⊆ S) (hc : ec X U + #(S \ U) + 3 ≤ ec X S)
    (he : ec X (S \ U) ≤ #(S \ U)+1) :
    ∃ T ⊆ S \ U, 0 < #T ∧ 2*#T ≤ #(S \ U)+2 ∧ relSupport X U T := by
  have hh : pairs U \ X ⊆ pairs S \ X := sdiff_subset_sdiff (pairs_mono hs) Subset.rfl
  have h₀ := card_sdiff_add_card_eq_card hh
  unfold ec at hc
  obtain ⟨L,hl,hL⟩ := exists_subset_card_eq
    (show #(S \ U)+3 ≤ #((pairs S \ X) \ (pairs U \ X)) by omega)
  have hsub : L ⊆ pairs S \ pairs U := by
    intro e he'
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hl he')
    have h₃ := mem_sdiff.mp h₁
    exact mem_sdiff.mpr ⟨h₃.1,fun hb => h₂ (mem_sdiff.mpr ⟨hb,h₃.2⟩)⟩
  let A := S \ U
  have hle : #(L ∩ pairs A) ≤ #A+1 := by
    apply le_trans _ he
    apply card_le_card
    intro e hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨h₂,(mem_sdiff.mp (mem_sdiff.mp (hl h₁)).1).2⟩
  obtain ⟨D,hd,hp,he',hb⟩ := (rooted hs hsub).half (by rw [tags_card];omega) (pairs A)
  have hds := hd.trans hl
  have hs' : D ⊆ pairs S \ X := hds.trans sdiff_subset
  have even (v) (hv : v ∈ A) : #(nbr S D v) % 2 = 0 := by
    rw [← ends_count]
    exact he' (some v) (mem_insert_of_mem (mem_image.mpr ⟨v,hv,rfl⟩))
  have hT := (active_support hs' even).2
  refine ⟨active S A D, filter_subset _ _, active_pos hds hp, ?_, hT⟩
  have hv (v) (h : v ∈ active S A D) : 2 ≤ #(nbr S D v) := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have := even v h₁
    omega
  have ht : 2*#(active S A D) ≤ #D + #(D ∩ pairs A) := by
    calc
      _ = ∑ _ ∈ active S A D, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ active S A D, #(nbr S D v) := sum_le_sum hv
      _ ≤ ∑ v ∈ A, #(nbr S D v) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := exterior_sum hs (hd.trans hsub)
  change #L = #A+3 at hL
  change 2*#(active S A D) ≤ #A+2
  omega

end Stars614.Cycles

/-! ## Peeling estimates for the exterior -/

open Finset
namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {A S U : Finset V} {t k : ℕ}

theorem Thin.rank (h : Thin X A t) (ha : #A+1 ≤ 2*t) :
    ec X A ≤ #A+1 := by
  by_contra! hb
  obtain ⟨T,hT,hp,ht,hs⟩ := Cycles.half_support hb
  exact h T hT hp (by omega) hs

/-- Deleting one vertex suffices to dispose of each extra unit in the bound
on the number of exterior vertices. A hypothetical larger excess would force
the minimum degree above the average. -/
theorem Thin.rank_slack {b : ℕ} (h : Thin X A t) (ha : #A+1 ≤ 2*t+b)
    (ht : b+3 ≤ t) : ec X A ≤ #A+1+b := by
  induction b generalizing A with
  | zero => exact h.rank ha
  | succ b ih =>
    by_cases he : #A+1 ≤ 2*t
    · exact (h.rank he).trans (by omega)
    by_contra! hx
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show #A+3+b ≤ ec X A by omega)
    have hh (v) (hv : v ∈ A) : 3+d ≤ #(holes X A v) := by
      have h₁ := card_erase_add_one hv
      have h₂ := ec_erase X hv
      have h₃ := ih (h.sub (erase_subset v A)) (by omega) (by omega)
      omega
    have hm := sum_le_sum hh
    rw [sum_const,smul_eq_mul] at hm
    change #A * (3+d) ≤ cut X A A at hm
    rw [twice_ec] at hm
    have hz := Nat.mul_le_mul_right d (show 2 ≤ #A by omega)
    nlinarith only [hd, hm, hz, show 2*b+8 ≤ #A by omega]

theorem Thin.four (h : Thin X A t) (ht : 2 ≤ t) (ha : 2*#A ≤ 5*t)
    (hp : 0 < #A) : ∃ v ∈ A, #(holes X A v) ≤ 4 := by
  obtain ⟨v,hv,hm⟩ := light X hp
  refine ⟨v,hv,?_⟩
  by_contra! hb
  have h₁ := Nat.mul_le_mul_left #A (show 5 ≤ #(holes X A v) by omega)
  by_cases he : t ≤ #A
  · have hh := h.average ht he
    have h₂ : 5*#A ≤ 2*ec X A := by omega
    nlinarith only [hh,hp,Nat.mul_le_mul_left t h₂,Nat.mul_le_mul_left #A ha]
  have := h.weak ht (by omega)
  omega

theorem ranked_budget {b q : ℕ} (h : Thin X A t) (ht : 2 ≤ t) (hq : q ≤ t)
    (ha : 2*#A ≤ 5*t) (hb : #A+1 ≤ 2*q + b)
    (ho : ∀ v ∈ A, #(holes X U v) ≤ 1) (hd : Disjoint U A)
    (hf : ∀ T ⊆ A, 0 < #T → #T ≤ q → ¬ relSupport X U T) :
    ec X A + cut X A U ≤ #A + 2 + 4*b := by
  induction b generalizing A with
  | zero =>
    by_contra! hbad
    have hs : (A ∪ U) \ U = A := by
      ext v
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h' => h'.1.resolve_right h'.2,
        fun hv => ⟨Or.inl hv,disjoint_left.mp hd.symm hv⟩⟩
    have hh := ec_union X hd.symm
    obtain ⟨T,hT,hp,hl,ht'⟩ := Cycles.half_relative (X := X) (S := A ∪ U) (U := U)
      subset_union_right (by rw [hs]; omega) (by rw [hs];exact h.rank (by omega))
    rw [hs] at hT hl
    exact hf T hT hp (by omega) ht'
  | succ b ih =>
    by_cases hp : 0 < #A
    · obtain ⟨v,hv,h₁⟩ := h.four ht ha hp
      have he := card_erase_add_one hv
      have es := erase_subset v A
      have h₂ := ih (h.sub es) (by omega) (by omega) (fun _ h' => ho _ (es h'))
        (Disjoint.mono_right es hd) (fun _ h' => hf _ (h'.trans es))
      have := ec_erase X hv
      have := cut_erase X U hv
      have := ho v hv
      omega
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega : #A ≤ 0))
    simp [he,cut]

theorem many_triangle (hu : 32 ≤ #U) (hd : tri #U ≤ ec X U + 2*#U + 12) :
    ∃ A ⊆ U, #A = 3 ∧ Supported X A := by
  have hv : ∃ v ∈ U, #U ≤ #(holes X U v)+5 := by
    by_contra! hs
    have hh : cut X U U ≤ ∑ _ ∈ U, (#U-6) :=
      sum_le_sum fun v hv => by have := hs v hv; omega
    rw [twice_ec,sum_const,smul_eq_mul] at hh
    have ht := congrArg (fun z => #U*z) (show #U-6+6 = #U by omega)
    nlinarith only [ht, hh, hu, hd, tri_twice #U]
  obtain ⟨v,hv,hv'⟩ := hv
  have hp : 0 < ec X (holes X U v) := by
    by_contra! hz
    have hh := gap_cost (holes_sub X U v) (Nat.eq_zero_of_le_zero hz)
    have hb : 27 ≤ #(holes X U v) := by omega
    have hm := Nat.mul_le_mul_right #(holes X U v) hb
    nlinarith only [hd,hh,hm,hv',hb,tri_twice #(holes X U v)]
  obtain ⟨W, hw, hwc, hp'⟩ := gap_pair hp
  have hn : v ∉ W := fun hv' => ((mem_holes X).mp (hw hv')).2.1 rfl
  have hh : W ⊆ holes X W v := by
    intro w hm
    exact (mem_holes X).mpr ⟨hm, ((mem_holes X).mp (hw hm)).2⟩
  refine ⟨insert v W, insert_subset hv (hw.trans (holes_sub _ _ _)),
    by rw [card_insert_of_notMem hn, hwc], ?_⟩
  have he' := ec_insert X hn
  have hc := card_le_card hh
  have hs := card_insert_of_notMem hn
  intro x hx
  have hb := ec_erase X hx
  have hm := ec_cap X ((insert v W).erase x)
  rw [card_erase_of_mem hx, hs, hwc, show tri (2 + 1 - 1) = 1 from rfl] at hm
  omega

theorem Largest.triangle_thin (h : Largest X S U) (hu : 32 ≤ #U)
    (hf : tri #U ≤ ec X U + 2*#U + 12) : Thin X (S \ U) (#U-2) := by
  intro W hw hp hl
  refine h.no_small (l := 3) (by decide) ?_ hw hp (by omega)
  intro j hj hj'
  by_cases h3 : j = 3
  · subst j
    exact many_triangle hu hf
  exact h.rich.2 j (by omega) hj'

end Stars614

/-! ## A common-neighbor estimate for vertex covers -/

open Finset
namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {A S U W T : Finset V} {k : ℕ}

/-- A codegree bound, with the two endpoints restricted to T. -/
def Codeg (X : Finset (Sym2 V)) (S : Finset V) (b : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #(common X S x y) ≤ b

theorem Codeg.sub {b : ℕ} (hc : Codeg X S b) (h : T ⊆ S) : Codeg X T b := by
  intro x hx y hy hne
  refine le_trans (card_le_card ?_) (hc x (h hx) y (h hy) hne)
  intro v hv
  obtain ⟨hv,hx',hy'⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h hv,holes_mono X h v hx',holes_mono X h v hy'⟩

theorem inside_holes (X : Finset (Sym2 V)) (h : T ⊆ S) (v : V) :
    (∑ w ∈ T, if w ∈ holes X S v then 1 else 0) = #(holes X T v) := by
  rw [← card_filter]
  congr 1
  ext w
  rw [mem_filter,mem_holes,mem_holes]
  exact ⟨fun hw => ⟨hw.1,hw.2.2⟩,fun hw => ⟨hw.1,h hw.1,hw.2⟩⟩

theorem mixed_moment (X : Finset (Sym2 V)) (h : T ⊆ S) :
    ∑ v ∈ S, #(holes X T v)^2 = ∑ x ∈ T, ∑ y ∈ T, #(common X S x y) := by
  simp only [common, card_filter]
  have hx := inside_holes X h
  simp_rw [show ∀ x y v : V, (if x ∈ holes X S v ∧ y ∈ holes X S v then 1 else 0 : ℕ) =
      (if x ∈ holes X S v then 1 else 0) * (if y ∈ holes X S v then 1 else 0) from by
    intro x y v
    by_cases hx : x ∈ holes X S v <;> by_cases hy : y ∈ holes X S v <;> simp [hx, hy]]
  have shift (x : V) :
      (∑ y ∈ T, ∑ v ∈ S, (if x ∈ holes X S v then 1 else 0) *
        (if y ∈ holes X S v then 1 else 0)) =
      ∑ v ∈ S, (if x ∈ holes X S v then 1 else 0) * #(holes X T v) := by
    rw [sum_comm]
    simp_rw [← mul_sum, hx]
  simp_rw [shift]
  rw [sum_comm (f := fun x v => (if x ∈ holes X S v then 1 else 0) * #(holes X T v))]
  simp_rw [← sum_mul, hx, sq]

theorem mixed_diag (X : Finset (Sym2 V)) (h : T ⊆ S) :
    (∑ x ∈ T, #(common X S x x)) = cut X S T := by
  simp only [common,and_self,card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun v _ => inside_holes X h v)

theorem Codeg.bound {b : ℕ} (hc : Codeg X S b) (h : T ⊆ S) (z : ℕ) :
    2*z*cut X S T ≤ b*#T^2 + cut X S T + #S*z^2 := by
  have hz (d : ℕ) : 2*z*d ≤ d^2 + z^2 := by
    zify
    nlinarith [sq_nonneg ((d : ℤ) - z)]
  have hh := sum_le_sum (s := S) (fun v _ => hz #(holes X T v))
  rw [← mul_sum, sum_add_distrib, sum_const,smul_eq_mul,mixed_moment X h] at hh
  refine hh.trans (Nat.add_le_add_right ?_ _)
  have step (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      #(common X S x y) ≤ b + if x = y then #(common X S x x) else 0 := by
    by_cases e : x = y
    · simp [e]
    simpa [e] using hc x (h hx) y (h hy) e
  calc
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, (b + if x = y then #(common X S x x) else 0) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => step x hx y hy
    _ = ∑ x ∈ T, (#T*b + #(common X S x x)) := by
      refine sum_congr rfl fun x hx => ?_
      simp [sum_add_distrib, hx]
    _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mixed_diag X h];ring

theorem Codeg.edges {b : ℕ} (hc : Codeg X S b) (z : ℕ) :
    4*z*ec X S ≤ b*#S^2 + 2*ec X S + #S*z^2 := by
  have h := hc.bound Subset.rfl z
  rw [twice_ec] at h
  nlinarith only [h]

theorem Codeg.cover (hc : Codeg X S 4) (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k)
    (he : AboveTwo X S k) (hy : A ⊆ S) (hz : ec X A = 0) : #A+k ≤ #S := by
  let B := S \ A
  have hb : B ⊆ S := sdiff_subset
  have hd : Disjoint A B := disjoint_sdiff_self_right
  have hu : A ∪ B = S := union_sdiff_of_subset hy
  have hle : ec X S ≤ cut X S B := by
    have h₁ := ec_union X hd
    have h₂ := cut_union X B hd
    rw [hu] at h₁
    rw [hu,twice_ec] at h₂
    omega
  by_contra! hbad
  have hcard : #B + #A = #S := card_sdiff_add_card_eq_card hy
  have h₁ : #B^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ := hc.bound hb 9
  unfold AboveTwo at he
  have h₃ := Nat.mul_le_mul_left k hk
  nlinarith only [h₁,h₂,he,tri_twice (k+1),hle,h₃,hs,hk]

end Stars614

/-! ## Five vertices with two prescribed points -/

open Finset
namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {A S U W T : Finset V} {k : ℕ}

/-- A five-vertex set allowing the choice of four or five vertices, even
when two points are prescribed. A copy of K₂,₃ has this property. -/
structure Five (X : Finset (Sym2 V)) (W : Finset V) : Prop where
  card : #W = 5
  full : Supported X W
  select : ∀ x ∈ W, ∀ y ∈ W, ∃ T ⊆ W, #T = 4 ∧ Supported X T ∧ x ∈ T ∧ y ∈ T

theorem five_book (h : ¬ Codeg X S 2) : ∃ W ⊆ S, Five X W := by
  unfold Codeg at h
  push Not at h
  obtain ⟨x,hx,y,hy,hne,hm⟩ := h
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (n := 3) hm
  obtain ⟨he,hs⟩ := book hne ha (by omega)
  refine ⟨_,insert_subset hx (insert_subset hy (ha.trans (filter_subset _ _))),by omega,hs,?_⟩
  intro a h₁ b h₂
  have hl : #({a,b} ∩ A) ≤ 2 := by
    apply le_trans (card_le_card inter_subset_left)
    by_cases heq : a = b <;> simp [heq]
  obtain ⟨T,ht,hT,htc⟩ := exists_subsuperset_card_eq inter_subset_right hl (by omega)
  obtain ⟨htn,hts⟩ := book hne (hT.trans ha) htc.ge
  refine ⟨_,insert_subset_insert x (insert_subset_insert y hT),by omega,hts,?_,?_⟩
  · simp only [mem_insert] at h₁ ⊢
    exact h₁.imp_right fun h' => h'.imp_right fun hv => ht (mem_inter.mpr ⟨by simp,hv⟩)
  simp only [mem_insert] at h₂ ⊢
  exact h₂.imp_right fun h' => h'.imp_right fun hv => ht (mem_inter.mpr ⟨by simp,hv⟩)

theorem Five.rich (h : Five X W) : Rich X W := by
  have hc := h.card
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #W by omega)
  obtain ⟨T,ht,htc,hts,_⟩ := h.select x hx x hx
  refine ⟨Or.inr (by omega),?_⟩
  intro j hj hj'
  by_cases he : j = 4
  · exact ⟨T,ht,by omega,hts⟩
  exact ⟨W,Subset.rfl,by omega,h.full⟩

theorem support_bridge {v w x y : V} (h : Supported X W)
    (hv : v ∉ W) (hw : w ∉ W) (hn : v ≠ w) (he : s(v,w) ∉ X)
    (hx : x ∈ holes X W v) (hy : y ∈ holes X W w) :
    #(insert v (insert w W)) = #W+2 ∧ Supported X (insert v (insert w W)) := by
  have hu := subset_insert v (insert w W)
  have ha := (subset_insert w W).trans hu
  refine ⟨by rw [card_insert_of_notMem (by simp [hv,hn]),card_insert_of_notMem hw],?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact one_lt_card.mpr ⟨x,holes_mono _ ha _ hx,w,
      (mem_holes _).mpr ⟨by simp,hn.symm,he⟩,fun heq => hw (heq ▸ holes_sub _ _ _ hx)⟩
  rcases mem_insert.mp hz with rfl|hz
  · exact one_lt_card.mpr ⟨y,holes_mono _ ha _ hy,v,
      (mem_holes _).mpr ⟨by simp,hn,Sym2.eq_swap ▸ he⟩,fun heq => hv (heq ▸ holes_sub _ _ _ hy)⟩
  exact (h _ hz).trans (card_le_card (holes_mono _ ha _))

theorem Five.independent (h : Five X W) (ha : W ⊆ S) (hm : ∀ T ⊆ S, Rich X T → #T ≤ 6) :
    ec X (attached X (S \ W) W) = 0 := by
  by_contra! hn
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  induction e using Sym2.inductionOn with
  | _ v w =>
    obtain ⟨hp,he⟩ := mem_sdiff.mp he
    obtain ⟨hv,hw,hne⟩ := mem_pairs.mp hp
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    obtain ⟨hv,hv₀⟩ := mem_sdiff.mp hv
    obtain ⟨hw,hw₀⟩ := mem_sdiff.mp hw
    obtain ⟨x,hx⟩ := card_pos.mp hv'
    obtain ⟨y,hy⟩ := card_pos.mp hw'
    obtain ⟨T,ht,hc,hs,hxt,hyt⟩ := h.select x (holes_sub _ _ _ hx) y (holes_sub _ _ _ hy)
    have h5 := h.card
    obtain ⟨h7,hs7⟩ := support_bridge h.full hv₀ hw₀ hne he hx hy
    obtain ⟨h6,hs6⟩ := support_bridge hs (fun hv => hv₀ (ht hv)) (fun hw => hw₀ (ht hw)) hne he
      ((mem_holes _).mpr ⟨hxt,((mem_holes _).mp hx).2⟩)
      ((mem_holes _).mpr ⟨hyt,((mem_holes _).mp hy).2⟩)
    have hr : Rich X (insert v (insert w W)) := by
      refine ⟨Or.inr (by omega),?_⟩
      intro j hj hj'
      by_cases hle : j ≤ #W
      · obtain ⟨A,hA,hA',hsA⟩ := h.rich.2 j hj hle
        exact ⟨A,hA.trans ((subset_insert _ _).trans (subset_insert _ _)),hA',hsA⟩
      by_cases hle' : j = 6
      · exact ⟨_,insert_subset_insert v (insert_subset_insert w ht),by omega,hs6⟩
      exact ⟨_,Subset.rfl,by omega,hs7⟩
    have := hm _ (insert_subset hv (insert_subset hw ha)) hr
    omega

theorem Five.loss (h : Five X W) (ha : W ⊆ A) (ht : A ⊆ S) (hm : ∀ T ⊆ S, Rich X T → #T ≤ 6)
    (hc : Codeg X S 4) (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k) (he : AboveTwo X S k) :
    ec X A + k ≤ ec X (A \ W) + #S + 15 := by
  have h5 := h.card
  have hb : #(attached X (S \ W) W) + k ≤ #S := hc.cover hk hs he ((filter_subset _ (S \ W)).trans sdiff_subset)
    (h.independent (ha.trans ht) hm)
  have h₁ := ec_cap X W
  rw [h5,show tri 5 = 10 by rfl] at h₁
  have hlo := cut_le X (sdiff_subset_sdiff ht (Subset.rfl : W ⊆ W)) (Subset.rfl : W ⊆ W)
  rw [expand X ha]
  by_cases hhi : ∃ v ∈ S \ W, 2 ≤ #(holes X W v)
  · obtain ⟨v,hv,hv'⟩ := hhi
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
    have hl (w) (hw : w ∈ (S \ W).erase v) : #(holes X W w) ≤ 1 := by
      by_contra! hn
      obtain ⟨hnv,hw⟩ := mem_erase.mp hw
      obtain ⟨hw₁,hw₂⟩ := mem_sdiff.mp hw
      have hu := h.rich.extend hv'
      have hm' := hm _ (insert_subset hw₁ (insert_subset hv₁ (ha.trans ht)))
        (hu.extend ((show 2 ≤ #(holes X W w) by omega).trans (card_le_card (holes_mono X (subset_insert v W) w))))
      rw [card_insert_of_notMem (by simp [hnv,hw₂]),card_insert_of_notMem hv₂] at hm'
      omega
    have hh := cut_erase X W hv
    have hh' := card_le_card (holes_sub X W v)
    have hle : attached X ((S \ W).erase v) W ⊆ attached X (S \ W) W :=
      filter_subset_filter _ (erase_subset _ _)
    have := card_le_card hle
    rw [attached_card hl] at this
    omega
  push Not at hhi
  rw [← attached_card (fun v hv => Nat.le_of_lt_succ (hhi v hv))] at hlo
  omega

end Stars614

/-! ## Three disjoint copies and four consecutive sizes -/

open Finset
namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {A S U W T : Finset V} {k : ℕ}

/-- A consecutive interval of realizable support sizes. -/
def Sizes (X : Finset (Sym2 V)) (U : Finset V) (l : ℕ) :=
  ∀ j, l ≤ j → j ≤ #U → ∃ A ⊆ U, #A = j ∧ Supported X A

theorem Sizes.add_five {l : ℕ} (h : Sizes X U l) (hl : l ≤ #U)
    (hf : Five X W) (hd : Disjoint U W) : Sizes X (U ∪ W) (l+4) := by
  have hc := card_union_of_disjoint hd
  have h5 := hf.card
  intro j hj hj'
  let a := min (j-4) #U
  obtain ⟨A,ha,hA,hsa⟩ := h a (by unfold a;omega) (min_le_right _ _)
  obtain ⟨B,hb,hB,hsb⟩ := hf.rich.2 (j-a) (by unfold a;omega) (by unfold a;omega)
  refine ⟨_,union_subset_union ha hb,?_,hsa.union hsb⟩
  rw [card_union_of_disjoint (Disjoint.mono ha hb hd)]
  unfold a at *
  omega

theorem next_book {t : ℕ} (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k) (he : AboveTwo X S k)
    (ht : t ≤ 2) (ha : #A + 5*t = #S) (hb : ec X S ≤ ec X A + t*(2*k+14)) :
    ∃ W ⊆ A, Five X W := by
  apply five_book
  intro hc
  have hh := hc.edges 18
  unfold AboveTwo at he
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hp := Nat.zero_le (993*y+17*y^2)
  have hq := tri_twice (57+y+1)
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
  · have hm : #A*(2*#A+254) ≤ (170+3*y)*(594+6*y) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hp,hq,hh,he,ha,hb,hm,Nat.zero_le y]
  · have hm : #A*(2*#A+254) ≤ (165+3*y)*(584+6*y) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hp,hq,hh,he,ha,hb,hm,Nat.zero_le y]
  have hm : #A*(2*#A+254) ≤ (160+3*y)*(574+6*y) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [hp,hq,hh,he,ha,hb,hm,Nat.zero_le y]

theorem pack_books (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k) (he : AboveTwo X S k)
    (hm : ∀ T ⊆ S, Rich X T → #T ≤ 6) (hc : Codeg X S 4) (t : ℕ) (ht : t ≤ 3) :
    ∃ A ⊆ S, #A = 5*t ∧ Sizes X A (4*t) ∧ ec X S ≤ ec X (S \ A) + t*(2*k+14) := by
  induction t with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_,by simp⟩
    intro j _ hj
    exact ⟨∅,Subset.rfl,(Nat.eq_zero_of_le_zero hj).symm,by simp [Supported]⟩
  | succ t ih =>
    obtain ⟨A,ha,ha',hab,hb⟩ := ih (by omega)
    have hd := card_sdiff_add_card_eq_card ha
    obtain ⟨W,hw,hf⟩ := next_book (A := S \ A) (t := t) hk hs he (by omega) (by omega) hb
    have hd' : Disjoint A W := Disjoint.mono_right hw disjoint_sdiff_self_right
    have hc' := hf.card
    refine ⟨A ∪ W,union_subset ha (hw.trans sdiff_subset),?_,?_,?_⟩
    · rw [card_union_of_disjoint hd'];omega
    · rw [Nat.mul_succ]
      exact hab.add_five (by omega) hf hd'
    have hl := hf.loss hw sdiff_subset hm hc hk hs he
    have hs' : S \ (A ∪ W) = (S \ A) \ W := by
      ext v
      simp only [mem_sdiff,mem_union]
      tauto
    rw [hs',Nat.succ_mul]
    omega

theorem Sizes.largest (ha : A ⊆ S) (hc : #A = 15) (h : Sizes X A 12) :
    ∃ U ⊆ S, 15 ≤ #U ∧ Sizes X U 12 ∧ cut X (S \ U) U ≤ #(S \ U) ∧ NoFour X (S \ U) := by
  classical
  obtain ⟨U,hu,hmax⟩ := exists_max_image (S.powerset.filter (fun W => Sizes X W 12)) card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,h⟩⟩
  obtain ⟨hsub,hsize⟩ := mem_filter.mp hu
  have hu' := mem_powerset.mp hsub
  have hb (W) (hw : W ⊆ S) (h' : Sizes X W 12) : #W ≤ #U :=
    hmax W (mem_filter.mpr ⟨mem_powerset.mpr hw,h'⟩)
  have h15 : 15 ≤ #U := hc ▸ hb _ ha h
  refine ⟨U,hu',h15,hsize,cut_card ?_,?_⟩
  · intro v hv
    by_contra! hbad
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have hi := card_insert_of_notMem hv'
    have he : Sizes X (insert v U) 12 := by
      intro j hj hj'
      by_cases hl : j ≤ #U
      · obtain ⟨T,ht,hT,hs⟩ := hsize j hj hl
        exact ⟨T,ht.trans (subset_insert _ _),hT,hs⟩
      obtain ⟨T,ht,hT,hs⟩ := hsize #U (by omega) le_rfl
      rw [eq_of_subset_of_card_le ht hT.ge] at hs
      refine ⟨_,Subset.rfl,by omega,fun w hw => ?_⟩
      apply le_trans _ (card_le_card (holes_mono X (subset_insert v U) w))
      rcases mem_insert.mp hw with rfl|hw
      · exact hbad
      exact hs w hw
    have := hb _ (insert_subset hv hu') he
    omega
  intro W hw hc' hs
  have hd : Disjoint U W := Disjoint.mono_right hw disjoint_sdiff_self_right
  have he := card_union_of_disjoint hd
  have h' : Sizes X (U ∪ W) 12 := by
    intro j hj hj'
    by_cases hl : j ≤ #U
    · obtain ⟨T,ht,hT,hT'⟩ := hsize j hj hl
      exact ⟨T,ht.trans subset_union_left,hT,hT'⟩
    obtain ⟨T,ht,hT,hT'⟩ := hsize (j-4) (by omega) (by omega)
    refine ⟨_,union_subset_union ht Subset.rfl,?_,hT'.union hs⟩
    rw [card_union_of_disjoint (Disjoint.mono_left ht hd)]
    omega
  have := hb _ (union_subset hu' (hw.trans sdiff_subset)) h'
  omega

end Stars614

/-! ## Excluding all block sizes below k -/

open Finset
namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U T : Finset V} {k : ℕ}

theorem Largest.ranked_seven (h : Largest X S U) (hg : Good X k) (hc : AboveTwo X S k)
    (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k) : 7 ≤ #U := by
  by_contra! hu
  have cn (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hn : x ≠ y) :
      #(common X S x y) ≤ 4 := by
    by_contra! hbig
    obtain ⟨W, hw, hW, hs'⟩ := rich_seven hx hy hn hbig
    have := h.bound W hw hs'
    omega
  have hm (A) (ha : A ⊆ S) (hr : Rich X A) : #A ≤ 6 := (h.bound A ha hr).trans (by omega)
  have hd : Codeg X S 4 := cn
  obtain ⟨A,ha,ha',hb,_⟩ := pack_books hk hs hc hm hd 3 le_rfl
  obtain ⟨W,hw,h15,hsize,hcut,hno⟩ := Sizes.largest ha ha' hb
  have hcap : #W ≤ k+1 := by
    by_contra! hg'
    obtain ⟨T,_,ht,hT⟩ := hsize (k+2) (by omega) (by omega)
    exact no_support hg ht hT
  have hc₁ := (hd.sub hw).edges 8
  have hc₂ := hno.edge_bound 8
  have hs₁ := card_sdiff_add_card_eq_card hw
  have hu := Nat.mul_le_mul_left #W hcap
  have hv := Nat.mul_le_mul_left #(S \ W) (show #(S \ W) ≤ 3*k by omega)
  have hq := Nat.mul_le_mul_right (3*k+63) (show #(S \ W)+#W ≤ 3*k by omega)
  unfold AboveTwo at hc
  rw [expand X hw] at hc
  nlinarith only [hc,hcut,hs₁,hc₁,hc₂,hu,hv,hq,Nat.mul_le_mul_left k hcap,
    tri_twice (k+1),Nat.mul_le_mul_left k hk,hk,h15]

theorem ranked_gap {a u x e : ℕ} (hu : 7 ≤ u) (hx : 5 ≤ x) (hr : 58 ≤ u+x)
    (ha : a+4 ≤ 2*u+3*x) (hl : x*(2*u+x)+6 ≤ 2*e+3*x)
    (h₁ : 26*e ≤ a*(a+48)) (h₃ : 34*e ≤ a*(a+80)) (h₂ : 50*e ≤ a*(a+168))
    (hf : x+3 ≤ u → ∀ t b, t+3 = u+x → a ≤ b → t ≤ b → t*e + b ≤ b^2) : False := by
  by_cases h : x+3 ≤ u
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 31 ≤ u by omega)
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hx
    let t := 33+y+z
    let b := max a t
    have hm := hf h t b (by unfold t;omega) (le_max_left _ _) (le_max_right _ _)
    have he := Nat.mul_le_mul_left t hl
    have hb : b ≤ 73+2*y+3*z := by unfold b t;omega
    have hep := Nat.mul_le_mul hb (show b-1 ≤ 72+2*y+3*z by omega)
    have hb1 : b-1+1 = b := by unfold b t;omega
    have hp := Nat.zero_le (76*y+1733*z+2*y^2+121*y*z+84*z^2+2*y^2*z+3*y*z^2+z^3)
    unfold t at hm he
    nlinarith only [hm,he,hep,hp,congrArg (fun v => b*v) hb1]
  by_cases hsmall : u ≤ 13
  · have ha' : 2*a ≤ 7*x := by omega
    have hh : 2*a*(2*a+96) ≤ 7*x*(7*x+96) := Nat.mul_le_mul ha' (by omega)
    nlinarith only [hh,h₁,hl,Nat.mul_le_mul_left x hu,
      Nat.mul_le_mul_left x (show 45 ≤ x by omega),Nat.zero_le x]
  by_cases hmed : u ≤ 19
  · have ha' : a ≤ 4*x := by omega
    have hh : a*(a+80) ≤ 4*x*(4*x+80) := Nat.mul_le_mul ha' (by omega)
    nlinarith only [hh,h₃,hl,Nat.mul_le_mul_left x (show 14 ≤ u by omega),Nat.zero_le x]
  have ha' : a ≤ 5*x := by omega
  have hh : a*(a+168) ≤ 5*x*(5*x+168) := Nat.mul_le_mul ha' (by omega)
  nlinarith only [hh,h₂,hl,Nat.mul_le_mul_left x (show 20 ≤ u by omega),Nat.zero_le x]

theorem Largest.ranked_order (h : Largest X S U) {x : ℕ} (hg : Good X k)
    (hab : AboveTwo X S k) (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k) (he : k+1 = #U+x) :
    x ≤ 4 := by
  have hu := h.ranked_seven hg hab hk hs
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := h.attachments
  have hc := ec_cap X U
  have hf := h.no_four hu
  unfold AboveTwo at hab
  rw [expand X h.sub] at hab
  by_contra! hx
  have hl : x*(2*#U+x)+6 ≤ 2*ec X (S \ U)+3*x := by
    nlinarith [tri_twice (k+1), tri_twice #U, congrArg (· ^ 2) he]
  have h₂ : 50*ec X (S \ U) ≤ #(S \ U)*(#(S \ U)+168) :=
    by nlinarith only [hf.edge_bound 13]
  apply ranked_gap hu hx (by omega) (by omega : #(S \ U)+4 ≤ 2*#U+3*x) hl
    (by nlinarith only [hf.edge_bound 7]) (by nlinarith only [hf.edge_bound 9]) h₂
  intro hxs t b ht hb' htb
  have thin : Thin X (S \ U) t := by
    intro W hw hp hl'
    by_cases hsmall : #W + 4 ≤ #U + 1
    · exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)
    have hd : Disjoint U W := disjoint_left.mpr fun _ ha he => (mem_sdiff.mp (hw he)).2 ha
    exact no_union hg h.rich hd (by omega) (by omega)
  exact thin.padded (by omega) htb hb'

theorem Largest.ranked_thin (h : Largest X S U) (hg : Good X k)
    (hk : 57 ≤ k) (he : k ≤ #U+3) : Thin X (S \ U) (k-2) := by
  intro W hw hp hl
  by_cases hsmall : #W+4 ≤ #U+1
  · exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)
  have hd : Disjoint U W := disjoint_left.mpr fun _ ha he => (mem_sdiff.mp (hw he)).2 ha
  exact no_union hg h.rich hd (by omega) (by omega)

theorem sparse_unattached {A B : Finset V} {t : ℕ} (ht : Thin X A t)
    (ha : B ⊆ A) (hb : #A ≤ #B+t) (ho : ∀ v ∈ A, #(holes X B v) ≤ 1) :
    2*ec X A + 3*#B ≤ 4*#A := by
  have h₁ := cut_card (S := B) (fun v hv => ho v (ha hv))
  rw [twice_ec] at h₁
  have h₂ := cut_card (S := A \ B) (fun v hv => ho v (mem_sdiff.mp hv).1)
  have h₃ := card_sdiff_add_card_eq_card ha
  have h₄ : ec X (A \ B) ≤ #(A \ B) := by
    by_cases hp : 0 < #(A \ B)
    · exact ((ht.sub (show A \ B ⊆ A from sdiff_subset)).forest hp (by omega)).le
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega : #(A \ B) ≤ 0))
    simp [he]
  rw [expand X ha]
  omega

theorem Largest.ranked_big (h : Largest X S U) (hg : Good X k) (hc : AboveTwo X S k)
    (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k) :
    k ≤ #U ∧ #U ≤ k+1 ∧ ec X (S \ U) ≤ #(S \ U)+8 := by
  have hr : #U ≤ k+1 := by
    by_contra! hb
    obtain ⟨T,_,ht,hT⟩ := h.rich.2 (k+2) (by omega) (by omega)
    exact no_support hg ht hT
  have hx := h.ranked_order (x := k+1-#U) hg hc hk hs (by omega)
  have ha := card_sdiff_add_card_eq_card h.sub
  have ht := h.ranked_thin hg hk (by omega)
  have hb := ht.rank_slack (b := 7) (by omega) (by omega)
  have hcap := ec_cap X U
  have ho := h.attachments
  unfold AboveTwo at hc
  rw [expand X h.sub] at hc
  refine ⟨?_,hr,by omega⟩
  by_contra! he
  rcases (show #U+1 = k ∨ #U+2 = k ∨ #U+3 = k by omega) with hu|hu|hu
  · rw [← hu,tri_step,tri_step] at hc
    have hh := attached_card h.outer
    have hd : Disjoint U (S \ U) := disjoint_sdiff_self_right
    have hl := sparse_unattached ht (show attached X (S \ U) U ⊆ S \ U from filter_subset _ _)
      (by omega) (no_two_attached hg h.rich.full hu hd)
    omega
  · rw [← hu,show #U+2+1 = #U+1+1+1 by omega,tri_step,tri_step,tri_step] at hc
    omega
  · rw [← hu,show #U+3+1 = #U+1+1+1+1 by omega,tri_step,tri_step,tri_step,tri_step] at hc
    omega

end Stars614

/-! ## The second interval and the upper bound at the third transition -/

open Finset
namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U : Finset V} {n k : ℕ}

/-- Above the second correction there must be a dense block of order k+1.
At n=3k-1 use this only under the stronger assumption of a fourth saving. -/
theorem Largest.ranked_center (h : Largest X S U) (hg : Good X k) (hc : AboveTwo X S k)
    (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k)
    (hh : #S+2 ≤ 3*k ∨ tri (k+1) + #S + 4 ≤ ec X S + (k+1)) :
    #U = k+1 ∧ tri #U + 3 ≤ ec X U + #U ∧
    ec X (S \ U) + cut X (S \ U) U ≤ #(S \ U) + 58 ∧
    ec X (S \ U) ≤ #(S \ U)+8 := by
  obtain ⟨hu,hr,he⟩ := h.ranked_big hg hc hk hs
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := ec_cap X U
  have ho := h.attachments
  have hm := expand X h.sub
  have ht := h.outer_sparse hg (by omega)
  unfold AboveTwo at hc
  have hf : Thick X U := by
    unfold Thick
    rcases (show #U = k ∨ #U = k+1 by omega) with h₁|h₁
    · rw [← h₁,tri_step] at hc
      omega
    rw [← h₁] at hc
    have hthin := h.triangle_thin (by omega) (by omega)
    rcases hh with hsmall|hlarge
    · have := hthin.rank (by omega)
      omega
    rw [← h₁] at hlarge
    have := hthin.rank_slack (b := 1) (by omega) (by omega)
    omega
  have hd : Disjoint U (S \ U) := disjoint_sdiff_self_right
  have hlim := ranked_budget (b := 14) ht (by omega) (by omega : k-7 ≤ k-2)
    (by omega) (by omega : #(S \ U)+1 ≤ 2*(k-7)+14) h.outer hd
    (fun _ hs' hp hq => h.no_short_both hg hu hr hf hs' hp (by omega))
  have heq : #U = k+1 := by
    by_contra! hne
    have h₁ : #U = k := by omega
    rw [← h₁,tri_step] at hc
    omega
  rw [← heq] at hc
  exact ⟨heq,by omega,by omega,he⟩

theorem upper_second (hg : Good X k) (hk : 57 ≤ k) (hs : #S+2 ≤ 3*k) :
    ec X S + (k+1) ≤ tri (k+1) + #S + 2 := by
  by_contra! hn
  have hab : AboveTwo X S k := by unfold AboveTwo;omega
  obtain ⟨U,h⟩ := exists_largest X S
  obtain ⟨he,hd,_,_⟩ := h.ranked_center hg hab hk (by omega) (Or.inl hs)
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := ec_cap X U
  have ht := h.dense_thin hd
  have hm := ht.rank (by omega)
  rw [← he] at hn
  obtain ⟨T,hT,hp,hl,hr⟩ := Cycles.half_relative (X := X) h.sub (by omega) hm
  have hlow := hr.excess hp (ht.sub hT) (by omega)
  have hhigh := h.no_excess hg hd (by omega) hT (by omega)
  omega

theorem upper_third (hg : Good X k) (hk : 57 ≤ k) (hs : #S+1 ≤ 3*k) :
    ec X S + (k+1) ≤ tri (k+1) + #S + 3 := by
  by_contra! hn
  have hab : AboveTwo X S k := by unfold AboveTwo;omega
  have hl : #S+1 = 3*k := by
    by_contra! hh
    have := upper_second (S := S) hg hk (by omega)
    omega
  have hm (v) (hv : v ∈ S) : 3 ≤ #(holes X S v) := by
    have he := card_erase_add_one hv
    have hh := upper_second (S := S.erase v) hg hk (by omega)
    have := ec_erase X hv
    omega
  obtain ⟨U,h⟩ := exists_largest X S
  obtain ⟨he,_,hlim,hcap⟩ := h.ranked_center hg hab hk hs (Or.inr (by omega))
  have ha := card_sdiff_add_card_eq_card h.sub
  have hmin := min_three_count h.sub hm
  omega

theorem exact_second_full (hk : 57 ≤ k) (hl : 5*k ≤ 2*n) (hu : n+2 ≤ 3*k) :
    IsLeast (costs n k) (joinSize n k - 2) := by
  have hm : ∀ m ∈ costs n k, joinSize n k - 2 ≤ m := by
    rintro m ⟨X,hx,hm,hg⟩
    have hn : #(univ : Finset (Fin n)) = n := by simp
    have hb := upper_second (S := univ) hg hk (by omega)
    have hc := card_sdiff_add_card_eq_card hx
    rw [pair_count,hn] at hc
    unfold ec at hb
    have := join_arith (k := k) (n := n) (by omega)
    omega
  obtain ⟨X,hx,hg,he⟩ := Theta.witness (by omega : 7 ≤ k) hl
  have hm' : #X ∈ costs n k := ⟨X,hx,rfl,hg⟩
  have := hm _ hm'
  exact ⟨(show #X = joinSize n k - 2 by omega) ▸ hm',hm⟩

open SimpleGraph
open scoped Classical

/-- The whole second interval, up to but excluding the third transition. -/
theorem second_interval (hk : 57 ≤ k) (hl : 5*k ≤ 2*n) (hu : n+2 ≤ 3*k) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ s : Finset (Fin n), #s = k+2 → ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v}
      ((n-(k+1))*k + (n-(k+1)).choose 2 - 2) := by
  rw [graph_costs]
  exact exact_second_full hk hl hu

end Stars614

/-! ## Four paths for the third saving -/

open Finset
namespace Stars614.Lanes
open Stars614.Theta (seg in_seg seg_card split_count)

variable {n k p c m x y : ℕ} {v w : Fin n} {S : Finset (Fin n)}

/- The vertices [0,p) are branch vertices, with p = 2 or 4. Four paths run
from a left vertex (0 or 2) to a right vertex (1 or 3), each with m internal
vertices, interleaved in [p,c) with stride four. In the four-vertex case
also include the two edges joining each pair on the same side. -/
structure Data (n k p c m : ℕ) : Prop where
  hm : 5 ≤ m
  he : p = 2 ∧ k = 2*m+2 ∨ p = 4 ∧ k = 2*m+3
  hc : c = p+4*m
  hn : n = c+k+1

theorem Data.bounds (h : Data n k p c m) :
    2 ≤ p ∧ p ≤ 4 ∧ p+20 ≤ c ∧ c+k+1 = n ∧ c+2 = 2*k := by
  obtain ⟨_,_,_,_⟩ := h
  omega

def left (p x : ℕ) := if p = 4 then x%4 - x%2 else 0
def right (p x : ℕ) := if p = 4 then 1 + 2*(x%2) else 1

theorem ends (h : Data n k p c m) (x : ℕ) :
    left p x < p ∧ right p x < p ∧ (left p x = 0 ∨ left p x = 2) ∧
    (right p x = 1 ∨ right p x = 3) := by
  have hb := h.bounds
  unfold left right
  split <;> omega

theorem ends_differ (h : Data n k p c m) (x y : ℕ) : left p x ≠ right p y := by
  have := ends h x
  have := ends h y
  omega

def step (p c x y : ℕ) : Prop :=
  p ≤ x ∧ x < c ∧
    ((p ≤ y ∧ y < c ∧ (x+4 = y ∨ y+4 = x)) ∨
    (x < p+4 ∧ y = left p x) ∨ (c ≤ x+4 ∧ y = right p x))

def link (p c x y : ℕ) : Prop :=
  step p c x y ∨ step p c y x ∨
  (x < p ∧ y < p ∧ (x+2 = y ∨ y+2 = x)) ∨
  (c ≤ x ∧ c ≤ y) ∨ (x = 0 ∧ y = c) ∨ (x = c ∧ y = 0)

instance (p c x y : ℕ) : Decidable (link p c x y) := by
  unfold link step
  infer_instance

theorem symmetric (h : link p c x y) : link p c y x := by
  unfold link at *
  tauto

def graph (n p c : ℕ) : Finset (Sym2 (Fin n)) :=
  (pairs univ).filter fun e => ¬∃ x y : Fin n, e = s(x,y) ∧ link p c x y

theorem valid (n p c : ℕ) : graph n p c ⊆ pairs univ := filter_subset _ _

theorem hole : w ∈ holes (graph n p c) S v ↔ w ∈ S ∧ w ≠ v ∧ link p c v w := by
  rw [mem_holes]
  refine and_congr_right fun _ => and_congr_right fun hn => ?_
  have hp : s(v,w) ∈ pairs univ := mem_pairs.mpr ⟨mem_univ _,mem_univ _,hn.symm⟩
  simp only [graph,mem_filter,hp,true_and,not_not]
  constructor
  · rintro ⟨a,b,he,h⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact symmetric h
  · exact fun h => ⟨v,w,rfl,h⟩

theorem interior (h : Data n k p c m) (hx : p ≤ x ∧ x < c) :
    link p c x y ↔ y = (if x < p+4 then left p x else x-4) ∨
                   y = (if c ≤ x+4 then right p x else x+4) := by
  have h₁ := ends h x
  have h₂ := ends h y
  have hb := h.bounds
  unfold link step
  split <;> split <;> omega

theorem degree (h : Data n k p c m) (hv : v ∈ seg n p c) :
    #(holes (graph n p c) univ v) = 2 := by
  have hi := in_seg.mp hv
  have hb := h.bounds
  have he := ends h v
  let u : Fin n := ⟨if v.val < p+4 then left p v else v.val-4,by split <;> omega⟩
  let z : Fin n := ⟨if c ≤ v.val+4 then right p v else v.val+4,by split <;> omega⟩
  have hd : u ≠ z := by simp only [u,z,Ne,Fin.ext_iff];split <;> split <;> omega
  have hh : holes (graph n p c) univ v = {u,z} := by
    ext w
    rw [hole,interior h hi]
    simp only [mem_univ,true_and,Ne,Fin.ext_iff,mem_insert,mem_singleton,u,z]
    split <;> split <;> omega
  rw [hh,card_pair hd]

theorem adjacent (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hv : v ∈ S) (hi : v ∈ seg n p c) (hl : link p c v w) : w ∈ S := by
  have he : holes (graph n p c) S v = holes (graph n p c) univ v :=
    eq_of_subset_of_card_le (holes_mono _ (subset_univ _) v)
      ((degree h hi).trans_le (hs v hv))
  have hb := h.bounds
  have hx := in_seg.mp hi
  have hu := ends h v
  have hn : w ≠ v := by
    have := (interior h hx).mp hl
    split at this <;> split at this <;> omega
  exact holes_sub _ _ _ (he.symm ▸ (hole.mpr ⟨mem_univ _,hn,hl⟩) :
    w ∈ holes (graph n p c) S v)

theorem consecutive (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hv : v ∈ S) (hi : v ∈ seg n p c) (hw : w ∈ seg n p c)
    (he : v.val+4 = w.val ∨ w.val+4 = v.val) : w ∈ S :=
  adjacent h hs hv hi (Or.inl ⟨(in_seg.mp hi).1,(in_seg.mp hi).2,
    Or.inl ⟨(in_seg.mp hw).1,(in_seg.mp hw).2,he⟩⟩)

theorem propagate (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hv : v ∈ S) (hi : v ∈ seg n p c) (hw : w ∈ seg n p c)
    (he : v.val%4 = w.val%4) : w ∈ S := by
  have hb := h.bounds
  have hvi := in_seg.mp hi
  have hwi := in_seg.mp hw
  suffices stepN : ∀ d : ℕ, ∀ z : Fin n, p ≤ z.val → z.val < c → v.val%4 = z.val%4 →
      v.val ≤ z.val + d → z.val ≤ v.val + d → z ∈ S by
    exact stepN n w hwi.1 hwi.2 he (by omega) (by omega)
  intro d
  induction d with
  | zero =>
    intro z _ _ _ hlo hhi
    rwa [show z = v by omega]
  | succ d ih =>
    intro z h₁ h₂ hz hlo hhi
    by_cases heq : v = z
    · exact heq ▸ hv
    by_cases hlt : v.val < z.val
    · let y : Fin n := ⟨z.val-4,by omega⟩
      have hy : y.val = z.val-4 := rfl
      have hy' := ih y (by omega) (by omega) (by omega) (by omega) (by omega)
      exact consecutive h hs hy' (in_seg.mpr (by omega)) (in_seg.mpr ⟨h₁,h₂⟩) (by omega)
    let y : Fin n := ⟨z.val+4,by omega⟩
    have hy : y.val = z.val+4 := rfl
    have hy' := ih y (by omega) (by omega) (by omega) (by omega) (by omega)
    exact consecutive h hs hy' (in_seg.mpr (by omega)) (in_seg.mpr ⟨h₁,h₂⟩) (by omega)

end Stars614.Lanes

/-! ## Interior vertices occur in whole paths -/

open Finset
namespace Stars614.Lanes
open Stars614.Theta (seg in_seg seg_card split_count)

variable {n k p c m x y : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem count_paths (h : Data n k p c m) (hs : Supported (graph n p c) S) :
    #(S ∩ seg n p c) = #(S ∩ seg n (c-4) c) * m := by
  have hc := h.hc
  have hm := h.hm
  have hb := h.bounds
  let f : Fin n × ℕ → Fin n := fun z => ⟨z.1.val-4*z.2, by omega⟩
  have hf (z : Fin n × ℕ) : (f z).val = z.1.val-4*z.2 := rfl
  rw [← card_range m, ← card_product]
  symm
  refine card_bij (fun z _ => f z) ?_ ?_ ?_
  · rintro ⟨t,i⟩ hi
    simp only [mem_product,mem_inter,in_seg,mem_range] at hi
    have hh : (f (t,i)).val = t.val-4*i := rfl
    have hh' : f (t,i) ∈ seg n p c := in_seg.mpr (by omega)
    exact mem_inter.mpr ⟨propagate h hs hi.1.1 (in_seg.mpr (by omega)) hh' (by omega),hh'⟩
  · rintro ⟨t,i⟩ hi ⟨u,j⟩ hj he
    simp only [mem_product,mem_inter,in_seg,mem_range] at hi hj
    have he' := congrArg Fin.val he
    simp only [hf] at he'
    exact Prod.ext (Fin.ext (by dsimp;omega)) (by dsimp;omega)
  intro v hv
  have hi := in_seg.mp (mem_inter.mp hv).2
  let i := (c-1-v.val)/4
  have hi' : i = (c-1-v.val)/4 := rfl
  let t : Fin n := ⟨v.val+4*i,by omega⟩
  have ht : t.val = v.val+4*i := rfl
  have hx := propagate h hs (mem_inter.mp hv).1 (mem_inter.mp hv).2
    (show t ∈ seg n p c from in_seg.mpr (by omega)) (by omega)
  refine ⟨(t,i),mem_product.mpr ⟨mem_inter.mpr ⟨hx,in_seg.mpr (show c-4 ≤ t.val ∧ t.val < c by omega)⟩,
    mem_range.mpr (show i < m by omega)⟩,?_⟩
  exact Fin.ext (show t.val-4*i = v.val by omega)

theorem both (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hv : v ∈ S ∩ seg n (c-4) c) :
    (∃ a ∈ S ∩ seg n 0 p, a.val = left p v) ∧
    (∃ b ∈ S ∩ seg n 0 p, b.val = right p v) := by
  obtain ⟨hv,hv'⟩ := mem_inter.mp hv
  have ht := in_seg.mp hv'
  have hb := h.bounds
  have hc := h.hc
  have he := ends h v
  let a : Fin n := ⟨left p v,by omega⟩
  let b : Fin n := ⟨right p v,by omega⟩
  let t : Fin n := ⟨v.val+4-4*m,by omega⟩
  have ha : a.val = left p v := rfl
  have hb' : b.val = right p v := rfl
  have hw : t.val = v.val+4-4*m := rfl
  have hvp : v ∈ seg n p c := in_seg.mpr (by omega)
  have htp : t ∈ seg n p c := in_seg.mpr (by omega)
  have hts := propagate h hs hv hvp htp (by omega)
  have heta : a.val = left p t := by rw [ha];unfold left;split <;> omega
  have h₁ : a ∈ S := adjacent h hs hts htp
    (Or.inl ⟨by omega,by omega,Or.inr (Or.inl ⟨by omega,heta⟩)⟩)
  have h₂ : b ∈ S := adjacent h hs hv hvp
    (Or.inl ⟨by omega,by omega,Or.inr (Or.inr ⟨by omega,hb'⟩)⟩)
  exact ⟨⟨a,mem_inter.mpr ⟨h₁,in_seg.mpr (by omega)⟩,ha⟩,
    ⟨b,mem_inter.mpr ⟨h₂,in_seg.mpr (by omega)⟩,hb'⟩⟩

theorem decomposition (h : Data n k p c m) (hs : Supported (graph n p c) S) :
    #S = #(S ∩ seg n 0 p) + #(S ∩ seg n (c-4) c)*m + #(S ∩ seg n c n) := by
  have hb := h.bounds
  have he := split_count S (Nat.zero_le c) (show c ≤ n by omega)
  have hfull : S ∩ seg n 0 n = S := inter_eq_left.mpr
    (fun v _ => in_seg.mpr ⟨Nat.zero_le _,v.isLt⟩)
  rw [hfull,split_count S (Nat.zero_le p) (show p ≤ c by omega),count_paths h hs] at he
  exact he

end Stars614.Lanes

/-! ## Any obstruction must contain at least two paths -/

open Finset
namespace Stars614.Lanes
open Stars614.Theta (seg in_seg seg_card split_count)

variable {n k p c m x y : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem inner (h : Data n k p c m) (hx : c ≤ x) :
    link p c x y ↔ c ≤ y ∨ x = c ∧ y = 0 := by
  have hb := h.bounds
  have he := ends h y
  unfold link step
  omega

theorem clique_count (h : Data n k p c m) (hs : Supported (graph n p c) S) :
    #(S ∩ seg n c n) ≤ k+1 ∧ (#(S ∩ seg n c n) = 0 ∨ 3 ≤ #(S ∩ seg n c n)) := by
  have hn := h.hn
  have hh := card_le_card (inter_subset_right : S ∩ seg n c n ⊆ seg n c n)
  rw [seg_card le_rfl] at hh
  refine ⟨by omega,?_⟩
  by_cases hp : #(S ∩ seg n c n) = 0
  · exact Or.inl hp
  have hv : ∃ x ∈ S, c < x.val := by
    by_contra! hr
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
    obtain ⟨hx,hxc⟩ := mem_inter.mp hx
    have h' := in_seg.mp hxc
    have hx' := hr x hx
    have hl : #(holes (graph n p c) S x) ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      rw [hole,inner h h'.1] at hy hz
      have h₁ := hr y hy.1
      have h₂ := hr z hz.1
      simp only [Ne,Fin.ext_iff] at hy hz
      exact Fin.ext (by omega)
    have := hs x hx
    omega
  obtain ⟨x,hx,ht⟩ := hv
  have ha : holes (graph n p c) S x ⊆ (S ∩ seg n c n).erase x := by
    intro y hy
    rw [hole,inner h ht.le] at hy
    exact mem_erase.mpr ⟨hy.2.1,mem_inter.mpr ⟨hy.1,in_seg.mpr (by omega)⟩⟩
  have hh' := (hs x hx).trans (card_le_card ha)
  rw [card_erase_of_mem (mem_inter.mpr ⟨hx,in_seg.mpr (by omega)⟩)] at hh'
  exact Or.inr (by omega)

theorem has_terminal (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hk : #S = k+2) : (S ∩ seg n (c-4) c).Nonempty := by
  by_contra ht
  have hb := h.bounds
  have hzero := count_paths h hs
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty,zero_mul] at hzero
  have skip (y : Fin n) (hy : y ∈ S) : y.val < p ∨ c ≤ y.val := by
    by_contra! hn
    have : 0 < #(S ∩ seg n p c) := card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,in_seg.mpr hn⟩⟩
    omega
  have hbnd (x : Fin n) (hx : x ∈ S) (hp : x.val < p) : x.val = 0 := by
    by_contra hn
    have hl : #(holes (graph n p c) S x) ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      rw [hole] at hy hz
      have hy' := skip y hy.1
      have hz' := skip z hz.1
      unfold link step at hy hz
      exact Fin.ext (by omega)
    have := hs x hx
    omega
  have hle := (clique_count h hs).1
  have hn : ¬ S ⊆ seg n c n := by intro hh;rw [inter_eq_left.mpr hh] at hle;omega
  obtain ⟨x,hx,he⟩ := not_subset.mp hn
  rw [in_seg] at he
  have hx₀ := hbnd x hx ((skip x hx).resolve_right (by omega))
  have hl : #(holes (graph n p c) S x) ≤ 1 := by
    apply card_le_one.mpr
    have hlim (y : Fin n) (hy : y ∈ holes (graph n p c) S x) : y.val = c := by
      obtain ⟨hy,_,hd⟩ := hole.mp hy
      have hy' := skip y hy
      have hy₀ := hbnd y hy
      unfold link step at hd
      omega
    intro y hy z hz
    exact Fin.ext ((hlim y hy).trans (hlim z hz).symm)
  have := hs x hx
  omega

theorem right_hole (h : Data n k p c m) (hx : x < p) (hr : x = 1 ∨ x = 3)
    (hl : link p c x y) :
    (y < p ∧ (y = 1 ∨ y = 3) ∧ y ≠ x) ∨ c-4 ≤ y ∧ y < c ∧ right p y = x := by
  have hb := h.bounds
  have he := ends h y
  unfold link step at hl
  omega

theorem right_needs_path (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hv : v ∈ S) (hp : v.val < p) (hr : v.val = 1 ∨ v.val = 3) :
    ∃ t ∈ S ∩ seg n (c-4) c, right p t = v.val := by
  by_contra! he
  have hlim (y : Fin n) (hy : y ∈ holes (graph n p c) S v) :
      (y.val = 1 ∨ y.val = 3) ∧ y.val ≠ v.val := by
    obtain ⟨hy,_,hl⟩ := hole.mp hy
    rcases right_hole h hp hr hl with hh|hh
    · exact hh.2
    exact (he y (mem_inter.mpr ⟨hy,in_seg.mpr ⟨hh.1,hh.2.1⟩⟩) hh.2.2).elim
  have hl : #(holes (graph n p c) S v) ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    have h₁ := hlim y hy
    have h₂ := hlim z hz
    exact Fin.ext (by omega)
  have := hs v hv
  omega

theorem two_paths (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hk : #S = k+2) : 1 < #(S ∩ seg n (c-4) c) := by
  by_contra! he
  obtain ⟨t,ht⟩ := has_terminal h hs hk
  obtain ⟨v,hv,hv'⟩ := (both h hs ht).2
  have hp := (in_seg.mp (mem_inter.mp hv).2).2
  have hr := (ends h t).2.2.2
  rw [← hv'] at hr
  have hsub : holes (graph n p c) S v ⊆ S ∩ seg n (c-4) c := by
    intro y hy
    obtain ⟨hy,_,hl⟩ := hole.mp hy
    rcases right_hole h hp hr hl with hh|hh
    · obtain ⟨z,hz,heq⟩ := right_needs_path h hs hy hh.1 hh.2.1
      rw [card_le_one.mp he z hz t ht,← hv'] at heq
      exact (hh.2.2 heq.symm).elim
    exact mem_inter.mpr ⟨hy,in_seg.mpr ⟨hh.1,hh.2.1⟩⟩
  exact Nat.not_lt_of_le ((card_le_card hsub).trans he) (hs v (mem_inter.mp hv).1)

end Stars614.Lanes

/-! ## Excluding the forbidden size -/

open Finset
namespace Stars614.Lanes
open Stars614.Theta (seg in_seg seg_card split_count)

variable {n k p c m x y : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem branch_count (h : Data n k p c m) (hs : Supported (graph n p c) S)
    (hk : #S = k+2) :
    p/2+1 ≤ #(S ∩ seg n 0 p) ∧ #(S ∩ seg n 0 p) ≤ p := by
  have hb := h.bounds
  have hi := card_le_card (inter_subset_right : S ∩ seg n 0 p ⊆ seg n 0 p)
  rw [seg_card (by omega),Nat.sub_zero] at hi
  refine ⟨?_,hi⟩
  obtain ⟨v,hv,w,hw,hd⟩ := one_lt_card.mp (two_paths h hs hk)
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := both h hs hv
  have hab : a ≠ b := fun he => ends_differ h v v
    (ha'.symm.trans ((congrArg Fin.val he).trans hb'))
  by_cases hp : p = 2
  · rw [show p/2+1=2 by omega]
    exact one_lt_card.mpr ⟨a,ha,b,hb,hab⟩
  have hp' : p = 4 := by have := h.he;omega
  obtain ⟨⟨d,hd₁,hd'⟩,⟨e,he₁,he'⟩⟩ := both h hs hw
  have h₁ : a ≠ e := fun he => ends_differ h v w
    (ha'.symm.trans ((congrArg Fin.val he).trans he'))
  have h₂ : b ≠ d := fun he => ends_differ h w v
    (hd'.symm.trans ((congrArg Fin.val he.symm).trans hb'))
  have hne : a ≠ d ∨ b ≠ e := by
    have h₃ := in_seg.mp (mem_inter.mp hv).2
    have h₄ := in_seg.mp (mem_inter.mp hw).2
    simp only [Ne,Fin.ext_iff,ha',hb',hd',he',left,right,hp',if_true]
    omega
  rw [show p/2+1=3 by omega]
  rcases hne with hne|hne
  · exact two_lt_card.mpr ⟨a,ha,b,hb,d,hd₁,hab,hne,h₂⟩
  exact two_lt_card.mpr ⟨a,ha,b,hb,e,he₁,hab,h₁,hne⟩

theorem good (h : Data n k p c m) : Good (graph n p c) k := by
  intro S hk
  by_contra! hh
  have hs : Supported (graph n p c) S := hh
  have he := decomposition h hs
  have ht := two_paths h hs hk
  have hb := branch_count h hs hk
  have hw := clique_count h hs
  have hm := h.hm
  have hp := h.he
  have htwo : #(S ∩ seg n (c-4) c) = 2 := by
    by_contra! hn
    have := Nat.mul_le_mul_right m (show 3 ≤ #(S ∩ seg n (c-4) c) by omega)
    omega
  rw [htwo] at he
  omega

end Stars614.Lanes

/-! ## Counting edges for both parities -/

open Finset
namespace Stars614.Lanes
open Stars614.Theta (seg in_seg seg_card split_count)

variable {n k p c m x y : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem center_edges (h : Data n k p c m) :
    ec (graph n p c) (seg n c n) = tri (k+1) := by
  have hn := h.hn
  have ho : pairs (seg n c n) \ graph n p c = pairs (seg n c n) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      rw [mem_sdiff]
      refine ⟨And.left,fun he => ⟨he,?_⟩⟩
      obtain ⟨hv,hw,_⟩ := mem_pairs.mp he
      have hv' := in_seg.mp hv
      have hw' := in_seg.mp hw
      intro hb
      exact (mem_filter.mp hb).2 ⟨v,w,rfl,Or.inr (Or.inr (Or.inr (Or.inl ⟨hv'.1,hw'.1⟩)))⟩
  rw [ec,ho,pair_count,seg_card le_rfl,show n-c = k+1 by omega]

theorem short_edges (h : Data n k p c m) (hh : seg n 0 p ⊆ S) :
    p-2 ≤ ec (graph n p c) S := by
  have hb := h.bounds
  rcases h.he with hp|hp
  · rw [hp.1];exact Nat.zero_le _
  have hp' := hp.1
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let d : Fin n := ⟨2,by omega⟩
  let e : Fin n := ⟨3,by omega⟩
  have ha : a.val = 0 := rfl
  have hb' : b.val = 1 := rfl
  have hd : d.val = 2 := rfl
  have he : e.val = 3 := rfl
  have hmem (v w : Fin n) (hv : v.val < p) (hw : w.val < p) (hd : v.val+2 = w.val) :
      s(v,w) ∈ pairs S \ graph n p c := by
    refine mem_sdiff.mpr ⟨mem_pairs.mpr ⟨hh (in_seg.mpr (by omega)),
      hh (in_seg.mpr (by omega)),by omega⟩,?_⟩
    intro hne
    exact (mem_filter.mp hne).2 ⟨v,w,rfl,Or.inr (Or.inr (Or.inl ⟨hv,hw,Or.inl hd⟩))⟩
  have hne : s(a,d) ≠ s(b,e) := by
    rw [Ne,Sym2.eq_iff]
    omega
  rw [show p-2=2 by omega]
  exact one_lt_card.mpr ⟨_,hmem a d (by omega) (by omega) rfl,
    _,hmem b e (by omega) (by omega) rfl,hne⟩

theorem rest_lower (h : Data n k p c m) :
    tri (k+1) + (p-2) + 1 ≤ ec (graph n p c) (univ \ seg n p c) := by
  let C := seg n c n
  let R := univ \ seg n p c
  let X := graph n p c
  have hb := h.bounds
  have hsub : C ⊆ R := by
    intro v hv
    have := in_seg.mp hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun hp => by have := in_seg.mp hp;omega⟩
  have hh : seg n 0 p ⊆ R \ C := by
    intro v hv
    have := in_seg.mp hv
    simp only [R,C,mem_sdiff,in_seg,mem_univ,true_and]
    omega
  let z : Fin n := ⟨0,by omega⟩
  let w : Fin n := ⟨c,by omega⟩
  have hz : z.val = 0 := rfl
  have hw : w.val = c := rfl
  have hle : 1 ≤ cut X (R \ C) C := by
    have hz' : z ∈ R \ C := hh (in_seg.mpr (by omega))
    apply le_trans _ (cut_le X (singleton_subset_iff.mpr hz') (Subset.rfl : C ⊆ C))
    rw [cut,sum_singleton]
    exact card_pos.mpr ⟨w,hole.mpr ⟨in_seg.mpr (by omega),by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,hw⟩))))⟩⟩
  have he := expand X hsub
  have hm : p-2 ≤ ec X (R \ C) := short_edges h hh
  have ecC : ec X C = tri (k+1) := center_edges h
  change _ ≤ ec X R
  omega

theorem eight (h : Data n k p c m) :
    8 ≤ cut (graph n p c) (seg n p c) (univ \ seg n p c) := by
  let P := seg n p c
  let R := univ \ P
  let X := graph n p c
  let F := seg n p (p+4)
  let T := seg n (c-4) c
  have hb := h.bounds
  have hd : Disjoint F T := by
    apply disjoint_left.mpr
    intro v hv hv'
    have h₁ := in_seg.mp hv
    have h₂ := in_seg.mp hv'
    omega
  have hi (v) (hv : v ∈ F ∪ T) :
      p ≤ v.val ∧ v.val < c ∧ (v.val < p+4 ∨ c ≤ v.val+4) := by
    simp only [F,T,mem_union,in_seg] at hv
    omega
  have hsub : F ∪ T ⊆ P := fun v hv => in_seg.mpr ⟨(hi v hv).1,(hi v hv).2.1⟩
  apply le_trans _ (cut_le X hsub (Subset.rfl : R ⊆ R))
  have hlim (v) (hv : v ∈ F ∪ T) : 1 ≤ #(holes X R v) := by
    obtain ⟨hl,hu,ho⟩ := hi v hv
    have he := ends h v
    have hmem (w : Fin n) (hw : w.val < p) : w ∈ R :=
      mem_sdiff.mpr ⟨mem_univ _,fun h' => Nat.not_lt_of_ge (in_seg.mp h').1 hw⟩
    apply card_pos.mpr
    rcases ho with ho|ho
    · let w : Fin n := ⟨left p v,by omega⟩
      have hw : w.val = left p v := rfl
      exact ⟨w,hole.mpr ⟨hmem w (by omega),by omega,
        Or.inl ⟨hl,hu,Or.inr (Or.inl ⟨ho,hw⟩)⟩⟩⟩
    let w : Fin n := ⟨right p v,by omega⟩
    have hw : w.val = right p v := rfl
    exact ⟨w,hole.mpr ⟨hmem w (by omega),by omega,
      Or.inl ⟨hl,hu,Or.inr (Or.inr ⟨ho,hw⟩)⟩⟩⟩
  have hm := sum_le_sum (s := F ∪ T) hlim
  rw [sum_const,smul_eq_mul,mul_one,card_union_of_disjoint hd,
    show #F = 4 by unfold F;rw [seg_card (by omega)];omega,
    show #T = 4 by unfold T;rw [seg_card (by omega)];omega] at hm
  exact hm

theorem edges (h : Data n k p c m) :
    tri (k+1) + (n-(k+1)) + 3 ≤ ec (graph n p c) univ := by
  let P := seg n p c
  let R := univ \ P
  let X := graph n p c
  have hb := h.bounds
  have hd : Disjoint P R := disjoint_sdiff_self_right
  have hu : P ∪ R = univ := union_sdiff_of_subset (subset_univ _)
  have hcut : 8 ≤ cut X P R := eight h
  have ht : cut X P univ = 2*(c-p) := by
    calc
      _ = ∑ _ ∈ P, (2 : ℕ) := sum_congr rfl (fun _ hv => degree h hv)
      _ = _ := by rw [sum_const,smul_eq_mul,show #P = c-p from seg_card (by omega),Nat.mul_comm]
  have hh := cut_right X P hd
  rw [hu,ht,twice_ec] at hh
  have he := ec_union X hd
  rw [hu] at he
  have hr : tri (k+1) + (p-2) + 1 ≤ ec X R := rest_lower h
  change _ ≤ ec X univ
  omega

end Stars614.Lanes

/-! ## The value at the third transition -/

open Finset
namespace Stars614
variable {n k : ℕ}

theorem Lanes.witness (hk : 12 ≤ k) (hn : n+1 = 3*k) :
    ∃ X : Finset (Sym2 (Fin n)), X ⊆ pairs univ ∧ Good X k ∧
      #X+3 ≤ joinSize n k := by
  let m := k/2-1
  let p := 2+2*(k%2)
  let c := 2*k-2
  have hp : Data n k p c m := by unfold m p c;constructor <;> omega
  have hx := valid n p c
  refine ⟨_,hx,good hp,?_⟩
  have he := card_sdiff_add_card_eq_card hx
  have hl := edges hp
  rw [pair_count,card_univ,Fintype.card_fin] at he
  unfold ec at hl
  have := join_arith (n := n) (k := k) (by omega)
  omega

theorem exact_third (hk : 57 ≤ k) (hl : n+1 = 3*k) :
    IsLeast (costs n k) (joinSize n k - 3) := by
  have hm : ∀ m ∈ costs n k, joinSize n k - 3 ≤ m := by
    rintro m ⟨X,hx,hm,hg⟩
    have hn : #(univ : Finset (Fin n)) = n := by simp
    have hb := upper_third (S := univ) hg hk (by omega)
    have hc := card_sdiff_add_card_eq_card hx
    rw [pair_count,hn] at hc
    unfold ec at hb
    have := join_arith (k := k) (n := n) (by omega)
    omega
  obtain ⟨X,hx,hg,he⟩ := Lanes.witness (by omega : 12 ≤ k) hl
  have hm' : #X ∈ costs n k := ⟨X,hx,rfl,hg⟩
  have := hm _ hm'
  exact ⟨(show #X = joinSize n k - 3 by omega) ▸ hm',hm⟩

open SimpleGraph
open scoped Classical

/-- The exact value at the first order with a three-edge saving. -/
theorem third_correction (hk : 57 ≤ k) (hn : n = 3*k-1) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ s : Finset (Fin n), #s = k+2 → ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v}
      ((n-(k+1))*k + (n-(k+1)).choose 2 - 3) := by
  rw [graph_costs]
  exact exact_third hk (by omega)

end Stars614

/-! ## The full interval -/

open Finset
namespace Stars614
open SimpleGraph
open scoped Classical

/-- The correction in the local-star minimum for k ≥ 57 and k+2 ≤ n ≤ 3k-1. -/
def firstThree (n k : ℕ) : ℕ :=
  if n ≤ 2*k then 0 else if 2*n < 5*k then 1 else if n+2 ≤ 3*k then 2 else 3

/-- Exact answer through the third saving, including an extremal graph. -/
theorem through_three {n k : ℕ} (hk : 57 ≤ k) (hl : k+2 ≤ n) (hu : n ≤ 3*k-1) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ s : Finset (Fin n), #s = k+2 → ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v}
      ((n-(k+1))*k + (n-(k+1)).choose 2 - firstThree n k) := by
  unfold firstThree
  split
  · exact join_formula hl (by omega)
  split
  · exact first_correction hk (by omega) (by omega)
  split
  · exact second_interval hk (by omega) (by omega)
  exact third_correction hk (by omega)

end Stars614
