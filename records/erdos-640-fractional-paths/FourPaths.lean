/-
Tanmay Patil with OpenAI Codex, 20 December 2026.
See FOUR.md for the argument and earlier work. Requires FractionalPaths.lean.
-/
import FractionalPaths
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Four-colorable unions of paths and large fractional chromatic number

The main result is PathSpan.four_fractional_paths. The global bound on
the cost of a fractional coloring, the number of paths, and the lower
bound on the length of any odd closed walk are arbitrary. Paths may overlap.

Shubham Milind Phal with Gemini gave the first Open Math Agents solution to
Erdős 640 in PR 192872, with three colors for the ordinary chromatic setting.
This module extends our fractional construction by coordinating two sparse
samples and allowing color prescriptions on finitely many labels.
-/

noncomputable section

/- Finite color prescriptions and extending them by compactness on a finite set. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {B V : Type} {F : SimpleGraph B} {G : SimpleGraph V} {g h k : ℕ}

def ProperOn (F : SimpleGraph B) (W : Finset B) (c : B → Bool) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, F.Adj x y → c x ≠ c y

def SmallTwo (F : SimpleGraph B) (g : ℕ) : Prop :=
  ∀ W : Finset B, #W ≤ g → ∃ c : B → Bool, ProperOn F W c

def Robust (F : SimpleGraph B) (Z : Finset B) (c : B → Bool) (h : ℕ) : Prop :=
  ∀ W : Finset B, #W ≤ h → ∃ d : B → Bool,
    (∀ x ∈ Z, d x = c x) ∧ ProperOn F W d

theorem SmallTwo.mono (hs : SmallTwo F g) (hg : h ≤ g) : SmallTwo F h :=
  fun W hw => hs W (hw.trans hg)

theorem SmallTwo.map (hs : SmallTwo F g) (f : V → B)
    (hf : ∀ x y, G.Adj x y → F.Adj (f x) (f y)) : SmallTwo G g := by
  intro W hw
  obtain ⟨c,hc⟩ := hs (W.image f) (card_image_le.trans hw)
  exact ⟨c ∘ f,fun x hx y hy hadj =>
    hc (f x) (mem_image_of_mem _ hx) (f y) (mem_image_of_mem _ hy) (hf _ _ hadj)⟩

theorem SmallTwo.empty (hs : SmallTwo F g) (c : B → Bool) : Robust F ∅ c g := by
  intro W hw
  obtain ⟨d,hd⟩ := hs W hw
  exact ⟨d,by simp,hd⟩

theorem SmallTwo.single (hs : SmallTwo F g) (b : B) (a : Bool) :
    Robust F {b} (fun _ => a) g := by
  intro W hw
  obtain ⟨d,hd⟩ := hs W hw
  by_cases h : d b = a
  · exact ⟨d,by simpa using h,hd⟩
  have hn : (!d b) = a := by cases hd' : d b <;> cases a <;> simp_all
  exact ⟨fun x => !d x,by simpa using hn,fun x hx y hy hxy =>
    fun he => hd x hx y hy hxy (by simpa using he)⟩

variable {Z : Finset B} {c : B → Bool}

theorem Robust.on_pins (hr : Robust F Z c h) (hh : 2 ≤ h) :
    ProperOn F Z c := by
  intro x hx y hy hxy
  have hsize : #({x,y} : Finset B) ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨d,hd,hp⟩ := hr _ (hsize.trans hh)
  rw [← hd x hx, ← hd y hy]
  exact hp _ (by simp) _ (by simp) hxy

theorem Robust.map (hr : Robust F Z c h) (f : V → B)
    (hf : ∀ x y, G.Adj x y → F.Adj (f x) (f y)) (A : Finset V)
    (ha : ∀ x ∈ A, f x ∈ Z) : Robust G A (c ∘ f) h := by
  intro W hw
  obtain ⟨d,hd,hp⟩ := hr (W.image f) (card_image_le.trans hw)
  exact ⟨d ∘ f, fun x hx => hd _ (ha x hx),fun x hx y hy hxy =>
    hp (f x) (mem_image_of_mem _ hx) (f y) (mem_image_of_mem _ hy) (hf _ _ hxy)⟩

theorem Robust.mono (hr : Robust F Z c g) (hg : h ≤ g) : Robust F Z c h :=
  fun W hw => hr W (hw.trans hg)

theorem Robust.shrink (hr : Robust F Z c g) {W : Finset B} (hw : W ⊆ Z) :
    Robust F W c g := by
  intro A ha
  obtain ⟨d,hd,hp⟩ := hr A ha
  exact ⟨d,fun x hx => hd _ (hw hx),hp⟩

/-- If neither value at a new vertex worked, combine the two obstructions. -/
theorem Robust.extra (hr : Robust F Z c (2*h)) (x : B) :
    ∃ d, (∀ y ∈ Z, d y = c y) ∧ Robust F (insert x Z) d h := by
  by_cases hx : x ∈ Z
  · rw [insert_eq_of_mem hx]
    exact ⟨c,fun _ _ => rfl,hr.mono (by omega)⟩
  let e := fun (b : Bool) (y : B) => if y = x then b else c y
  have he : ∀ b, ∀ y ∈ Z, e b y = c y :=
    fun _ y hy => if_neg (show y ≠ x from fun h => hx (h ▸ hy))
  by_contra! hn
  have bad (b : Bool) : ∃ W : Finset B, #W ≤ h ∧
      ∀ d : B → Bool, (∀ y ∈ insert x Z, d y = e b y) → ¬ProperOn F W d := by
    have hb := hn (e b) (he b)
    unfold Robust at hb
    push Not at hb
    exact hb
  choose W hw hbad using bad
  obtain ⟨d,hd,hp⟩ := hr (W false ∪ W true)
    ((card_union_le _ _).trans (by have := hw false; have := hw true; omega))
  apply hbad (d x) d
  · intro y hy
    rcases mem_insert.mp hy with rfl|hz
    · simp [e]
    exact (hd _ hz).trans (he _ _ hz).symm
  · have sub : W (d x) ⊆ W false ∪ W true := by
      cases d x
      · exact subset_union_left
      · exact subset_union_right
    exact fun a ha b hb => hp _ (sub ha) _ (sub hb)

/-- A finite number of future requests can be absorbed in advance. -/
theorem Robust.extend (U : Finset B) (hu : #U ≤ k) (hr : Robust F Z c (2^k*h)) :
    ∃ d, (∀ y ∈ Z, d y = c y) ∧ Robust F U d h := by
  suffices aux : ∀ t, Robust F Z c (2^(#U)*t) →
      ∃ d, (∀ y ∈ Z, d y = c y) ∧ Robust F (U ∪ Z) d t by
    obtain ⟨d,hd,hp⟩ := aux h (hr.mono (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hu)))
    exact ⟨d,hd,hp.shrink subset_union_left⟩
  clear hr hu
  induction U using Finset.induction_on with
  | empty =>
    intro t ht
    simp only [card_empty,pow_zero,one_mul] at ht
    exact ⟨c,fun _ _ => rfl,by simpa using ht⟩
  | @insert x U hx ih =>
    intro t ht
    rw [card_insert_of_notMem hx, pow_succ, Nat.mul_assoc] at ht
    obtain ⟨d,hd,hp⟩ := ih (2*t) ht
    obtain ⟨d',hd',hp'⟩ := hp.extra x
    rw [insert_union]
    exact ⟨d',fun y hy => (hd' y (mem_union_right _ hy)).trans (hd _ hy),hp'⟩

end PathSpan

/- A small incidence forest has a row meeting all the other rows at
at most one position. This is used to coordinate two-colorings. -/
open Finset
open scoped Classical
namespace PathSpan

variable {A P : Type} {k g : ℕ} {u : A → Finset P} {T R : Finset A}

theorem count_incidence (u : A → Finset P) (T : Finset A) (S : Finset P) :
    ∑ x ∈ S, #(inc u T x) = ∑ a ∈ T, #(u a ∩ S) := by
  have h (a : A) : u a ∩ S = S.filter fun x => x ∈ u a := by
    ext x
    simp [and_comm]
  simp_rw [inc,h,card_filter]
  rw [sum_comm]

theorem one_join (hk : 1 ≤ k) (hu : ∀ a, #(u a) = k)
    (ht : (k-1)*#R+1 ≤ #(R.biUnion u)) :
    ∃ a ∈ R, #(u a ∩ (R.erase a).biUnion u) ≤ 1 := by
  let W := R.biUnion u
  let B := W.filter fun x => 2 ≤ #(inc u R x)
  have htotal : ∑ x ∈ W, #(inc u R x) = k * #R := by
    rw [count_incidence]
    have aux : ∀ a ∈ R, #(u a ∩ W) = k :=
      fun a ha => (congrArg card (inter_eq_left.mpr
        (show u a ⊆ W from fun _ hx => mem_biUnion.mpr ⟨a,ha,hx⟩))).trans (hu a)
    rw [sum_congr rfl aux,sum_const,smul_eq_mul,Nat.mul_comm]
  have hhi : #(W \ B) ≤ ∑ x ∈ W \ B, #(inc u R x) := by
    calc
      _ = ∑ _x ∈ W \ B, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
        exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hxa⟩⟩
  have hlarge : 2 * #B ≤ ∑ x ∈ B, #(inc u R x) := by
    simpa [Nat.mul_comm] using sum_le_sum (s := B)
      (fun x hx => (mem_filter.mp hx).2)
  by_contra! hn
  have hlarge' : 2 * #R ≤ ∑ x ∈ B, #(inc u R x) := by
    rw [count_incidence,Nat.mul_comm,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun a ha => le_trans (hn a ha) (card_le_card ?_)
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp h₂
    obtain ⟨hne,hbr⟩ := mem_erase.mp hb
    refine mem_inter.mpr ⟨h₁,mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,h₁⟩,?_⟩⟩
    have ha' : a ∈ inc u R x := mem_filter.mpr ⟨ha,h₁⟩
    have hb' : b ∈ inc u R x := mem_filter.mpr ⟨hbr,hxb⟩
    by_contra h
    exact hne (card_le_one.mp (by omega : #(inc u R x) ≤ 1) b hb' a ha')
  have sub : B ⊆ W := filter_subset _ _
  rw [card_sdiff_of_subset sub] at hhi
  rw [← sum_sdiff sub] at htotal
  have heq : k * #R = (k-1) * #R + #R := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  change (k-1)*#R+1 ≤ #W at ht
  omega

end PathSpan

/- Adjusting colors along a family of tests with sparse incidence. -/
open Finset
open scoped Classical
namespace PathSpan

variable {A P : Type} {k g : ℕ} {u : A → Finset P} {T : Finset A}

/-- Each position has its own color flip. The resulting values
are constant across each row of the small family. -/
theorem forest_signs (hk : 1 ≤ k) (hu : ∀ a, #(u a) = k)
    (ht : surplus u k g T) (value : A → P → Bool)
    (R : Finset A) (hr : R ⊆ T) (hg : #R ≤ g) :
    ∃ (flip : P → Bool) (d : A → Bool),
      ∀ a ∈ R, ∀ x ∈ u a, (flip x ^^ value a x) = d a := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with h|hne
    · exact ⟨fun _ => false,fun _ => false,by simp [h]⟩
    obtain ⟨a,ha,hsmall⟩ := one_join hk hu (ht R hr hg hne)
    let W := (R.erase a).biUnion u
    obtain ⟨f,d,hfd⟩ := ih _ (erase_ssubset ha) (Subset.trans (erase_subset _ _) hr)
      (card_erase_le.trans hg)
    have hc : ∃ b : Bool, ∀ x ∈ u a ∩ W, (f x ^^ value a x) = b := by
      rcases (u a ∩ W).eq_empty_or_nonempty with h|⟨x,hx⟩
      · exact ⟨false, by simp [h]⟩
      exact ⟨f x ^^ value a x,fun y hy => by rw [card_le_one.mp hsmall y hy x hx]⟩
    obtain ⟨b,hb⟩ := hc
    refine ⟨fun x => if x ∈ W then f x else b ^^ value a x,
      fun e => if e = a then b else d e,?_⟩
    intro e he x hx
    dsimp only
    by_cases h : e = a
    · subst e
      rw [if_pos rfl]
      by_cases hw : x ∈ W
      · rw [if_pos hw]
        exact hb x (mem_inter.mpr ⟨hx,hw⟩)
      rw [if_neg hw,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    · have he' : e ∈ R.erase a := mem_erase.mpr ⟨h,he⟩
      have hw : x ∈ W := mem_biUnion.mpr ⟨e,he',hx⟩
      rw [if_pos hw,if_neg h]
      exact hfd e he' x hx

end PathSpan

/- The finite graph of labels. Each coarse position carries an old graph.
One terminal for a test is joined to the labels it prescribes. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {A P B : Type} {k g : ℕ}

theorem subtype_surplus {u : A → Finset P} {T : Finset A}
    (h : surplus u k g T) :
    surplus (fun e : T => u e.val) k g univ := by
  intro R _ hr hn
  have sub : R.image Subtype.val ⊆ T := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact e.property
  have hs := h _ sub (card_image_le.trans hr) (hn.image _)
  rw [card_image_of_injective _ Subtype.val_injective,image_biUnion] at hs
  exact hs

theorem surplus_weaken {u : A → Finset P} {T : Finset A} {g' : ℕ}
    (h : surplus u k g T) (hg : g' ≤ g) :
    surplus u k g' T := fun R hr hn => h R hr (hn.trans hg)

abbrev Tags (P B A : Type) := (P × B) ⊕ A

def labelRel (F : SimpleGraph B) (u : A → Finset P) (w : A → P → B) :
    Tags P B A → Tags P B A → Prop
  | .inl (p,b),.inl (q,d) => p = q ∧ F.Adj b d
  | .inl (p,b),.inr e => p ∈ u e ∧ w e p = b
  | .inr e,.inl (p,b) => p ∈ u e ∧ w e p = b
  | .inr _,.inr _ => False

def labelGraph (F : SimpleGraph B) (u : A → Finset P) (w : A → P → B) :
    SimpleGraph (Tags P B A) where
  Adj := labelRel F u w
  symm := by
    constructor
    rintro (⟨p,b⟩|e) (⟨q,d⟩|f) h
    · exact And.intro h.1.symm h.2.symm
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (⟨p,b⟩|e) h
    · exact F.loopless.irrefl _ h.2
    · exact h

def tagsAt (Z : Finset (Tags P B A)) (p : P) : Finset B :=
  (Z.toLeft.filter fun t => t.1 = p).image Prod.snd

@[simp] theorem mem_tagsAt {Z : Finset (Tags P B A)} {p : P} {b : B} :
    b ∈ tagsAt Z p ↔ Sum.inl (p,b) ∈ Z := by
  simp [tagsAt]

theorem card_tagsAt (Z : Finset (Tags P B A)) (p : P) : #(tagsAt Z p) ≤ #Z :=
  card_image_le.trans ((card_filter_le _ _).trans card_toLeft_le)

theorem Robust.copy {F : SimpleGraph B} {u : A → Finset P} {w : A → P → B}
    {Z : Finset (Tags P B A)} {c : Tags P B A → Bool}
    (h : Robust (labelGraph F u w) Z c g) (p : P) :
    Robust F (tagsAt Z p) (fun b => c (.inl (p,b))) g :=
  h.map (fun b => .inl (p,b)) (fun _ _ ha => And.intro rfl ha)
    (tagsAt Z p) (fun _ hx => mem_tagsAt.mp hx)

end PathSpan

/- Sparse incidence prevents short odd cycles in the label graph. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {A P B : Type} [Fintype A] {k g : ℕ}

theorem label_sparse {F : SimpleGraph B} {u : A → Finset P} {w : A → P → B}
    (hk : 1 ≤ k) (hu : ∀ a, #(u a) = k)
    (ht : surplus u k g univ) (hF : SmallTwo F g) :
    SmallTwo (labelGraph F u w) g := by
  intro X hx
  obtain ⟨c,hc⟩ := hF (X.toLeft.image Prod.snd) (card_image_le.trans (card_toLeft_le.trans hx))
  obtain ⟨f,d,hfd⟩ := forest_signs hk hu ht (fun e p => c (w e p))
    X.toRight (subset_univ _) (card_toRight_le.trans hx)
  let col : Tags P B A → Bool := Sum.elim (fun t => f t.1 ^^ c t.2) (fun e => !d e)
  have cross (p : P) (b : B) (e : A) (he : Sum.inr e ∈ X)
      (ha : p ∈ u e ∧ w e p = b) : col (.inl (p,b)) ≠ col (.inr e) := by
    change (f p ^^ c b) ≠ (!d e)
    rw [← ha.2,hfd e (mem_toRight.mpr he) p ha.1]
    cases d e <;> decide
  refine ⟨col,?_⟩
  rintro (⟨p,b⟩|e) hv (⟨q,a⟩|j) hz ha
  · have h := hc b (mem_image_of_mem Prod.snd (mem_toLeft.mpr hv))
      a (mem_image_of_mem Prod.snd (mem_toLeft.mpr hz)) ha.2
    change (f p ^^ c b) ≠ (f q ^^ c a)
    rw [ha.1]
    cases f q <;> simpa using h
  · exact cross _ _ _ hz ha
  · exact (cross _ _ _ hv ha).symm
  · exact False.elim ha

end PathSpan

/- Close a set of designated positions and rows under two short patterns.
The closure uses only a bounded number of rows, independent of the number
of available positions and of the mark budget. -/
open Finset
open scoped Classical
namespace PathSpan

variable {A P : Type} {k r : ℕ} {u : A → Finset P}

def zone (u : A → Finset P) (S : Finset P) (U : Finset A) := S ∪ U.biUnion u

def Sealed (u : A → Finset P) (U : Finset A) (W : Finset P) : Prop :=
  (∀ e ∈ U, u e ⊆ W) ∧
  (∀ e ∉ U, #(u e ∩ W) ≤ 1) ∧
  ∀ x ∉ W, ∀ e f, x ∈ u e → x ∈ u f →
    (u e ∩ W).Nonempty → (u f ∩ W).Nonempty → e = f

theorem zone_insert {S : Finset P} {U : Finset A} {e : A} :
    zone u S (insert e U) = u e ∪ zone u S U := by
  rw [zone,biUnion_insert,zone,union_left_comm]

theorem close_zone [Fintype A] (hu : ∀ e, #(u e) = r) (hr : 1 ≤ r)
    (ht : surplus u r (5*k+2) univ)
    (S : Finset P) (T : Finset A) (hs : #S ≤ k) (hT : #T ≤ k) :
    ∃ (U : Finset A) (W : Finset P), T ⊆ U ∧ #U ≤ 5*k ∧ S ⊆ W ∧ Sealed u U W := by
  let allowed := fun U : Finset A => T ⊆ U ∧ #U ≤ 5*k+2 ∧
    2*#(zone u S U) + 3*#U ≤ 5*k+2*(r*#U)
  have nonempty : (univ.filter allowed).Nonempty := by
    have hand : #(T.biUnion u) ≤ r*#T := by
      refine card_biUnion_le.trans ?_
      simp [hu,Nat.mul_comm]
    have aux : #(zone u S T) ≤ #S + #(T.biUnion u) := card_union_le _ _
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,Subset.refl _,by omega,by omega⟩⟩
  obtain ⟨U,hU0,hmax⟩ := exists_max_image _ card nonempty
  obtain ⟨hTU,hu0,hb⟩ := (mem_filter.mp hU0).2
  let W := zone u S U
  have size : #U ≤ 5*k := by
    rcases U.eq_empty_or_nonempty with h|hn
    · simp [h]
    have h1 : (r-1)*#U+1 ≤ #(zone u S U) :=
      (ht U (subset_univ _) hu0 hn).trans (card_le_card subset_union_right)
    have h2 : r*#U = (r-1)*#U + #U := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hr]
    omega
  have small (e : A) (he : e ∉ U) : #(u e ∩ W) ≤ 1 := by
    by_contra! h
    have hcard := card_insert_of_notMem he
    have hw := card_union_add_card_inter (u e) W
    rw [hu e] at hw
    have hi : allowed (insert e U) := by
      refine ⟨Subset.trans hTU (subset_insert _ _),by omega,?_⟩
      rw [zone_insert,hcard,Nat.mul_add r,Nat.mul_one]
      change 2*#(u e ∪ W) + 3*(#U+1) ≤ _
      change 2*#W + 3*#U ≤ _ at hb
      omega
    have hle := hmax _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    omega
  have incl : ∀ e ∈ U, u e ⊆ W :=
    fun e he _ hx => mem_union_right _ (mem_biUnion.mpr ⟨e,he,hx⟩)
  refine ⟨U,W,hTU,size,subset_union_left,incl,small,?_⟩
  intro x hx e f he hf hae haf
  by_contra hef
  have he' : e ∉ U := fun h => hx (incl e h he)
  have hf' : f ∉ U := fun h => hx (incl f h hf)
  have h1 : #(u e ∪ W)+1 ≤ r+#W := by
    have hh := card_union_add_card_inter (u e) W
    rw [hu e] at hh
    have := card_pos.mpr hae
    omega
  have h2 : #(u f ∪ (u e ∪ W))+2 ≤ r+#(u e ∪ W) := by
    obtain ⟨y,hy⟩ := haf
    obtain ⟨hyf,hyw⟩ := mem_inter.mp hy
    have hlo : 2 ≤ #(u f ∩ (u e ∪ W)) := by
      by_contra hn
      have eq := card_le_one.mp (by omega : #(u f ∩ (u e ∪ W)) ≤ 1)
        x (mem_inter.mpr ⟨hf,mem_union_left _ he⟩)
        y (mem_inter.mpr ⟨hyf,mem_union_right _ hyw⟩)
      exact hx (eq ▸ hyw)
    have hc := card_union_add_card_inter (u f) (u e ∪ W)
    rw [hu f] at hc
    omega
  have hcard : #(insert f (insert e U)) = #U+2 := by
    rw [card_insert_of_notMem (by simp [Ne.symm hef,hf']),card_insert_of_notMem he']
  have hi : allowed (insert f (insert e U)) := by
    refine ⟨Subset.trans hTU (Subset.trans (subset_insert _ _) (subset_insert _ _)),by omega,?_⟩
    rw [zone_insert,zone_insert,hcard,Nat.mul_add r]
    change 2*#(u f ∪ (u e ∪ W)) + 3*(#U+2) ≤ _
    change 2*#W + 3*#U ≤ _ at hb
    omega
  have hle := hmax _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  omega

end PathSpan

/- Extend prescribed colors to include the rows of a sealed zone and
all their immediate neighbors. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {A P B : Type} {r k h : ℕ} {u : A → Finset P} {w : A → P → B}
    {F : SimpleGraph B} {Z : Finset (Tags P B A)} {c : Tags P B A → Bool}

def quota (r k : ℕ) := k + 5*k + 5*k*r

def security (r k h : ℕ) := 2^(quota r k) * (2*(h+1))

structure Plan (F : SimpleGraph B) (u : A → Finset P) (w : A → P → B)
    (Z : Finset (Tags P B A)) (c : Tags P B A → Bool) (r k h : ℕ) where
  U : Finset A
  W : Finset P
  marks : Finset (Tags P B A)
  color : Tags P B A → Bool
  sealed_zone : Sealed u U W
  home : ∀ p b, Sum.inl (p,b) ∈ Z → p ∈ W
  cover : ∀ e, Sum.inr e ∈ Z → e ∈ U
  size : #marks ≤ quota r k
  agree : ∀ z ∈ Z, color z = c z
  old : Z ⊆ marks
  neighbors : ∀ e ∈ U, ∀ p ∈ u e, Sum.inl (p,w e p) ∈ marks
  opposite : ∀ e ∈ U, ∀ p ∈ u e, color (.inl (p,w e p)) ≠ color (.inr e)
  safe : Robust (labelGraph F u w) marks color (2*(h+1))

theorem plan_exists [Fintype A] (hu : ∀ e, #(u e) = r) (hr : 1 ≤ r)
    (ht : surplus u r (5*k+2) univ) (hz : #Z ≤ k)
    (hc : Robust (labelGraph F u w) Z c (security r k h)) :
    Nonempty (Plan F u w Z c r k h) := by
  obtain ⟨U,W,hU,hs,hw,he⟩ := close_zone hu hr ht (Z.toLeft.image Prod.fst) Z.toRight
    (card_image_le.trans (card_toLeft_le.trans hz)) (card_toRight_le.trans hz)
  let R : A → Finset (Tags P B A) := fun e =>
    (u e).image (fun p => Sum.inl (p,w e p))
  let T : Finset (Tags P B A) := (Z ∪ U.image Sum.inr) ∪ U.biUnion R
  have hZ : Z ⊆ T := Subset.trans subset_union_left subset_union_left
  have ht' : #T ≤ quota r k := by
    have hi : #(U.biUnion R) ≤ 5*k*r := by
      refine card_biUnion_le.trans ?_
      have hle : ∀ e ∈ U, #(R e) ≤ r := fun e _ => card_image_le.trans (hu e).le
      refine (sum_le_sum hle).trans ?_
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hs
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add hz (card_image_le.trans hs))) hi)
  obtain ⟨d,hd,hp⟩ := Robust.extend T ht' (h := 2*(h+1)) hc
  have neighbors : ∀ e ∈ U, ∀ p ∈ u e, Sum.inl (p,w e p) ∈ T := by
    intro e h₁ p h₂
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,h₁,mem_image_of_mem _ h₂⟩)
  refine ⟨⟨U,W,T,d,he,?_,?_,ht',hd,hZ,neighbors,?_,hp⟩⟩
  · exact fun p b hz' => hw (mem_image_of_mem Prod.fst (mem_toLeft.mpr hz'))
  · exact fun e hz' => hU (mem_toRight.mpr hz')
  · intro e h₁ p h₂
    have hm : Sum.inr e ∈ T :=
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h₁))
    exact hp.on_pins (by omega) _ (neighbors e h₁ p h₂) _ hm (And.intro h₂ rfl)

end PathSpan

/- When a row has a single missing assignment, only one boundary color
can matter. The same chosen target works for all coarse rows at once. -/
open Finset
open scoped Classical
namespace PathSpan

variable {A P : Type} {u : A → Finset P} {W : Finset P} {U : Finset A}

theorem Sealed.target (h : Sealed u U W) (x : P) (d : P → Bool) :
    ∃ t : Bool, ∀ e ∉ U,
      ∃ y : P, ∀ p ∈ u e, p ≠ y → p ≠ x ∧ (p ∈ W → d p = t) := by
  by_cases hx : x ∈ W
  · refine ⟨false,?_⟩
    intro e he
    rcases (u e ∩ W).eq_empty_or_nonempty with hw|⟨y,hy⟩
    · refine ⟨x,fun p hp hne => ⟨hne,fun h' => ?_⟩⟩
      exact False.elim ((eq_empty_iff_forall_notMem.mp hw p) (mem_inter.mpr ⟨hp,h'⟩))
    refine ⟨y,fun p hp hne => ?_⟩
    have hnot : p ∉ W := fun ha =>
      hne (card_le_one.mp (h.2.1 e he) p (mem_inter.mpr ⟨hp,ha⟩) y hy)
    exact ⟨fun heq => hnot (heq ▸ hx),fun h' => (hnot h').elim⟩
  have pick : ∃ t : Bool, ∀ e ∉ U, x ∈ u e → ∀ p ∈ u e ∩ W, d p = t := by
    by_cases hh : ∃ e ∉ U, x ∈ u e ∧ (u e ∩ W).Nonempty
    · obtain ⟨e,he,hx',y,hy⟩ := hh
      refine ⟨d y,?_⟩
      intro f _ hx'' p hp
      have heq := h.2.2 x hx e f hx' hx'' ⟨y,hy⟩ ⟨p,hp⟩
      subst f
      rw [card_le_one.mp (h.2.1 e he) p hp y hy]
    exact ⟨false,fun e he ha p hp => (hh ⟨e,he,ha,p,hp⟩).elim⟩
  obtain ⟨t,ht⟩ := pick
  refine ⟨t,?_⟩
  intro e he
  by_cases ha : x ∈ u e
  · exact ⟨x,fun p hp hn => ⟨hn,fun hw => ht e he ha p (mem_inter.mpr ⟨hp,hw⟩)⟩⟩
  have hn : ∃ y, ∀ p ∈ u e ∩ W, p = y := by
    rcases (u e ∩ W).eq_empty_or_nonempty with hw|⟨y,hy⟩
    · exact ⟨x,by simp [hw]⟩
    exact ⟨y,fun p hp => card_le_one.mp (h.2.1 e he) p hp y hy⟩
  obtain ⟨y,hy⟩ := hn
  exact ⟨y,fun p hp hne =>
    ⟨fun heq => ha (heq ▸ hp),fun hw => (hne (hy p (mem_inter.mpr ⟨hp,hw⟩))).elim⟩⟩

end PathSpan

/- Assign color requirements at the fine positions. A single assignment
works for all the marked terminals using any one fine row. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {A P B D Q : Type} {r k h : ℕ} {u : A → Finset P} {w : A → P → B}
    {F : SimpleGraph B} {Z : Finset (Tags P B A)} {c : Tags P B A → Bool}

structure Pins (F : SimpleGraph B) (m h : ℕ) where
  set : Finset B
  color : B → Bool
  size : #set ≤ m
  safe : Robust F set color h

def Pins.has {m : ℕ} (t : Pins F m h) (b : B) (a : Bool) : Prop :=
  b ∈ t.set ∧ t.color b = a

variable (L : Plan F u w Z c r k h)

theorem Plan.with_one (p : P) (b : B) :
    ∃ t : Pins F (quota r k + 1) h, b ∈ t.set ∧
      ∀ a, Sum.inl (p,a) ∈ L.marks → t.has a (L.color (.inl (p,a))) := by
  obtain ⟨d,hd,hs⟩ := ((L.safe.copy p).mono (by omega : 2*h ≤ 2*(h+1))).extra b
  have hsize : #(insert b (tagsAt L.marks p)) ≤ quota r k + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_tagsAt _ _).trans L.size) _)
  refine ⟨⟨insert b (tagsAt L.marks p),d,hsize,hs⟩,mem_insert_self _ _,?_⟩
  intro a ha
  exact ⟨mem_insert_of_mem (mem_tagsAt.mpr ha),hd _ (mem_tagsAt.mpr ha)⟩

def Pins.constant (hf : SmallTwo F h) (m : ℕ) (b : B) (a : Bool) : Pins F (m+1) h :=
  ⟨{b},fun _ => a,by simp,hf.single b a⟩

theorem Plan.route (hf : SmallTwo F h) (pos : D → P → Q) (part : Q → P)
    (word : D → P → B) (hpos : ∀ d p, part (pos d p) = p)
    (R : Finset D) (owner : Q → D) (miss : D → P)
    (ho : ∀ d ∈ R, ∀ p ≠ miss d, owner (pos d p) = d) :
    ∃ T : Q → Pins F (quota r k + 1) h,
      (∀ q b, Sum.inl (part q,b) ∈ Z → (T q).has b (c (.inl (part q,b)))) ∧
      (∀ e ∈ L.U, ∀ d p, p ∈ u e → (T (pos d p)).has (w e p) (L.color (.inl (p,w e p)))) ∧
      ∀ d ∈ R, ∀ e ∉ L.U, ∃ (y : P) (a : Bool), ∀ p ∈ u e, p ≠ y →
        (T (pos d p)).has (word d p) a := by
  let request := fun q => word (owner q) (part q)
  choose base hb hc using fun q => L.with_one (part q) (request q)
  choose t ht using fun d => L.sealed_zone.target (miss d)
    (fun p => (base (pos d p)).color (request (pos d p)))
  let T := fun q => if part q ∈ L.W then base q else
    Pins.constant hf (quota r k) (request q) (t (owner q))
  refine ⟨T,?_,?_,?_⟩
  · intro q b hz
    dsimp only [T]
    rw [if_pos (L.home _ _ hz), ← L.agree _ hz]
    exact hc q b (L.old hz)
  · intro e he d p hp
    have hmem := L.neighbors e he p hp
    have hw : part (pos d p) ∈ L.W := (hpos d p).symm ▸ L.sealed_zone.1 e he hp
    dsimp only [T]
    rw [if_pos hw]
    have hv := hc (pos d p) (w e p)
    rw [hpos d p] at hv
    exact hv hmem
  · intro d hd e he
    obtain ⟨y,hy⟩ := ht d e he
    refine ⟨y,t d,?_⟩
    intro p hp hpy
    obtain ⟨hne,hc'⟩ := hy p hp hpy
    have ho' := ho d hd p hne
    have hw : request (pos d p) = word d p := by simp [request,hpos,ho']
    dsimp only [T]
    rw [hpos,← hw]
    split
    · rename_i hm
      exact ⟨hb _,hc' hm⟩
    · rw [ho']
      exact ⟨mem_singleton_self _,rfl⟩

end PathSpan

/- A terminal uses both a coarse test and a fine test. Incompatible
tests yield isolated terminals. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

structure Wiring (A P B D Q : Type) where
  use : A → Finset P
  need : A → P → B
  pos : D → P → Q
  part : Q → P
  word : D → P → B
  same : ∀ d p, part (pos d p) = p

variable {A P B V D Q : Type} (J : Wiring A P B D Q)
    (lab : V → B) {F : SimpleGraph B} {H : SimpleGraph V}

def Wiring.link (f : Q → V) (e : A × D) (q : Q) : Prop :=
  (∀ p ∈ J.use e.1, lab (f (J.pos e.2 p)) = J.need e.1 p ∧
    lab (f (J.pos e.2 p)) = J.word e.2 p) ∧
  ∃ p ∈ J.use e.1, J.pos e.2 p = q

def Wiring.tag : Tree Q V (A × D) → Tags P B A
  | .inl (c,v) => .inl (J.part c.1,lab v)
  | .inr (_,e) => .inr e.1

variable [LinearOrder Q] [Inhabited V]

theorem Wiring.cross {c : Ctx Q V} {v : V} {f : Q → V} {e : A × D}
    (ha : ties (J.link lab) c v f e) :
    J.part c.1 ∈ J.use e.1 ∧ J.need e.1 (J.part c.1) = lab v := by
  obtain ⟨_,hv,hl,p,hp,he⟩ := ha
  have hd := (hl p hp).1
  rw [he,hv] at hd
  rw [← he,J.same]
  exact ⟨hp,hd.symm⟩

theorem Wiring.map (h : ∀ v w, H.Adj v w → F.Adj (lab v) (lab w)) :
    ∀ v w, (branch H (J.link lab)).Adj v w →
      (labelGraph F J.use J.need).Adj (J.tag lab v) (J.tag lab w) := by
  rintro (⟨c,v⟩|⟨f,e⟩) (⟨a,w⟩|⟨b,j⟩) ha
  · exact And.intro (congrArg (fun z : Ctx Q V => J.part z.1) ha.1) (h v w ha.2)
  · exact J.cross lab ha
  · exact J.cross lab ha
  · exact False.elim ha

end PathSpan

/- Assigning positions to individual tests. -/
open Finset
open scoped Classical
namespace PathSpan

variable {I B : Type} [Fintype I] [Nonempty I] {L q : ℕ}

theorem ownership {T R : Finset (Test I B L)}
    (hT : surplus scope (Fintype.card I) q T) (hR : R ⊆ T) (hr : #R ≤ q)
    [Nonempty T] :
    ∃ (owner : I × Fin L → T) (miss : T → I), ∀ e : T, e.val ∈ R →
      ∀ i ≠ miss e, owner (i, e.val.1 i) = e := by
  let _ : DecidableEq (I × Fin L) := fun a b => Classical.propDecidable (a = b)
  let b := Fintype.card I - 1
  let slots := fun t : R × Fin b => scope t.1.val
  have hall : ∀ S : Finset (R × Fin b), #S ≤ #(S.biUnion slots) := by
    intro S
    let W := S.image (fun t => t.1.val)
    have sub : W ⊆ R := by
      intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.mp he
      exact t.1.property
    have h1 : #S ≤ b * #W := by
      rw [show b * #W = #(W ×ˢ (univ : Finset (Fin b))) by simp [Nat.mul_comm]]
      apply card_le_card_of_injOn (fun t => (t.1.val, t.2))
      · exact fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, mem_univ _⟩
      · intro x _ y _ he
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        exact Prod.ext (Subtype.ext h1) h2
    have h2 : b * #W ≤ #(W.biUnion scope) := by
      rcases W.eq_empty_or_nonempty with h|h
      · simp [h]
      · exact Nat.le_of_succ_le (hT W (Subset.trans sub hR) ((card_le_card sub).trans hr) h)
    refine h1.trans (h2.trans (card_le_card ?_))
    intro y hy
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨t,ht,hy⟩
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  let val := fun t : R × Fin b => (⟨t.1.val,hR t.1.property⟩ : T)
  let z := Function.extend f val (fun _ => Classical.arbitrary T)
  have hchoice : ∀ t : T, ∃ i₀ : I, t.val ∈ R →
      ∀ i ≠ i₀, z (i, t.val.1 i) = t := by
    intro t
    by_cases he : t.val ∈ R
    · let e := t.val
      let v : R := ⟨e,he⟩
      let im := univ.image (fun j : Fin b => f (v,j))
      have hi : im ⊆ scope e := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        exact hs (v,j)
      have hc : #im = b := by
        dsimp [im]
        rw [card_image_of_injective, card_univ, Fintype.card_fin]
        exact fun x y h => congrArg Prod.snd (hf h)
      have hcard : #(scope e \ im) = 1 := by
        rw [card_sdiff_of_subset hi, hc]
        have := Fintype.card_pos (α := I)
        have heq : #(scope e) = Fintype.card I := card_row _
        dsimp [b]
        omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hcard
      refine ⟨x.1, ?_⟩
      intro _ i hix
      have zmem : (i, e.1 i) ∈ im := by
        by_contra h
        have hi' : (i,e.1 i) ∈ scope e \ im := mem_sdiff.mpr ⟨mem_row.mpr rfl,h⟩
        rw [hx, mem_singleton] at hi'
        exact hix (congrArg Prod.fst hi')
      obtain ⟨j, _, hj⟩ := mem_image.mp zmem
      change f (v,j) = _ at hj
      exact calc
        _ = z (f (v,j)) := congrArg z hj.symm
        _ = val (v,j) := hf.extend_apply _ _ _
        _ = t := rfl
    · exact ⟨Classical.arbitrary I,fun h => (he h).elim⟩
  choose miss hm using hchoice
  exact ⟨z,miss,hm⟩

end PathSpan

/- A local coloring with four colors, three on the marks,
and prescribed binary colors on designated labels. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {A P B V D Q : Type} {p q r k h : ℕ} {F : SimpleGraph B} {H : SimpleGraph V}

def Colored (H : SimpleGraph V) (lab : V → B) (X Y : Finset V)
    (Z : Finset B) (b : B → Bool) (d : V → ℕ) : Prop :=
  (∀ v ∈ X, d v < 4) ∧
  (∀ v ∈ X, ∀ w ∈ X, H.Adj v w → d v ≠ d w) ∧
  ∀ v ∈ X, v ∈ Y → d v < 3 ∧ (lab v ∈ Z → d v = (b (lab v)).toNat)

def ExtendFour (H : SimpleGraph V) (lab : V → B) (F : SimpleGraph B)
    (k h p q : ℕ) : Prop :=
  ∀ (X Y : Finset V), Several H p X → #Y ≤ q →
    ∀ t : Pins F k h, ∃ d : V → ℕ, Colored H lab X Y t.set t.color d

variable [LinearOrder Q] [Inhabited V] [Fintype V] [Fintype Q]
  (J : Wiring A P B D Q) (lab : V → B)

def ActiveColors (_J : Wiring A P B D Q) (H : SimpleGraph V) (lab : V → B)
    (X Y : Finset (Tree Q V (A × D))) (T : Q → Pins F k h)
    (d : Ctx Q V → V → ℕ) : Prop :=
  ∀ c, Colored H lab (slice X c) (slice Y c ∪ live X c)
    (T c.1).set (T c.1).color (d c)

theorem Wiring.paint_nodes (hF : ExtendFour H lab F k h (p+cost Q p) (q+cost Q p))
    (X Y : Finset (Tree Q V (A × D))) (hx : Several (branch H (J.link lab)) p X)
    (hy : #Y ≤ q) (T : Q → Pins F k h) :
    ∃ d : Ctx Q V → V → ℕ, ActiveColors J H lab X Y T d := by
  choose d hd using fun c : Ctx Q V => hF (slice X c) (slice Y c ∪ live X c)
    (several_slice H _ hx c)
    ((card_union_le _ _).trans (Nat.add_le_add ((card_slice _ _).trans hy)
      (several_live H _ hx c))) (T c.1)
  exact ⟨d,hd⟩

omit [Fintype Q] in
theorem Wiring.live_color {X Y : Finset (Tree Q V (A × D))}
    {T : Q → Pins F k h} {d : Ctx Q V → V → ℕ}
    (hd : ActiveColors J H lab X Y T d)
    {f : Q → V} {a : A} {b : D} (hx : Sum.inr (f,(a,b)) ∈ X)
    {c : Ctx Q V} {v : V} (hv : v ∈ slice X c) (ha : ties (J.link lab) c v f (a,b)) :
    d c v < 3 ∧ (lab v ∈ (T c.1).set → d c v = ((T c.1).color (lab v)).toNat) :=
  (hd c).2.2 v hv (mem_union_right _ (mem_live.mpr ⟨_,hx,And.intro ha.1 ha.2.1⟩))

theorem choose_free (a b : ℕ) : ∃ x : ℕ, x < 3 ∧ x ≠ a ∧ x ≠ b := by
  by_cases h : 0 ≠ a ∧ 0 ≠ b
  · exact ⟨0,by decide,h⟩
  by_cases h' : 1 ≠ a ∧ 1 ≠ b
  · exact ⟨1,by decide,h'⟩
  exact ⟨2,by omega⟩

theorem bool_color_le (b : Bool) : b.toNat < 3 := by cases b <;> decide
theorem bool_color_ne {x y : Bool} (h : x ≠ y) : x.toNat ≠ y.toNat := by
  cases x <;> cases y <;> simp_all

end PathSpan

/- Coloring the terminal vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {A P B V D Q : Type} {r k h : ℕ} {F : SimpleGraph B} {H : SimpleGraph V}
  [LinearOrder Q] [Inhabited V] [Fintype V] (J : Wiring A P B D Q) (lab : V → B)
  {Z : Finset (Tags P B A)} {col : Tags P B A → Bool}
  {X Y : Finset (Tree Q V (A × D))} {T : Q → Pins F (quota r k + 1) h}
  {d : Ctx Q V → V → ℕ}

theorem Wiring.paint_terminal (L : Plan F J.use J.need Z col r k h)
    (hd : ActiveColors J H lab X Y T d)
    (h1 : ∀ a ∈ L.U, ∀ b p, p ∈ J.use a →
      (T (J.pos b p)).has (J.need a p) (L.color (.inl (p,J.need a p))))
    (f : Q → V) (e : A × D)
    (h2 : Sum.inr (f,e) ∈ Y → e.1 ∉ L.U →
      ∃ (y : P) (t : Bool), ∀ p ∈ J.use e.1, p ≠ y →
        (T (J.pos e.2 p)).has (J.word e.2 p) t) :
    ∃ m : ℕ, m < 4 ∧
      (Sum.inr (f,e) ∈ Y → m < 3 ∧ (Sum.inr e.1 ∈ Z → m = (col (.inr e.1)).toNat)) ∧
      (Sum.inr (f,e) ∈ X → ∀ c, ∀ v ∈ slice X c,
        ties (J.link lab) c v f e → d c v ≠ m) := by
  rcases e with ⟨a,b⟩
  by_cases hy : Sum.inr (f,(a,b)) ∈ Y
  · by_cases he : a ∈ L.U
    · have hle := bool_color_le (L.color (.inr a))
      refine ⟨(L.color (.inr a)).toNat,by omega,
        fun _ => ⟨hle,fun hz => congrArg Bool.toNat (L.agree _ hz)⟩,?_⟩
      intro hx c v hv ha
      have hc := (J.live_color lab hd hx hv ha).2
      obtain ⟨_,hv',hl,p,hp,hq⟩ := ha
      have hp' := (hl p hp).1
      change J.pos b p = c.1 at hq
      change lab (f (J.pos b p)) = J.need a p at hp'
      rw [hq,hv'] at hp'
      have hi := h1 a he b p hp
      rw [hq,← hp'] at hi
      have hne := L.opposite a he p hp
      change L.color (.inl (p,J.need a p)) ≠ _ at hne
      rw [← hp'] at hne
      rw [hc hi.1,hi.2]
      exact bool_color_ne hne
    obtain ⟨y,t,ht⟩ := h2 hy he
    let x := J.pos b y
    obtain ⟨m,hm,hmt,hmx⟩ := choose_free t.toNat (d (key f x) (f x))
    refine ⟨m,by omega,fun _ => ⟨hm,fun hz => (he (L.cover _ hz)).elim⟩,?_⟩
    intro hx c v hv ha
    have hc := (J.live_color lab hd hx hv ha).2
    obtain ⟨hk,hv',hl,p,hp,hq⟩ := ha
    change J.pos b p = c.1 at hq
    by_cases hpy : p = y
    · have ht' : x = c.1 := (congrArg (J.pos b) hpy.symm).trans hq
      rw [ht',hk,hv'] at hmx
      exact hmx.symm
    have hp' := (hl p hp).2
    change lab (f (J.pos b p)) = J.word b p at hp'
    rw [hq,hv'] at hp'
    have hi := ht p hp hpy
    change (T (J.pos b p)).has (J.word b p) t at hi
    rw [hq,← hp'] at hi
    rw [hc hi.1,hi.2]
    exact hmt.symm
  · refine ⟨3,by decide,fun h' => (hy h').elim,?_⟩
    intro hx c v hv ha
    exact (J.live_color lab hd hx hv ha).1.ne

end PathSpan

/- The four-color induction step. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {A P B V D Q : Type} {r k h p q : ℕ} {F : SimpleGraph B} {H : SimpleGraph V}
  [LinearOrder Q] [Inhabited V] [Fintype V] [Fintype Q] [Fintype A]
  (J : Wiring A P B D Q) (lab : V → B)

def Wiring.reserved (q : ℕ) : Prop :=
  ∀ R : Finset D, #R ≤ q →
    ∃ (owner : Q → D) (miss : D → P),
      ∀ b ∈ R, ∀ p ≠ miss b, owner (J.pos b p) = b

theorem Wiring.extend_four (hF : SmallTwo F h)
    (hu : ∀ e, #(J.use e) = r) (hr : 1 ≤ r)
    (ht : surplus J.use r (5*k+2) univ) (ha : J.reserved q)
    (hi : ExtendFour H lab F (quota r k + 1) h (p+cost Q p) (q+cost Q p)) :
    ExtendFour (branch H (J.link lab)) (J.tag lab) (labelGraph F J.use J.need)
      k (security r k h) p q := by
  intro X Y hx hy z
  obtain ⟨L⟩ := plan_exists hu hr ht z.size z.safe
  let R := Y.toRight.image (fun a => a.2.2)
  have hR : #R ≤ q := card_image_le.trans (card_toRight_le.trans hy)
  obtain ⟨owner,miss,ho⟩ := ha R hR
  obtain ⟨T,hold,h1,h2⟩ := L.route hF J.pos J.part J.word J.same R owner miss ho
  obtain ⟨d,hd⟩ := J.paint_nodes lab hi X Y hx hy T
  have hmr (f : Q → V) (e : A × D) (hm : Sum.inr (f,e) ∈ Y) : e.2 ∈ R :=
    mem_image_of_mem (fun a => a.2.2) (mem_toRight.mpr hm)
  choose m hm hmy hmx using fun f e =>
    J.paint_terminal lab L hd h1 f e (fun he => h2 e.2 (hmr f e he) e.1)
  let color : Tree Q V (A × D) → ℕ := Sum.elim (fun x => d x.1 x.2)
    (fun y => m y.1 y.2)
  refine ⟨color,?_,?_,?_⟩
  · rintro (⟨c,v⟩|⟨f,e⟩) hv
    · exact (hd c).1 _ (mem_slice.mpr hv)
    · exact hm f e
  · rintro (⟨c,v⟩|⟨f,e⟩) hv (⟨c',w⟩|⟨g,b⟩) hw he
    · have hc : c = c' := he.1
      subst c'
      exact (hd c).2.1 v (mem_slice.mpr hv) w (mem_slice.mpr hw) he.2
    · exact hmx g b hw c v (mem_slice.mpr hv) he
    · exact (hmx f e hv c' w (mem_slice.mpr hw) he).symm
    · exact False.elim he
  · rintro (⟨c,v⟩|⟨f,e⟩) hv hw
    · obtain ⟨hd',hb⟩ := (hd c).2.2 v (mem_slice.mpr hv)
        (mem_union_left _ (mem_slice.mpr hw))
      refine ⟨hd',?_⟩
      intro ht'
      have hz := hold c.1 (lab v) ht'
      exact (hb hz.1).trans (congrArg Bool.toNat hz.2)
    · exact hmy f e hw

end PathSpan

/- A uniform row in a subdivided board. -/
open Finset
open scoped Classical
namespace PathSpan

variable {I : Type} {L M : ℕ}

def flatten (p : I × Fin L) (t : Fin M) : I × Fin (L*M) :=
  (p.1,finProdFinEquiv (p.2,t))

def locate (L M : ℕ) (q : I × Fin (L*M)) : I × Fin L :=
  (q.1,(finProdFinEquiv.symm q.2).1)

def splitAt (L M : ℕ) (q : I × Fin (L*M)) : (I × Fin L) × Fin M :=
  (locate L M q,(finProdFinEquiv.symm q.2).2)

@[simp] theorem locate_flat (p : I × Fin L) (t : Fin M) :
    locate L M (flatten p t) = p := by simp [locate,flatten]

@[simp] theorem split_flat (p : I × Fin L) (t : Fin M) :
    splitAt L M (flatten p t) = (p,t) := by simp [splitAt,locate,flatten]

variable [Fintype I]

/-- Product rule for uniform transversals. -/
theorem row_average (f : I × Fin L → ℝ) :
    (∑ g : I → Fin L, ∏ i : I, f (i,g i)) / (Fintype.card (I → Fin L) : ℝ) =
      ∏ i : I, (∑ t : Fin L, f (i,t)) / (L:ℝ) := by
  rw [prod_div_distrib,Fintype.prod_sum]
  simp

def cellAvg (S : Finset (I × Fin L)) (i : I) : ℝ :=
  (∑ t : Fin L, bit ((i,t) ∈ S)) / (L:ℝ)

theorem density_product (S : Finset (I × Fin L)) :
    density S = ∏ i : I, cellAvg S i := by
  have h (g : I → Fin L) :
      survives S g = ∏ i : I, bit ((i,g i) ∈ S) := by
    by_cases hm : ∀ i, (i,g i) ∈ S
    · simp [bit,survives,hm]
    rw [survives,if_neg hm]
    push Not at hm
    obtain ⟨i,hi⟩ := hm
    exact (prod_eq_zero (mem_univ i) (by simp [bit,hi])).symm
  unfold density
  simp_rw [h]
  exact row_average (fun x => bit (x ∈ S))

def subAvg (L M : ℕ) (S : Finset (I × Fin (L*M))) (p : I × Fin L) : ℝ :=
  (∑ t : Fin M, bit (flatten p t ∈ S)) / (M:ℝ)

omit [Fintype I] in
theorem avg_split (L M : ℕ) (S : Finset (I × Fin (L*M))) (i : I) :
    (∑ t : Fin L, subAvg L M S (i,t)) / (L:ℝ) = cellAvg S i := by
  let f : Fin (L*M) → ℝ := fun x => bit ((i,x) ∈ S)
  have hh : ∑ x : Fin (L*M), f x =
      ∑ t : Fin L, ∑ b : Fin M, bit (flatten (i,t) b ∈ S) := by
    rw [← Equiv.sum_comp finProdFinEquiv f,Fintype.sum_prod_type]
    rfl
  change _ = (∑ x : Fin (L*M), f x) / ((L*M:ℕ):ℝ)
  rw [hh,Nat.cast_mul]
  simp only [subAvg,div_eq_mul_inv,← sum_mul,mul_inv_rev, mul_assoc]

def fineMask (L M : ℕ) (S : Finset (I × Fin (L*M))) (g : I → Fin L) :
    Finset ((I × Fin L) × Fin M) :=
  univ.filter fun x => x.1 ∈ row g → flatten x.1 x.2 ∈ S

def coarseMask (L M : ℕ) (S : Finset (I × Fin (L*M))) (f : I × Fin L → Fin M) :
    Finset (I × Fin L) :=
  univ.filter fun p => flatten p (f p) ∈ S

theorem masks_agree (L M : ℕ) (S : Finset (I × Fin (L*M))) (g : I → Fin L)
    (f : I × Fin L → Fin M) :
    survives (fineMask L M S g) f = survives (coarseMask L M S f) g := by
  have he : (∀ p, (p, f p) ∈ fineMask L M S g) ↔
      (∀ i, (i, g i) ∈ coarseMask L M S f) := by
    constructor
    · intro h i
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h (i,g i))).2 (mem_row.mpr rfl)⟩
    · rintro h ⟨i,x⟩
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro hm
      have hg : g i = x := mem_row.mp hm
      subst x
      exact (mem_filter.mp (h i)).2
  simp only [survives,he]

end PathSpan

/- Refine a coarse transversal by a random fine transversal. -/
open Finset
open scoped Classical
namespace PathSpan

variable {I : Type} [Fintype I] {L M : ℕ}

theorem mask_density (L : ℕ) (hM : 0 < M) (S : Finset (I × Fin (L*M))) (g : I → Fin L) :
    density (fineMask L M S g) = ∏ i : I, subAvg L M S (i,g i) := by
  rw [density_product]
  have h1 (p : I × Fin L) (hp : p ∉ row g) :
      cellAvg (fineMask L M S g) p = 1 := by
    have hm : (M:ℝ) ≠ 0 := by positivity
    simp [cellAvg,fineMask,hp,bit,hm]
  have h2 (p : I × Fin L) (hp : p ∈ row g) :
      cellAvg (fineMask L M S g) p = subAvg L M S p := by
    simp [cellAvg,fineMask,hp,subAvg]
  rw [← prod_subset (subset_univ (row g)) (fun p _ hp => h1 p hp),
      prod_congr rfl h2]
  unfold row
  rw [prod_image]
  exact fun _ _ _ _ h => congrArg Prod.fst h

theorem mean_density (L : ℕ) (hM : 0 < M) (S : Finset (I × Fin (L*M))) :
    (∑ g : I → Fin L, density (fineMask L M S g)) / (Fintype.card (I → Fin L) : ℝ) =
      density S := by
  simp_rw [mask_density L hM]
  rw [row_average (subAvg L M S),density_product]
  exact prod_congr rfl fun i _ => avg_split L M S i

variable {Ω J : Type} [Fintype Ω] [Fintype J]

def splitWeight (J : Type) [Fintype J] (μ : Ω → ℝ) (x : Ω × J) : ℝ :=
  μ x.1 / (Fintype.card J : ℝ)

theorem splitWeight_sum (J : Type) [Fintype J] [Nonempty J]
    {μ : Ω → ℝ} (hm : ∑ w, μ w = 1) : ∑ x, splitWeight J μ x = 1 := by
  have hp : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := J)).ne'
  rw [Fintype.sum_prod_type]
  simpa [splitWeight,nsmul_eq_mul,mul_div_cancel₀ _ hp] using hm

theorem split_weighted (μ : Ω → ℝ) (f : Ω × J → ℝ) (d : Ω → ℝ)
    (ha : ∀ w, (∑ j, f (w,j)) / (Fintype.card J : ℝ) = d w) :
    ∑ x, splitWeight J μ x * f x = ∑ w, μ w * d w := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  simp only [splitWeight,← mul_sum,← ha w]
  ring

end PathSpan

/- A weighted sample from two successive sparse systems. -/
open Finset
open scoped Classical
namespace PathSpan

variable {I B Ω : Type} [Fintype I] [Fintype Ω] {δ : ℝ}
    {L M : ℕ} {T : Finset (Test I B L)} {U : Finset (Test (I × Fin L) B M)}

theorem composite_accurate (hL : 0 < L) (hM : 0 < M)
    (hT : Accurate T δ) (hU : Accurate U (δ/32))
    (μ : Ω → ℝ) (S : Ω → Finset (I × Fin (L*M))) (a : I × Fin (L*M) → B)
    (hn : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (hd : ∑ w, μ w * density (S w) < δ/1024) :
    ∃ (e : T) (d : U), d.val.2 = (fun p => a (flatten p (d.val.1 p))) ∧
      e.val.2 = targetWord d.val.2 e.val.1 ∧
      (∑ w, μ w * survives (coarseMask L M (S w) d.val.1) e.val.1) < δ := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let J := I → Fin L
  let fine := fun x : Ω × J => fineMask L M (S x.1) x.2
  have hn' : ∀ x, 0 ≤ splitWeight J μ x :=
    fun x => div_nonneg (hn x.1) (Nat.cast_nonneg _)
  have hd' : ∑ x, splitWeight J μ x * density (fine x) < δ/32/32 := by
    rw [split_weighted μ (fun x => density (fine x)) (fun w => density (S w))
      (fun w => mean_density L hM (S w))]
    linarith
  obtain ⟨d,hdu,hdm,hds⟩ := hU (Ω × J) (splitWeight J μ) fine
    (fun x => a (flatten x.1 x.2)) hn' (splitWeight_sum J hm) hd'
  let coarse := fun w => coarseMask L M (S w) d.1
  have heq (w : Ω) : (∑ j : J, survives (fine (w,j)) d.1) /
      (Fintype.card J : ℝ) = density (coarse w) := by
    unfold density
    exact congrArg (fun x : ℝ => x / (Fintype.card J : ℝ))
      (sum_congr rfl (fun g _ => masks_agree L M (S w) g d.1))
  rw [split_weighted μ (fun x => survives (fine x) d.1) (fun w => density (coarse w)) heq] at hds
  obtain ⟨e,het,hem,hes⟩ := hT Ω μ coarse d.2 hn hm hds
  exact ⟨⟨e,het⟩,⟨d,hdu⟩,hdm,hem,hes⟩

end PathSpan

/- Combining the two finite systems of tests. -/
open Finset
open scoped Classical
namespace PathSpan

variable {I B : Type} [Fintype I] {L M q : ℕ}

def grid (T : Finset (Test I B L)) (U : Finset (Test (I × Fin L) B M)) :
    Wiring T (I × Fin L) B U (I × Fin (L*M)) where
  use e := scope e.val
  need e p := e.val.2 p.1
  pos d p := flatten p (d.val.1 p)
  part := locate L M
  word d := d.val.2
  same d p := locate_flat p (d.val.1 p)

variable {T : Finset (Test I B L)} {U : Finset (Test (I × Fin L) B M)}

theorem grid_size (e : T) : #((grid T U).use e) = Fintype.card I :=
  card_row _

theorem grid_reservation [Nonempty I] [Nonempty (Fin L)] [Nonempty U]
    (hs : surplus scope (Fintype.card (I × Fin L)) q U) : (grid T U).reserved q := by
  intro R hr
  have sub : R.image Subtype.val ⊆ U := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact e.property
  obtain ⟨owner,miss,h⟩ := ownership hs sub (card_image_le.trans hr)
  refine ⟨owner ∘ splitAt L M,miss,?_⟩
  intro d hd p hp
  change owner (splitAt L M (flatten p (d.val.1 p))) = d
  rw [split_flat]
  exact h d (mem_image_of_mem _ hd) p hp

theorem grid_link {V : Type} {lab : V → B} {f : I × Fin (L*M) → V}
    (e : T) (d : U)
    (hd : d.val.2 = fun p => lab (f (flatten p (d.val.1 p))))
    (he : e.val.2 = targetWord d.val.2 e.val.1) (i : I) :
    (grid T U).link lab f (e,d) (flatten (i,e.val.1 i) (d.val.1 (i,e.val.1 i))) := by
  constructor
  · rintro ⟨j,x⟩ hp
    change (j,x) ∈ row e.val.1 at hp
    obtain rfl := (mem_row.mp hp).symm
    change lab (f (flatten _ _)) = e.val.2 j ∧ lab (f (flatten _ _)) = d.val.2 _
    rw [he]
    exact ⟨(congrFun hd (j,e.val.1 j)).symm,(congrFun hd (j,e.val.1 j)).symm⟩
  · exact ⟨_,mem_row.mpr rfl,rfl⟩

end PathSpan

/- A two-level sample still forces a uniform increase of the
fractional chromatic number. -/
open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {r L M : ℕ} {V B : Type} [Inhabited V] [Nonempty (Fin r)]
    {H : SimpleGraph V} {s δ : ℝ}
    [ordP : LinearOrder (Board r (L*M))]
    {T : Finset (Test (Fin r) B L)} {U : Finset (Test (Board r L) B M)}

theorem grid_raise (hL : 0 < L) (hM : 0 < M)
    (ord : ∀ p t : Board r (L*M), p.1 < t.1 → @LT.lt _ ordP.toLT p t)
    (low : Scarce H s) (hs : 1 ≤ s) (hd : 0 < δ) (he : (s + 1/2048)*δ = 1)
    (hr : 1 < (r:ℝ) * (δ/2048/s))
    (hT : Accurate T δ) (hU : Accurate U (δ/32))
    (lab : V → B) :
    Scarce (branch H ((grid T U).link lab)) (s + 1/2048) := by
  let J := grid T U
  have hlen := Nat.mul_pos hL hM
  let _ : Inhabited (Fin r) := Classical.inhabited_of_nonempty inferInstance
  let _ : Inhabited (Fin (L*M)) := ⟨⟨0,hlen⟩⟩
  let _ : Inhabited (Tree (Board r (L*M)) V (T × U)) := ⟨.inl (default,default)⟩
  apply normalized (by linarith) he
  intro Ω inst μ A hn hm hi ha
  obtain ⟨f,hf⟩ := choose_thin hlen ord low (by linarith) (J.link lab) A hn hm hi ha
  have hu := small_end hlen hf hm hs (c := δ/2048) (by positivity) (by linarith) hr
  rw [show 2*(δ/2048) = δ/1024 by ring] at hu
  obtain ⟨e,d,hd',he',hsmall⟩ := composite_accurate hL hM hT hU μ
    (blankMask (traceEvent A f)) (fun p => lab (f p)) hn hm hu
  let p := fun i => flatten (i,e.val.1 i) (d.val.1 (i,e.val.1 i))
  have hl : ∀ i, J.link lab f (e,d) (p i) := grid_link e d hd' he'
  have hh := upper_terminal (J.link lab) hn hi f (e,d) p hl
  apply hsmall.not_ge
  refine le_trans (ha (.inr (f,(e,d)))) (le_trans hh ?_)
  exact le_of_eq (sum_congr rfl fun w _ => by simp [survives,coarseMask,blankMask,p])

end PathSpan

/- Iteration with the number of labels fixed before the trace and mark budgets. -/
open SimpleGraph Finset
open scoped Classical
namespace PathSpan

def Tower (s : ℝ) : Prop :=
  ∀ k : ℕ, ∃ h : ℕ, ∀ g : ℕ, ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B)
    (F : SimpleGraph B), SmallTwo F (max g h) ∧ ∀ p q : ℕ,
      ∃ (V : Type) (_ : Fintype V) (_ : Inhabited V) (H : SimpleGraph V) (lab : V → B),
        (∀ v w, H.Adj v w → F.Adj (lab v) (lab w)) ∧ Scarce H s ∧ ExtendFour H lab F k h p q

theorem tower_one : Tower 1 := by
  intro k
  refine ⟨0,fun g => ⟨Unit,inferInstance,inferInstance,⊥,?_,?_⟩⟩
  · exact fun _ _ => ⟨fun _ => false,fun _ _ _ _ he => False.elim he⟩
  intro p q
  refine ⟨Unit,inferInstance,inferInstance,⊥,fun _ => (),fun _ _ he => False.elim he,?_,?_⟩
  · intro Ω inst μ A hn _
    exact ⟨(),by rw [one_mul];exact mass_upper μ hn A ()⟩
  · intro X Y _ _ z
    have hc := bool_color_le (z.color ())
    exact ⟨fun _ => (z.color ()).toNat,fun _ _ => hc.trans (by decide),fun _ _ _ _ he => False.elim he,
      fun _ _ _ => ⟨hc,fun _ => rfl⟩⟩

variable {s : ℝ}

set_option maxHeartbeats 800000 in
theorem tower_step (old : Tower s) (hs : 1 ≤ s) : Tower (s + 1/2048) := by
  intro k
  have hpos : 0 < s := by linarith
  let δ := (s+1/2048)⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : (s+1/2048)*δ = 1 := mul_inv_cancel₀ (by positivity)
  have hu : δ ≤ 1 := by nlinarith
  have hp : 0 < δ/2048/s := by positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (1/(δ/2048/s))
  have hr' : 1 < (r:ℝ)*(δ/2048/s) := (div_lt_iff₀ hp).mp hr
  have h0 : 0 < r := by exact_mod_cast lt_trans (one_div_pos.mpr hp) hr
  let _ : Nonempty (Fin r) := ⟨⟨0,h0⟩⟩
  obtain ⟨h,ih⟩ := old (quota r k + 1)
  refine ⟨security r k h,?_⟩
  intro g
  let m := max g (security r k h)
  obtain ⟨B,hB,hne,F,hF,hG⟩ := ih m
  obtain ⟨L,hL,T,hsT,hT⟩ := sample_schedule (Fin r) B hd hu (max m (5*k+2))
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let use := fun e : T => scope e.val
  let need := fun (e : T) (x : Board r L) => e.val.2 x.1
  have ht : surplus use r (max m (5*k+2)) univ := by
    have hh := subtype_surplus hsT
    rw [Fintype.card_fin] at hh
    exact hh
  have size : ∀ e, #(use e) = r := fun e => (card_row _).trans (Fintype.card_fin _)
  refine ⟨Tags (Board r L) B T,inferInstance,inferInstance,labelGraph F use need,?_,?_⟩
  · exact label_sparse h0 size (surplus_weaken ht (le_max_left _ _))
      (hF.mono (le_max_left _ _))
  intro p q
  obtain ⟨M,hM,U,hsU,hU⟩ := sample_schedule (Board r L) B (show 0 < δ/32 by positivity)
    (by linarith) q
  obtain ⟨d,hdu,_⟩ := hU.complete (by positivity) (fun _ => Classical.arbitrary B)
  let _ : Nonempty U := ⟨⟨d,hdu⟩⟩
  let J := grid T U
  let ordQ : LinearOrder (Board r (L*M)) :=
    LinearOrder.lift' (fun x : Board r (L*M) => toLex x) toLex.injective
  have ord : ∀ p t : Board r (L*M), p.1 < t.1 → @LT.lt _ ordQ.toLT p t :=
    fun p t h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  let price := cost (Board r (L*M)) p
  obtain ⟨V,hV,hI,H,lab,hm,hl,hf⟩ := hG (p+price) (q+price)
  let q₀ : Board r (L*M) := (⟨0,h0⟩,⟨0,Nat.mul_pos hL hM⟩)
  refine ⟨Tree (Board r (L*M)) V (T × U),inferInstance,⟨.inl ((q₀,default),default)⟩,
    branch H (J.link lab),J.tag lab,J.map lab hm,?_,?_⟩
  · exact grid_raise hL hM ord hl hs hd he hr' hT hU lab
  · exact J.extend_four lab (hF.mono (le_max_right _ _)) size h0
      (surplus_weaken ht (le_max_right _ _)) (grid_reservation hsU) hf

theorem four_tower (n : ℕ) : Tower (1+(n:ℝ)/2048) := by
  induction n with
  | zero => simpa using tower_one
  | succ n ih =>
    rw [Nat.cast_succ, show 1+((n:ℝ)+1)/2048 = 1+(n:ℝ)/2048+1/2048 by ring]
    exact tower_step ih (by simp; positivity)

end PathSpan

/- Short closed walks have even length. -/
open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {V : Type} {G : SimpleGraph V} {g : ℕ}

theorem walk_color {u v : V} (p : G.Walk u v) (c : V → Bool)
    (h : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → c x ≠ c y) :
    (c u = c v ↔ p.length % 2 = 0) := by
  induction p with
  | nil => simp
  | @cons u x v hu p ih =>
    simp only [Walk.support_cons,List.mem_cons] at h
    have hne := h u (Or.inl rfl) x (Or.inr p.start_mem_support) hu
    have heq := ih (fun _ hx _ hy => h _ (Or.inr hx) _ (Or.inr hy))
    rw [Walk.length_cons]
    have hpar : c u = c v ↔ c x ≠ c v := by
      cases hc : c u <;> cases hd : c x <;> cases hg : c v <;> simp_all
    rw [hpar,ne_eq,heq]
    omega

theorem SmallTwo.no_odd (hs : SmallTwo G (g+1)) (v : V) (p : G.Walk v v)
    (ho : Odd p.length) : g < p.length := by
  by_contra! h
  have hh : #p.support.toFinset ≤ g+1 := by
    refine (List.toFinset_card_le p.support).trans ?_
    rw [p.length_support]
    omega
  obtain ⟨c,hc⟩ := hs _ hh
  have hp := (walk_color p c (fun _ hx _ hy =>
    hc _ (List.mem_toFinset.mpr hx) _ (List.mem_toFinset.mpr hy))).mp rfl
  exact (Nat.not_odd_iff.mpr hp) ho

end PathSpan

/- The final path-union theorem on finite simple graphs. -/
open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {V W B : Type} {H : SimpleGraph W} {p : ℕ}

theorem path_union_four {F : SimpleGraph B} {h : ℕ} {lab : W → B}
    (hs : SmallTwo F h) (hf : ExtendFour H lab F 0 h (p+2) 0)
    (e : V ≃ W) : PathUnionBound (H.comap e) p 4 := by
  intro m hm u v P hp
  let Y := fun i => (P i).support.toFinset.image e
  let X := univ.biUnion Y
  have hcov : Several H (p+2) X := by
    refine ⟨Fin m,inferInstance,by simp; omega,Y,?_,?_⟩
    · intro i
      refine more_trace (trace_path (P i) (hp i) e e.injective ?_) (by omega)
      exact fun _ _ h => h
    · intro x hx
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
      exact ⟨i,h⟩
  let z : Pins F 0 h := ⟨∅,fun _ => false,by simp,hs.empty _⟩
  obtain ⟨c,hc,hv,_⟩ := hf X ∅ hcov (by simp) z
  let S := {x | ∃ i, x ∈ (P i).support}
  have hX (x : S) : e x.val ∈ X := by
    obtain ⟨i,hi⟩ := x.property
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (List.mem_toFinset.mpr hi)⟩
  refine ⟨Coloring.mk (fun x : S => (⟨c (e x.val),hc _ (hX x)⟩ : Fin 4)) ?_⟩
  exact fun {a b} hab heq => hv _ (hX a) _ (hX b) hab (congrArg Fin.val heq)

/-- Unbounded fractional chromatic number, arbitrarily large odd girth
and a four-color bound on all induced unions of at most p simple paths.
The paths may overlap. The girth condition applies to all odd closed walks. -/
theorem four_fractional_paths (N p g : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), FractionalLower G (N:ℝ) ∧
      (N : ℕ∞) ≤ G.chromaticNumber ∧
      (∀ v (P : G.Walk v v), Odd P.length → g < P.length) ∧
      PathUnionBound G p 4 := by
  obtain ⟨h,ht⟩ := four_tower (2048*N) 0
  obtain ⟨B,_,_,F,hF,ih⟩ := ht (g+1)
  obtain ⟨V,_,_,H,lab,hm,hl,hf⟩ := ih (p+2) 0
  let e := (Fintype.equivFin V).symm
  have hN : FractionalLower (H.comap e) (N:ℝ) := by
    intro C inst A μ hi hn hc
    refine le_trans ?_ (fractional_lower hl (by positivity) e C A μ hi hn hc)
    push_cast
    linarith
  have hS : SmallTwo (H.comap e) (g+1) :=
    (hF.mono (le_max_left _ _)).map (lab ∘ e) (fun x y ha => hm _ _ ha)
  exact ⟨Fintype.card V, H.comap e, hN, chromatic_lower hN, hS.no_odd,
    path_union_four (hF.mono (le_max_right _ _)) hf e⟩

end PathSpan
