/-
Tanmay Patil with OpenAI Codex, 20 December 2026.
See NOTE.md for the mathematical argument, provenance and related literature.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large fractional chromatic number with six-colorable path unions

The main result is PathSpan.fractional_paths. Given natural numbers N and p,
there is a finite graph in which every fractional coloring costs at least N
and any union of at most p simple paths induces a six-colorable subgraph.
The paths are allowed to overlap. There is no disjointness hypothesis.

The ordinary six-color construction is also used in Open Math Agents PR 327485.
The first Open Math Agents solution to Erdős 640 was due to Shubham Milind
Phal with Gemini in PR 192872. They obtained the sharp three-color bound for
the ordinary chromatic problem. Here the global bound concerns fractional
coloring, via sparse sampling and a weighted argument.
-/

noncomputable section

/- Counting positions in small families -/

open Finset
open scoped Classical
namespace PathSpan

variable {A P : Type} (u : A → Finset P)

def inc (T : Finset A) (x : P) : Finset A := T.filter fun a => x ∈ u a

def grow (T : Finset A) (B : Finset P) : Finset P :=
  B ∪ B.biUnion (fun y => (inc u T y).biUnion u)

def ball (T : Finset A) (x : P) : ℕ → Finset P
  | 0 => {x}
  | n + 1 => grow u T (ball T x n)

theorem self_grow (T : Finset A) (B : Finset P) : B ⊆ grow u T B :=
  subset_union_left

theorem self_ball (T : Finset A) (x : P) (n : ℕ) : x ∈ ball u T x n := by
  induction n with
  | zero => simp [ball]
  | succ n h => exact self_grow u T _ h

theorem ball_mono {T R : Finset A} (h : T ⊆ R) (x : P) {n m : ℕ} (hn : n ≤ m) :
    ball u T x n ⊆ ball u R x m := by
  have hg : ∀ {B C : Finset P}, B ⊆ C → grow u T B ⊆ grow u R C := by
    intro B C hBC
    apply union_subset_union hBC
    intro z hz
    obtain ⟨y, hy, he⟩ := mem_biUnion.mp hz
    obtain ⟨a, ha, hz⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨y, hBC hy, mem_biUnion.mpr
      ⟨a, filter_subset_filter _ h ha, hz⟩⟩
  induction hn with
  | refl =>
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => exact hg ih
  | step hm ih => exact Subset.trans ih (self_grow u R _)

theorem card_ball {T : Finset A} {k D : ℕ} (hs : ∀ a : A, #(u a) ≤ k)
    (hd : ∀ x : P, #(inc u T x) ≤ D) (x : P) (n : ℕ) :
    #(ball u T x n) ≤ (1 + D*k)^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    let B := ball u T x n
    have aux (y : P) : #((inc u T y).biUnion u) ≤ D*k := by
      refine le_trans card_biUnion_le ?_
      calc
        _ ≤ ∑ _a ∈ inc u T y, k := sum_le_sum (fun a _ => hs a)
        _ = #(inc u T y)*k := by simp
        _ ≤ D*k := Nat.mul_le_mul_right k (hd y)
    rw [ball, grow, pow_succ]
    refine le_trans (card_union_le _ _) ?_
    have h : #(B.biUnion (fun y => (inc u T y).biUnion u)) ≤ #B * (D*k) := by
      refine le_trans card_biUnion_le ?_
      simpa using sum_le_sum (s := B)
        (fun y _ => aux y)
    change #B + _ ≤ _
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add ih (h.trans (Nat.mul_le_mul_right _ ih))

/-- A family with no short incidence cycles has one unit of slack on every
nonempty small subfamily. We maintain this counting condition directly. -/
def surplus (k q : ℕ) (T : Finset A) : Prop :=
  ∀ R ⊆ T, #R ≤ q → R.Nonempty → (k-1)*#R+1 ≤ #(R.biUnion u)

theorem close_ball {R : Finset A} {x : P} {n : ℕ}
    (hx : x ∈ R.biUnion u) (h : #(R.biUnion u) ≤ n) :
    ∃ B : Finset P, x ∈ B ∧ grow u R B ⊆ B ∧ B ⊆ ball u R x n := by
  have inside (i : ℕ) : ball u R x i ⊆ R.biUnion u := by
    induction i with
    | zero => simpa [ball] using hx
    | succ i ih =>
      rw [ball, grow]
      refine union_subset ih ?_
      intro y hy
      obtain ⟨z, _, hz⟩ := mem_biUnion.mp hy
      obtain ⟨a, ha, ha'⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, ha'⟩
  by_contra! hno
  have large (i : ℕ) (hi : i ≤ n) : i < #(ball u R x i) := by
    induction i with
    | zero => simp [ball]
    | succ i ih =>
      have hv := hno (ball u R x i) (self_ball u R x i)
      have hs : ¬grow u R (ball u R x i) ⊆ ball u R x i :=
        fun hsub => hv hsub (ball_mono u (Subset.refl R) x (by omega))
      exact lt_of_le_of_lt (ih (by omega)) (card_lt_card ⟨self_grow u R _, hs⟩)
  exact (large n le_rfl).not_ge ((card_le_card (inside n)).trans h)

end PathSpan

/- Inserting a separated row -/

open Finset
open scoped Classical
namespace PathSpan
variable {A P : Type} (u : A → Finset P) {k q : ℕ} {T : Finset A}

theorem apart_surplus (hs : ∀ a : A, #(u a) ≤ k)
    (hT : surplus u k q T) {E : Finset P}
    (hE : ∀ x ∈ E, ∀ y ∈ E, y ∈ ball u T x (q*k) → y = x)
    (R : Finset A) (hR : R ⊆ T) (hm : #R ≤ q) :
    (k-1)*#R ≤ #((R.biUnion u) \ E) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hmeet : ∃ x ∈ E, x ∈ R.biUnion u
    · obtain ⟨x, hx, hy⟩ := hmeet
      have hb : #(R.biUnion u) ≤ q*k := by
        refine le_trans card_biUnion_le ?_
        have hi := sum_le_sum (s := R) (fun a _ => hs a)
        simp at hi
        exact hi.trans (Nat.mul_le_mul_right _ hm)
      obtain ⟨B, hxb, hclosed, hball⟩ := close_ball u hy hb
      let U := R.filter (fun a => (u a ∩ B).Nonempty)
      let W := R \ U
      have hUR : U ⊆ R := filter_subset _ _
      have hn : U.Nonempty := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hy
        exact ⟨a, mem_filter.mpr ⟨ha, x, mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
      have hWR : W ⊂ R := sdiff_ssubset hUR hn
      have hu := hT U (Subset.trans hUR hR) ((card_le_card hUR).trans hm) hn
      have hw := ih W hWR (Subset.trans hWR.1 hR) ((card_le_card hWR.1).trans hm)
      have sub : U.biUnion u ⊆ B := by
        intro y hy
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
        obtain ⟨har, z, hz⟩ := mem_filter.mp ha
        obtain ⟨hza, hzb⟩ := mem_inter.mp hz
        exact hclosed (mem_union_right _ (mem_biUnion.mpr ⟨z, hzb, mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨har, hza⟩, hya⟩⟩))
      have dis : Disjoint (U.biUnion u) (W.biUnion u) := by
        refine disjoint_left.mpr fun y hy hz => ?_
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hz
        obtain ⟨har, hau⟩ := mem_sdiff.mp ha
        exact hau (mem_filter.mpr ⟨har, y, mem_inter.mpr ⟨hya, sub hy⟩⟩)
      have small : #((U.biUnion u) ∩ E) ≤ 1 := by
        apply card_le_one.mpr
        have hx' : ∀ y ∈ U.biUnion u ∩ E, y = x := by
          intro y hy
          obtain ⟨hy₀, hy₁⟩ := mem_inter.mp hy
          exact hE x hx y hy₁ (ball_mono u hR x le_rfl (hball (sub hy₀)))
        exact fun i hi j hj => (hx' i hi).trans (hx' j hj).symm
      have eq : U ∪ W = R := union_sdiff_of_subset hUR
      have hsize : #R = #U + #W := by
        rw [← eq, card_union_of_disjoint disjoint_sdiff_self_right]
      rw [← eq, union_biUnion, union_sdiff_distrib, card_union_of_disjoint
        (dis.mono sdiff_subset sdiff_subset), eq, hsize, Nat.mul_add]
      have H := card_sdiff_add_card_inter (U.biUnion u) E
      omega
    · have eq : R.biUnion u \ E = R.biUnion u := by
        exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun x hx hy => hmeet ⟨x, hy, hx⟩)
      rw [eq]
      rcases R.eq_empty_or_nonempty with he|hn
      · simp [he]
      · exact Nat.le_of_succ_le (hT R hR hm hn)

theorem insert_surplus [DecidableEq A] (hk : 1 ≤ k) (hs : ∀ a : A, #(u a) = k)
    (hT : surplus u k q T) {a : A}
    (hE : ∀ x ∈ u a, ∀ y ∈ u a, y ∈ ball u T x (q*k) → y = x) :
    surplus u k q (insert a T) := by
  intro R hR hm hn
  by_cases ha : a ∈ R
  · have hh := apart_surplus u (fun b => (hs b).le) hT hE
      (R.erase a) (fun _ hx => (mem_insert.mp (hR (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1) ((card_erase_le).trans hm)
    have eu : R.biUnion u = u a ∪ (((R.erase a).biUnion u) \ u a) := by
      rw [union_sdiff_self_eq_union, ← biUnion_insert, insert_erase ha]
    rw [eu, card_union_of_disjoint disjoint_sdiff_self_right, hs,
      ← card_erase_add_one ha, Nat.mul_add, Nat.mul_one]
    omega
  · exact hT R (fun x hx => (mem_insert.mp (hR hx)).resolve_left
      (fun e => ha (e ▸ hx))) hm hn

end PathSpan

/- Rows, tests and their supports -/

open Finset
open scoped Classical
namespace PathSpan
variable {I : Type} [Fintype I] {L : ℕ}

def row (f : I → Fin L) : Finset (I × Fin L) :=
  univ.image fun i => (i,f i)

@[simp] theorem mem_row {i : I} {x : Fin L} {f : I → Fin L} :
    (i,x) ∈ row f ↔ f i = x := by simp [row]

@[simp] theorem card_row (f : I → Fin L) : #(row f) = Fintype.card I := by
  unfold row
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ]

variable {B : Type}

abbrev Test (I B : Type) (L : ℕ) := (I → Fin L) × (I → B)

def scope (e : Test I B L) := row e.1

end PathSpan

/- One exception per test by Hall's theorem -/

open Finset
open scoped Classical
namespace PathSpan

variable {I B : Type} [Fintype I] [Nonempty I] [Nonempty B] {L q : ℕ}

/-- Most requests on any small set of tests can be honored simultaneously. -/
theorem allocate {T R : Finset (Test I B L)}
    (hT : surplus scope (Fintype.card I) q T) (hR : R ⊆ T) (hr : #R ≤ q) :
    ∃ z : I × Fin L → B, ∀ e ∈ R,
      ∃ i₀ : I, ∀ i ≠ i₀, z (i, e.1 i) = e.2 i := by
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
  let val := fun t : R × Fin b => t.1.val.2 (f t).1
  let z := Function.extend f val (fun _ => Classical.arbitrary B)
  refine ⟨z, ?_⟩
  intro e he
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
  intro i hix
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
    _ = e.2 i := congrArg e.2 (congrArg Prod.fst hj)

end PathSpan

/- The tests used by the coloring argument -/

open Finset
open scoped Classical
namespace PathSpan

structure Schedule (I B P E : Type) (q : ℕ) where
  pos : E → I → P
  part : P → I
  want : E → I → B
  same : ∀ e i, part (pos e i) = i
  complete : ∀ g : P → B, ∃ e, ∀ i, g (pos e i) = want e i
  reserve : ∀ R : Finset E, #R ≤ q →
    ∃ z : P → B, ∀ e ∈ R, ∃ i₀, ∀ i ≠ i₀, z (pos e i) = want e i

end PathSpan

/- At least half of the rows stay available -/

open Finset
open scoped Classical
namespace PathSpan
variable {I B : Type} [Fintype I] {L q D C k t : ℕ}

theorem large_fibers {A : Type} (T : Finset A) (f : A → Fin L) (D : ℕ) :
    #(univ.filter fun x => D ≤ #(T.filter (fun a => f a = x))) * D ≤ #T := by
  let S := univ.filter fun x => D ≤ #(T.filter (fun a => f a = x))
  calc
    _ = ∑ _x ∈ S, D := by simp [S]
    _ ≤ ∑ x ∈ S, #(T.filter (fun a => f a = x)) :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ = #(S.biUnion fun x => T.filter (fun a => f a = x)) := by
      symm
      apply card_biUnion
      intro x _ y _ hne
      exact disjoint_left.mpr fun a hx hy =>
        hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    _ ≤ #T := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

/-- Resampling coordinate i gives a counting bound, even when its
forbidden set depends on all the other coordinates. -/
theorem fiber_bound [DecidableEq I] (i : I) (S : (I → Fin L) → Finset (Fin L))
    (hu : ∀ g x, S (Function.update g i x) = S g)
    (hs : ∀ g, t * #(S g) ≤ L) (hL : 0 < L) :
    t * #(univ.filter fun g => g i ∈ S g) ≤ Fintype.card (I → Fin L) := by
  let T := univ.filter fun g => g i ∈ S g
  let F : ((I → Fin L) × Fin L) → Σ _g : I → Fin L, Fin L :=
    fun w => ⟨Function.update w.1 i w.2, w.1 i⟩
  let W := (univ : Finset (I → Fin L)).sigma S
  have hin : #(T ×ˢ (univ : Finset (Fin L))) ≤ #W := by
    refine card_le_card_of_injOn F ?_ ?_
    · rintro ⟨g,x⟩ hw
      exact mem_sigma.mpr ⟨mem_univ _, by
        change g i ∈ S (Function.update g i x)
        rw [hu]
        exact (mem_filter.mp (mem_product.mp hw).1).2⟩
    · rintro ⟨g,x⟩ _ ⟨f,y⟩ _ he
      have h1 : Function.update g i x = Function.update f i y :=
        congrArg Sigma.fst he
      have h2 : g i = f i := congrArg (fun z : Σ _g : I → Fin L, Fin L => z.2) he
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hj : j = i
        · exact hj ▸ h2
        · simpa [hj] using congrFun h1 j
      · simpa using congrFun h1 i
  rw [card_product, card_univ, Fintype.card_fin] at hin
  refine Nat.le_of_mul_le_mul_right ?_ hL
  rw [Nat.mul_assoc]
  refine le_trans (Nat.mul_le_mul_left t hin) ?_
  rw [show #W = ∑ g, #(S g) from card_sigma _ _, mul_sum]
  simpa using sum_le_sum (s := univ) (fun g _ => hs g)

theorem many_good_rows [DecidableEq I] (S : I → (I → Fin L) → Finset (Fin L))
    (hu : ∀ i g x, S i (Function.update g i x) = S i g)
    (hs : ∀ i g, (2*Fintype.card I) * #(S i g) ≤ L) (hL : 0 < L) :
    ∃ F : Finset (I → Fin L), Fintype.card (I → Fin L) ≤ 2 * #F ∧
      ∀ g ∈ F, ∀ i, g i ∉ S i g := by
  let bad := fun i => univ.filter fun g => g i ∈ S i g
  let X := univ.biUnion bad
  have h : 2 * #X ≤ Fintype.card (I → Fin L) := by
    by_cases h0 : Fintype.card I = 0
    · have : (univ : Finset I) = ∅ := card_eq_zero.mp (card_univ.trans h0)
      simp [X,this]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero h0)
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card I) 2]
    refine le_trans (Nat.mul_le_mul_left _ (card_biUnion_le (s := univ) (t := bad))) ?_
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i _ => fiber_bound i (S i) (hu i) (hs i) hL)
  refine ⟨univ \ X, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  · exact fun g hg i hi => (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

def sparseAt (D q : ℕ) (T : Finset (Test I B L)) : Prop :=
  surplus scope (Fintype.card I) q T ∧ ∀ x, #(inc scope T x) ≤ D

theorem sparseAt_empty (D q : ℕ) :
    sparseAt D q (∅ : Finset (Test I B L)) := by
  constructor
  · intro R hr _ hn
    exact (hn.ne_empty (subset_empty.mp hr)).elim
  · simp [inc]

set_option maxHeartbeats 500000 in
theorem sparseAt_step [Nonempty I] (hC : 0 < C) (hD : D = 4 * Fintype.card I * C)
    (hL : 4 * Fintype.card I * (Fintype.card I * (1+D*Fintype.card I)^(q*Fintype.card I)) < L)
    {T : Finset (Test I B L)} (hT : sparseAt D q T) (ht : #T < C*L) :
    ∃ F : Finset (I → Fin L), Fintype.card (I → Fin L) ≤ 2 * #F ∧
      ∀ g ∈ F, ∀ w, sparseAt D q (insert (g,w) T) := by
  let n := Fintype.card I
  have hn : 1 ≤ n := Fintype.card_pos
  let heavy := fun i : I => univ.filter fun x : Fin L => D ≤ #(inc scope T (i,x))
  let near := fun (i : I) (g : I → Fin L) =>
    (univ.erase i).biUnion fun j => ball scope T (j,g j) (q*n)
  let S := fun (i : I) (g : I → Fin L) => heavy i ∪
    (univ.filter fun x : Fin L => (i,x) ∈ near i g)
  have hu (i : I) (g : I → Fin L) (x : Fin L) : S i (Function.update g i x) = S i g := by
    have he : near i (Function.update g i x) = near i g := by
      unfold near
      exact biUnion_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    simp only [S,he]
  have hs (i : I) (g : I → Fin L) : 2*n*#(S i g) ≤ L := by
    have hh : 4*n*#(heavy i) ≤ L := by
      have hh' : #(heavy i)*D ≤ #T := by
        simpa [heavy,inc,scope] using large_fibers T (fun a => a.1 i) D
      refine Nat.le_of_mul_le_mul_right ?_ hC
      rw [show 4*n*#(heavy i)*C = #(heavy i)*D by rw [hD]; dsimp only [n]; ring, Nat.mul_comm L]
      exact hh'.trans ht.le
    let K := univ.filter fun x : Fin L => (i,x) ∈ near i g
    have hk : #K ≤ #(near i g) :=
      card_le_card_of_injOn (fun x => (i,x)) (by intro x hx; exact (mem_filter.mp hx).2)
        (by intro _ _ _ _ h; exact congrArg Prod.snd h)
    have hk' : 4*n*#K ≤ L := by
      refine le_trans (Nat.mul_le_mul_left _ (hk.trans (card_biUnion_le.trans ?_))) hL.le
      have h := sum_le_sum (s := univ.erase i)
        (fun j _ => card_ball scope (fun e => (card_row e.1).le) hT.2 (j,g j) (q*n))
      simp only [sum_const, smul_eq_mul] at h
      exact h.trans (Nat.mul_le_mul_right _ (card_le_univ _))
    refine le_trans (Nat.mul_le_mul_left _ (card_union_le (heavy i) K)) ?_
    rw [Nat.mul_add]
    rw [show 4*n = 2*(2*n) by omega, Nat.mul_assoc] at hh hk'
    omega
  obtain ⟨F,hf,h⟩ := many_good_rows S hu hs (Nat.zero_lt_of_lt hL)
  refine ⟨F,hf,fun g hg w => ?_⟩
  have low : ∀ x ∈ row g, #(inc scope T x) < D := by
    rintro ⟨i,x⟩ hx
    rw [← mem_row.mp hx]
    by_contra! hh
    exact h g hg i (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have far : ∀ x ∈ row g, ∀ y ∈ row g, y ∈ ball scope T x (q*n) → y = x := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy
    rw [← mem_row.mp hx, ← mem_row.mp hy]
    intro hm
    by_cases he : i = j
    · rw [he]
    exact (h g hg j (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨he,mem_univ _⟩,hm⟩⟩))).elim
  refine ⟨insert_surplus (a := (g,w)) scope hn (fun e => card_row e.1) hT.1 far, ?_⟩
  intro x
  unfold inc
  rw [filter_insert]
  split
  next hx => exact le_trans (card_insert_le _ _) (low _ hx)
  next => exact hT.2 x

end PathSpan

/- An exponential potential for selecting tests -/

open Finset
open scoped Classical
namespace PathSpan

variable {E J : Type} [Fintype J]

theorem score_step (u : J → ℝ) (s : J → E → ℝ) {Y : Finset E} (hn : Y.Nonempty)
    (h : ∀ j, ∑ e ∈ Y, Real.exp (s j e) ≤ (#Y : ℝ)) :
    ∃ e ∈ Y, ∑ j, Real.exp (s j e + u j) ≤ ∑ j, Real.exp (u j) := by
  apply exists_le_of_sum_le hn
  rw [sum_comm, sum_const, nsmul_eq_mul, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp_rw [Real.exp_add, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (h j) (Real.exp_pos _).le

theorem balanced [DecidableEq E] {M : ℕ}
    (ok : Finset E → Prop) (s : J → E → ℝ) (hi : ok ∅)
    (step : ∀ T, ok T → #T < M →
      ∃ Y : Finset E, Y.Nonempty ∧ (∀ e ∈ Y, ok (insert e T)) ∧
        ∀ j, ∑ e ∈ Y, Real.exp (s j e) ≤ (#Y : ℝ)) :
    ∃ T, ok T ∧ ∃ f : Fin M → E, (∀ i, f i ∈ T) ∧
      ∀ j, Real.exp (∑ i, s j (f i)) ≤ (Fintype.card J : ℝ) := by
  suffices ∀ n ≤ M, ∃ T, ok T ∧ #T ≤ n ∧ ∃ f : Fin n → E, (∀ i, f i ∈ T) ∧
      ∑ j, Real.exp (∑ i, s j (f i)) ≤ (Fintype.card J : ℝ) by
    obtain ⟨T,ht,_,f,hf,h⟩ := this M le_rfl
    refine ⟨T,ht,f,hf,fun j => le_trans ?_ h⟩
    exact single_le_sum (f := fun j => Real.exp (∑ i, s j (f i)))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ j)
  intro n hn
  induction n with
  | zero => exact ⟨∅, hi, le_rfl, Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨T, ht, hc, f, hf, hu⟩ := ih (by omega)
    obtain ⟨Y, hy, hy', hy''⟩ := step T ht (by omega)
    obtain ⟨e, he, h⟩ := score_step (fun j => ∑ i, s j (f i)) s hy hy''
    let g : Fin (n+1) → E := Fin.cons e f
    refine ⟨insert e T, hy' e he, (card_insert_le _ _).trans (Nat.succ_le_succ hc), g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [g]
      | succ i => simp [g,hf i]
    · simpa [g, Fin.sum_univ_succ] using h.trans hu

theorem exp_cost (δ : ℝ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (v : ℝ) (hv : v = 0 ∨ v = 1) :
    Real.exp ((v - δ) / 2) ≤ 1 + 2*v - δ/4 := by
  rcases hv with rfl|rfl
  · have hp : 0 < Real.exp (δ/2) := Real.exp_pos _
    rw [show (0-δ)/2 = -(δ/2) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hp]
    have h := Real.add_one_le_exp (δ/2)
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*(0 : ℝ)-δ/4 by linarith)]
  · have h := Real.exp_le_exp_of_le (show (1-δ)/2 ≤ 1/2 by linarith)
    have hn := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    norm_num at hn
    linarith

theorem cancel_penalty {Y : Finset E} (f : E → ℝ) (c : ℝ)
    (h : ∑ e ∈ Y, Real.exp (f e) ≤ (#Y : ℝ) * (1+c)) :
    ∑ e ∈ Y, Real.exp (f e - c) ≤ (#Y : ℝ) := by
  simp_rw [Real.exp_sub, div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp c])
    (Nat.cast_nonneg _))

end PathSpan

/- Estimating the effect of the next test -/

open Finset
open scoped Classical
namespace PathSpan

variable {I B : Type} [Fintype I] [Fintype B] {L : ℕ}

abbrev Query (I B : Type) (L : ℕ) := (I × Fin L → B) × Finset (I × Fin L)

def survives (S : Finset (I × Fin L)) (g : I → Fin L) : ℝ :=
  if ∀ i, (i,g i) ∈ S then 1 else 0

theorem survives_bool (S : Finset (I × Fin L)) (g : I → Fin L) :
    survives S g = 0 ∨ survives S g = 1 := by unfold survives;split <;> simp

def density (S : Finset (I × Fin L)) : ℝ :=
  (∑ g, survives S g) / (Fintype.card (I → Fin L) : ℝ)

def targetWord (a : I × Fin L → B) (g : I → Fin L) : I → B :=
  fun i => a (i,g i)

def rawScore (δ : ℝ) (z : Query I B L) (e : Test I B L) : ℝ :=
  if e.2 = targetWord z.1 e.1 then (survives z.2 e.1 - δ)/2 else 0

def adjusted (δ : ℝ) (z : Query I B L) (e : Test I B L) : ℝ :=
  rawScore δ z e - (4*density z.2 - δ/4)/(Fintype.card (I → B) : ℝ)

theorem rawScore_row {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1) (z : Query I B L)
    (g : I → Fin L) :
    ∑ w : I → B, Real.exp (rawScore δ z (g,w)) ≤
      (Fintype.card (I → B) : ℝ) + (2 * survives z.2 g - δ/4) := by
  calc
    _ ≤ ∑ w : I → B, (1 + if w = targetWord z.1 g then 2 * survives z.2 g - δ/4 else 0) := by
      apply sum_le_sum
      intro w _
      by_cases h : w = targetWord z.1 g
      · simp only [rawScore, h, if_true]
        linarith [exp_cost δ hδ hu _ (survives_bool z.2 g)]
      · simp [rawScore,h]
    _ = _ := by simp [sum_add_distrib]

theorem survivors_large_half (hL : 0 < L) (S : Finset (I × Fin L))
    (F : Finset (I → Fin L)) (hf : Fintype.card (I → Fin L) ≤ 2 * #F) :
    ∑ g ∈ F, survives S g ≤ 2*(#F:ℝ)*density S := by
  have hb : 0 < (Fintype.card (I → Fin L) : ℝ) := by
    let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
    exact_mod_cast Fintype.card_pos
  have hd : 0 ≤ density S := by
    apply div_nonneg _ hb.le
    exact sum_nonneg fun g _ => by rcases survives_bool S g with h|h <;> norm_num [h]
  calc
    _ ≤ ∑ g, survives S g := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun g _ _ => by rcases survives_bool S g with h|h <;> norm_num [h])
    _ = (Fintype.card (I → Fin L) : ℝ) * density S :=
      (mul_div_cancel₀ _ hb.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hf) hd

theorem exp_adjusted [Nonempty B] {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1)
    (hL : 0 < L) (F : Finset (I → Fin L)) (hf : Fintype.card (I → Fin L) ≤ 2 * #F)
    (z : Query I B L) :
    ∑ e ∈ F ×ˢ (univ : Finset (I → B)), Real.exp (adjusted δ z e) ≤
      (#(F ×ˢ (univ : Finset (I → B))) : ℝ) := by
  apply cancel_penalty (rawScore δ z)
  rw [sum_product, card_product, card_univ, Nat.cast_mul]
  refine le_trans (sum_le_sum (fun g _ => rawScore_row hδ hu z g)) ?_
  have hb : 0 < (Fintype.card (I → B) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have aux := survivors_large_half hL z.2 F hf
  rw [mul_add,mul_one, mul_assoc (#F:ℝ),mul_div_cancel₀ _ hb.ne']
  linarith

end PathSpan

/- One bound for all labelings and masks -/

open Finset
open scoped Classical
namespace PathSpan

variable {I B : Type} [Fintype I] [Fintype B] [Nonempty B] {q L : ℕ}

theorem query_count (I B : Type) [Fintype I] [Fintype B] (L : ℕ) :
    (Fintype.card (Query I B L) : ℝ) ≤
      Real.exp ((L : ℝ) * (Fintype.card I * ((Fintype.card B : ℝ) * 2))) := by
  simp only [Query,Fintype.card_prod, Fintype.card_fun,Fintype.card_finset,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  let v := (Fintype.card B : ℝ) * 2
  have h : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  calc
    _ ≤ (Real.exp v) ^ (Fintype.card I * L) :=
      pow_le_pow_left₀ (by dsimp [v]; positivity) h _
    _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_mul]; dsimp [v]; congr 1; ring

set_option maxHeartbeats 500000 in
theorem sampling (I B : Type) [Fintype I] [Fintype B] [Nonempty I] [Nonempty B]
    {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (q : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∃ T : Finset (Test I B L),
      surplus scope (Fintype.card I) q T ∧
      ∃ (M : ℕ), 0 < M ∧ ∃ f : Fin M → Test I B L, (∀ i, f i ∈ T) ∧
        ∀ z : Query I B L, ∑ i, rawScore δ z (f i) ≤
          ((M:ℝ) / Fintype.card (I → B)) * (4 * density z.2 - δ / 8) := by
  let a := (Fintype.card (I → B) : ℝ)
  let r := Fintype.card I
  let c := (r:ℝ) * ((Fintype.card B : ℝ) * 2)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Fintype.card_pos
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨C,h⟩ := exists_nat_gt (c / (δ / 8 / a))
  have hd : 0 < δ / 8 / a := by positivity
  have hC : 0 < C := by exact_mod_cast lt_of_le_of_lt (div_nonneg hc hd.le) h
  let D := 4 * r * C
  let L := 4*r*(r*(1+D*r)^(q*r))+1
  have hL : 0 < L := Nat.succ_pos _
  let M := C*L
  have hM : 0 < M := Nat.mul_pos hC hL
  have hb : (L:ℝ)*c ≤ (M:ℝ) * (δ / 8 / a) := by
    have hb' := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp h).le
      (Nat.cast_nonneg (α := ℝ) L)
    dsimp only [M]
    rw [Nat.cast_mul]
    linarith
  let ok := fun T : Finset (Test I B L) => sparseAt D q T
  have st : ∀ T, ok T → #T < M →
      ∃ Y : Finset (Test I B L), Y.Nonempty ∧ (∀ e ∈ Y, ok (insert e T)) ∧
        ∀ z : Query I B L, ∑ e ∈ Y, Real.exp (adjusted δ z e) ≤ (#Y : ℝ) := by
    intro T ht hm
    obtain ⟨F,hf,hg⟩ := sparseAt_step hC rfl (Nat.lt_succ_self _) ht hm
    let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
    have h0 : 0 < Fintype.card (I → Fin L) := Fintype.card_pos
    have hn : F.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun he => by
      rw [he, Nat.mul_zero] at hf
      exact h0.not_ge hf)
    refine ⟨F ×ˢ univ, hn.product univ_nonempty, ?_, exp_adjusted hδ.le hu hL F hf⟩
    exact fun e he => hg e.1 (mem_product.mp he).1 e.2
  obtain ⟨T,hT,f,hf,hs⟩ := balanced ok (adjusted δ) (sparseAt_empty D q) st
  refine ⟨L,hL,T,hT.1,M,hM,f,hf,?_⟩
  intro z
  have hq : ∑ i, adjusted δ z (f i) ≤ (M:ℝ) * (δ / 8 / a) := by
    refine le_trans (b := (L:ℝ)*c) ?_ hb
    exact Real.exp_le_exp.mp ((hs z).trans (query_count I B L))
  simp only [adjusted,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hq
  dsimp only [a] at hq
  simp only [div_eq_mul_inv] at hq ⊢
  linarith

end PathSpan

/- A matching test with small uncovered weight -/

open Finset
open scoped Classical
namespace PathSpan

variable {I B Ω : Type} [Fintype I] [Fintype B] [Nonempty I] [Nonempty B]
    [Fintype Ω] {L q : ℕ} {δ : ℝ}

def Accurate (T : Finset (Test I B L)) (δ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (S : Ω → Finset (I × Fin L))
    (a : I × Fin L → B), (∀ w, 0 ≤ μ w) → (∑ w, μ w) = 1 →
    (∑ w, μ w * density (S w)) < δ/32 →
    ∃ e ∈ T, e.2 = targetWord a e.1 ∧ (∑ w, μ w * survives (S w) e.1) < δ

omit [Nonempty I] in
theorem accurate_of_sample {T : Finset (Test I B L)} {M : ℕ}
    (hM : 0 < M) (f : Fin M → Test I B L) (hf : ∀ i, f i ∈ T)
    (hs : ∀ z : Query I B L, ∑ i, rawScore δ z (f i) ≤
      ((M:ℝ) / Fintype.card (I → B)) * (4 * density z.2 - δ / 8)) :
    Accurate T δ := by
  intro Ω inst μ S a hn hm hu
  let c := (M : ℝ) / Fintype.card (I → B)
  have hc : 0 < c := by
    have hk : 0 < Fintype.card (I → B) := Fintype.card_pos
    dsimp [c]; positivity
  have neg : (∑ w, μ w * (∑ i, rawScore δ (a,S w) (f i))) < 0 := by
    calc
      _ ≤ ∑ w, μ w * (c * (4 * density (S w) - δ/8)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hs (a,S w)) (hn w)
      _ = c * (4 * (∑ w, μ w * density (S w)) - (∑ w, μ w) * (δ/8)) := by
        rw [mul_sum, sum_mul, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun w _ => by ring
      _ < 0 := by rw [hm]; exact mul_neg_of_pos_of_neg hc (by linarith)
  by_contra! h
  apply neg.not_ge
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  by_cases he : (f i).2 = targetWord a (f i).1
  · simp only [rawScore,he, if_true, div_eq_mul_inv]
    have ha := h _ (hf i) he
    calc
      (0:ℝ) ≤ ((∑ w, μ w * survives (S w) (f i).1) - (∑ w, μ w) * δ) * 2⁻¹ :=
        mul_nonneg (by rw [hm, one_mul]; exact sub_nonneg.mpr ha) (by norm_num)
      _ = _ := by
        rw [sum_mul, ← sum_sub_distrib, sum_mul]
        exact sum_congr rfl fun w _ => by ring
  · simp [rawScore,he]

omit [Fintype B] [Nonempty B] in
theorem Accurate.complete {T : Finset (Test I B L)} (h : Accurate T δ) (hδ : 0 < δ)
    (a : I × Fin L → B) : ∃ e ∈ T, e.2 = targetWord a e.1 := by
  have hz : density (∅ : Finset (I × Fin L)) = 0 := by
    simp [density,survives]
  obtain ⟨e,he,hm,_⟩ := h Unit (fun _ => 1) (fun _ => ∅) a
    (fun _ => le_rfl.trans zero_le_one) (by simp) (by simp [hz,hδ])
  exact ⟨e,he,hm⟩

def asSchedule {T : Finset (Test I B L)} (hT : surplus scope (Fintype.card I) q T)
    (h : Accurate T δ) (hδ : 0 < δ) : Schedule I B (I × Fin L) T q where
  pos e i := (i,e.1.1 i)
  part := Prod.fst
  want e := e.1.2
  same _ _ := rfl
  complete a := by
    obtain ⟨e, he, hm⟩ := h.complete hδ a
    exact ⟨⟨e,he⟩,fun i => (congrFun hm i).symm⟩
  reserve R hr := by
    let U := R.image Subtype.val
    have hu : U ⊆ T := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := mem_image.mp hx
      exact t.property
    obtain ⟨f,hf⟩ := allocate hT hu (card_image_le.trans hr)
    exact ⟨f,fun e he => hf e.val (mem_image_of_mem _ he)⟩

theorem sample_schedule (I B : Type) [Fintype I] [Fintype B] [Nonempty I] [Nonempty B]
    (hδ : 0 < δ) (hu : δ ≤ 1) (q : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∃ T : Finset (Test I B L),
      surplus scope (Fintype.card I) q T ∧ Accurate T δ := by
  obtain ⟨L,hl,T,ht,_,hm,f,hf,hs⟩ := sampling I B hδ hu q
  exact ⟨L,hl,T,ht,accurate_of_sample hm f hf hs⟩

end PathSpan

/- Copies indexed by earlier choices -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

/-- Sibling contexts, core vertices and terminal vertices. We allow extra
padding in contexts. Noncanonical sibling copies have no terminal neighbors. -/
abbrev Ctx (P V : Type) := P × (P → V)
abbrev Tree (P V E : Type) := (Ctx P V × V) ⊕ ((P → V) × E)
variable {P V E : Type} [LinearOrder P] [Inhabited V]

def key (f : P → V) (i : P) : Ctx P V :=
  (i, fun j => if j < i then f j else default)

@[simp] theorem key_level (f : P → V) (i : P) : (key f i).1 = i := rfl

theorem key_inside {i j : P} (h : i < j) (f : P → V) :
    key (key f j).2 i = key f i ∧ (key f j).2 i = f i := by
  refine ⟨Prod.ext rfl ?_, if_pos h⟩
  funext a
  by_cases ha : a < i
  · simp [key, ha, ha.trans h]
  · simp [key, ha]

variable (H : SimpleGraph V) (link : (P → V) → E → P → Prop)

def ties (c : Ctx P V) (v : V) (f : P → V) (e : E) : Prop :=
  key f c.1 = c ∧ f c.1 = v ∧ link f e c.1

def branchRel : Tree P V E → Tree P V E → Prop
  | .inl (c,v), .inl (d,w) => c = d ∧ H.Adj v w
  | .inl (c,v), .inr (f,e) => ties link c v f e
  | .inr (f,e), .inl (c,v) => ties link c v f e
  | .inr _, .inr _ => False

def branch : SimpleGraph (Tree P V E) where
  Adj := branchRel H link
  symm := by
    constructor
    rintro (⟨c,v⟩|⟨f,e⟩) (⟨d,w⟩|⟨g,t⟩) h
    · exact And.intro h.1.symm h.2.symm
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (⟨c,v⟩|⟨f,e⟩) h
    · exact H.loopless.irrefl _ h.2
    · exact h

def below (c : Ctx P V) (v : V) : Tree P V E → Prop
  | .inl (d,_) => c.1 < d.1 ∧ key d.2 c.1 = c ∧ d.2 c.1 = v
  | .inr (f,_) => key f c.1 = c ∧ f c.1 = v

theorem below_unique {c : Ctx P V} {v w : V} {x : Tree P V E}
    (hv : below c v x) (hw : below c w x) : v = w := by
  rcases x with ⟨d,u⟩|⟨f,e⟩
  · exact hv.2.2.symm.trans hw.2.2
  · exact hv.2.symm.trans hw.2

/-- A descendant can leave its region only at its owner or in the old prefix. -/
theorem exit_below {c : Ctx P V} {v : V} {x y : Tree P V E}
    (hx : below c v x) (hxy : (branch H link).Adj x y) :
    below c v y ∨ y = .inl (c,v) ∨
      ∃ i : P, y = .inl (key c.2 i, c.2 i) := by
  rcases x with ⟨d,w⟩|⟨f,e⟩ <;> rcases y with ⟨a,u⟩|⟨g,t⟩
  · have ha : d = a := hxy.1
    subst a
    exact Or.inl hx
  · have h1 := key_inside (show c.1 < d.1 from hx.1) g
    have h2 : key g d.1 = d := hxy.1
    rw [h2] at h1
    exact Or.inl ⟨h1.1.symm.trans hx.2.1, h1.2.symm.trans hx.2.2⟩
  · obtain ⟨ha, hu, _⟩ := (show ties link a u f e from hxy)
    have hca : key f c.1 = c := hx.1
    rcases lt_trichotomy c.1 a.1 with h|h|h
    · have h1 := key_inside h f
      rw [ha] at h1
      exact Or.inl ⟨h, h1.1.trans hx.1, h1.2.trans hx.2⟩
    · right; left
      rw [← h] at ha hu
      exact congrArg Sum.inl (Prod.ext (ha.symm.trans hca) (hu.symm.trans hx.2))
    · have h1 := key_inside h f
      rw [hca] at h1
      exact Or.inr (Or.inr ⟨a.1, congrArg Sum.inl
        (Prod.ext (h1.1.trans ha).symm (h1.2.trans hu).symm)⟩)
  · exact False.elim hxy

theorem neighbor_copy {c : Ctx P V} {v : V} {x : Tree P V E}
    (h : (branch H link).Adj (.inl (c,v)) x) :
    (∃ w : V, x = .inl (c,w) ∧ H.Adj v w) ∨ below c v x := by
  rcases x with ⟨d,u⟩|⟨f,e⟩
  · exact Or.inl ⟨u, by rw [show c = d from h.1], h.2⟩
  · exact Or.inr ⟨h.1,h.2.1⟩

end PathSpan

/- A trace and the exceptional ranks in a descendant region -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

/-- A numbering with at most p exceptional ranks. Away from these exceptions
every vertex has neighbors with the preceding and following ranks. In particular
a union of m disjoint paths has such a numbering with p = 2m. -/
def Trace {V : Type} (G : SimpleGraph V) (p : ℕ) (X : Finset V) : Prop :=
  ∃ (r : V → ℕ) (B : Finset ℕ), Set.InjOn r ↑X ∧ #B ≤ p ∧
    ∀ x ∈ X, r x ∉ B →
      (∃ a ∈ X, G.Adj x a ∧ r a+1 = r x) ∧
      (∃ b ∈ X, G.Adj x b ∧ r x+1 = r b)

variable {P V E : Type} [LinearOrder P] [Inhabited V] [Fintype V]
  (H : SimpleGraph V) (link : (P → V) → E → P → Prop)

def slice (X : Finset (Tree P V E)) (c : Ctx P V) : Finset V :=
  univ.filter fun v => Sum.inl (c,v) ∈ X

omit [Inhabited V] in
@[simp] theorem mem_slice {X : Finset (Tree P V E)} {c : Ctx P V} {v : V} :
    v ∈ slice X c ↔ Sum.inl (c,v) ∈ X := by simp [slice]

omit [Inhabited V] in
theorem card_slice (X : Finset (Tree P V E)) (c : Ctx P V) :
    #(slice X c) ≤ #X :=
  card_le_card_of_injOn (fun v => Sum.inl (c,v)) (fun _ => mem_slice.mp)
    (fun _ _ _ _ he => (Prod.mk.inj (Sum.inl.inj he)).2)

def live (X : Finset (Tree P V E)) (c : Ctx P V) : Finset V :=
  univ.filter fun v => ∃ x ∈ X, below c v x

@[simp] theorem mem_live {X : Finset (Tree P V E)} {c : Ctx P V} {v : V} :
    v ∈ live X c ↔ ∃ x ∈ X, below c v x := by simp [live]

/-- Each visited strict descendant region uses a distinct exceptional rank
after the old prefix has been cut. Otherwise its two extreme ranks would
both have to exit through a single vertex in opposite directions. -/
theorem bounds_live [Fintype P] {p : ℕ} {X : Finset (Tree P V E)}
    (h : Trace (branch H link) p X) (c : Ctx P V) :
    #(live X c) ≤ p + Fintype.card P + Fintype.card P := by
  obtain ⟨r,B,hr,hb,ht⟩ := h
  let a := fun i : P => r (.inl (key c.2 i,c.2 i))
  let M := B ∪ univ.image (fun i => a i + 1) ∪ univ.image (fun i => a i - 1)
  have aux (v : V) (hv : v ∈ live X c) :
      ∃ x ∈ X, below c v x ∧ r x ∈ M := by
    let S := X.filter (below c v)
    obtain ⟨x,hx,hvx⟩ := mem_live.mp hv
    have hn : S.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
    obtain ⟨l,hl,hmin⟩ := exists_min_image S r hn
    obtain ⟨b,hd,hmax⟩ := exists_max_image S r hn
    obtain ⟨hlx,hlv⟩ := mem_filter.mp hl
    obtain ⟨hbx,hbv⟩ := mem_filter.mp hd
    by_cases hlo : r l ∈ M
    · exact ⟨l,hlx,hlv,hlo⟩
    by_cases hhi : r b ∈ M
    · exact ⟨b,hbx,hbv,hhi⟩
    have sub : B ⊆ M := Subset.trans subset_union_left subset_union_left
    obtain ⟨u, hu, hlu, hu'⟩ := (ht l hlx (fun e => hlo (sub e))).1
    obtain ⟨w, hw, hbw, hw'⟩ := (ht b hbx (fun e => hhi (sub e))).2
    have he : u = .inl (c,v) := by
      rcases exit_below H link hlv hlu with hd|he|⟨i,hi⟩
      · have := hmin u (mem_filter.mpr ⟨hu,hd⟩)
        omega
      · exact he
      · exact (hlo (mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨i,mem_univ _,by rw [← hu', hi]⟩)))).elim
    have hf : w = .inl (c,v) := by
      rcases exit_below H link hbv hbw with hd|he|⟨i,hi⟩
      · have := hmax w (mem_filter.mpr ⟨hw,hd⟩)
        omega
      · exact he
      · have hei : a i = r w := (congrArg r hi).symm
        exact (hhi (mem_union_right _
          (mem_image.mpr ⟨i,mem_univ _,by rw [hei]; omega⟩))).elim
    have := hmin b hd
    rw [he] at hu'
    rw [hf] at hw'
    omega
  let _ : Nonempty (Tree P V E) := ⟨.inl (c, default)⟩
  choose! f hfX hfV hfM using aux
  have hin : #(live X c) ≤ #M := by
    apply card_le_card_of_injOn (fun v => r (f v))
    · exact fun v hv => hfM v hv
    · intro v hv w hw he
      have h₁ := hfV v hv
      have h₂ := hfV w hw
      have hh := hr (hfX v hv) (hfX w hw) he
      rw [hh] at h₁
      exact below_unique h₁ h₂
  exact hin.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hb (card_image_le.trans (card_univ.le))))
    (card_image_le.trans (card_univ.le))))

end PathSpan

/- The restriction to a sibling copy -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {P V E : Type} [LinearOrder P] [Inhabited V] [Fintype V]
  (H : SimpleGraph V) (link : (P → V) → E → P → Prop)

theorem trace_slice [Fintype P] {p : ℕ} {X : Finset (Tree P V E)}
    (h : Trace (branch H link) p X) (c : Ctx P V) :
    Trace H (p + (p + Fintype.card P + Fintype.card P)) (slice X c) := by
  have hbnd := bounds_live H link h c
  obtain ⟨r,B,hr,hb,ht⟩ := h
  let f := fun v : V => r (.inl (c,v))
  refine ⟨f, B ∪ (live X c).image f, ?_, ?_, ?_⟩
  · intro v hv w hw he
    exact (Prod.mk.inj (Sum.inl.inj (hr (mem_slice.mp hv) (mem_slice.mp hw) he))).2
  · exact (card_union_le _ _).trans (Nat.add_le_add hb (card_image_le.trans hbnd))
  intro v hv he
  have proj : ∀ y ∈ X, (branch H link).Adj (.inl (c,v)) y →
      ∃ w ∈ slice X c, H.Adj v w ∧ f w = r y := by
    intro y hy ha
    rcases neighbor_copy H link ha with ⟨w,rfl,had⟩|hd
    · exact ⟨w,mem_slice.mpr hy,had,rfl⟩
    · exact (he (mem_union_right _ (mem_image_of_mem _
        (mem_live.mpr ⟨y,hy,hd⟩)))).elim
  obtain ⟨⟨a,ha,had,ha'⟩, b,hb,hbd,hb'⟩ := ht _ (mem_slice.mp hv)
    (fun hh => he (mem_union_left _ hh))
  obtain ⟨u,hu,hvu,hru⟩ := proj _ ha had
  obtain ⟨w,hw,hvw,hrw⟩ := proj _ hb hbd
  exact ⟨⟨u,hu,hvu,by rw [hru]; exact ha'⟩,w,hw,hvw,by rw [hrw]; exact hb'⟩

end PathSpan

/- Tracing the union of possibly overlapping paths -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

def Several {V : Type} (G : SimpleGraph V) (p : ℕ) (X : Finset V) : Prop :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ p ∧
    ∃ Y : J → Finset V, (∀ j, Trace G p (Y j)) ∧ ∀ x ∈ X, ∃ j, x ∈ Y j

theorem more_trace {V : Type} {G : SimpleGraph V} {p q : ℕ} {X : Finset V}
    (h : Trace G p X) (hp : p ≤ q) : Trace G q X := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  exact ⟨a,b,h₁,h₂.trans hp,h₃⟩

def cost (P : Type) [Fintype P] (p : ℕ) :=
  (p+1)*(p + Fintype.card P + Fintype.card P)

variable {P V E : Type} [LinearOrder P] [Inhabited V] [Fintype V] [Fintype P]
    (H : SimpleGraph V) (link : (P → V) → E → P → Prop) {p : ℕ} {X : Finset (Tree P V E)}

theorem several_slice (h : Several (branch H link) p X) (c : Ctx P V) :
    Several H (p + cost P p) (slice X c) := by
  obtain ⟨J,hJ,hp,Y,ht,hx⟩ := h
  refine ⟨J,hJ,hp.trans (Nat.le_add_right _ _),fun j => slice (Y j) c,?_,?_⟩
  · intro j
    refine more_trace (trace_slice H link (ht j) c) (Nat.add_le_add_left ?_ p)
    dsimp [cost]
    rw [Nat.succ_mul]
    omega
  · intro v hv
    obtain ⟨j,hj⟩ := hx _ (mem_slice.mp hv)
    exact ⟨j,mem_slice.mpr hj⟩

theorem several_live (h : Several (branch H link) p X) (c : Ctx P V) :
    #(live X c) ≤ cost P p := by
  obtain ⟨J,hJ,hp,Y,ht,hx⟩ := h
  have sub : live X c ⊆ univ.biUnion (fun j => live (Y j) c) := by
    intro v hv
    obtain ⟨x,hx',hd⟩ := mem_live.mp hv
    obtain ⟨j,hj⟩ := hx _ hx'
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_live.mpr ⟨x,hj,hd⟩⟩
  refine le_trans ((card_le_card sub).trans card_biUnion_le) ?_
  refine le_trans (sum_le_sum fun j _ => bounds_live H link (ht j) c) ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hp.trans (Nat.le_succ _))

end PathSpan

/- A branch of prescribed choices -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {V B P E I : Type} {k q : ℕ}

namespace Schedule

variable (D : Schedule I B P E q) (lab : V → B)
def matchLink (f : P → V) (e : E) (i : P) : Prop :=
  (∀ j, lab (f (D.pos e j)) = D.want e j) ∧ D.pos e (D.part i) = i

def tag : Tree P V E → (I × B) ⊕ Unit
  | .inl (c,v) => .inl (D.part c.1, lab v)
  | .inr _ => .inr ()

variable [LinearOrder P] [Inhabited V]

theorem pick_branch [Fintype P]
    (c : Ctx P V → V → ℕ) (g : P → ℕ)
    (h : ∀ i : P, ∀ f : P → V, ∃ v, c (key f i) v = g i) :
    ∃ f : P → V, ∀ i, c (key f i) (f i) = g i := by
  suffices ∀ S : Finset P, ∃ f : P → V, ∀ i ∈ S, c (key f i) (f i) = g i by
    obtain ⟨f,hf⟩ := this univ
    exact ⟨f, fun i => hf i (mem_univ i)⟩
  intro S
  induction S using strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · exact ⟨default,by simp [hs]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image S id hs
    obtain ⟨f,hf⟩ := ih _ (erase_ssubset hi)
    obtain ⟨v,hv⟩ := h i f
    refine ⟨Function.update f i v, ?_⟩
    intro j hj
    have hji : j ≤ i := hmax j hj
    have he : key (Function.update f i v) j = key f j := by
      refine Prod.ext rfl ?_
      funext t
      by_cases ht : t < j
      · simp [key, ht, (ht.trans_le hji).ne]
      · simp [key, ht]
    rw [he]
    by_cases heq : j = i
    · subst j
      rw [Function.update_self]
      exact hv
    rw [Function.update_of_ne heq]
    exact hf j (mem_erase.mpr ⟨heq,hj⟩)

end Schedule

end PathSpan

/- Extending a coloring from the copies to the terminals -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

/-- Colors in 0..5 suffice. A small marked set avoids 5, and the
specified label on that marked set is confined to the pair 0,1. -/
def Flexible {V B : Type} (G : SimpleGraph V) (lab : V → B) (p q : ℕ) : Prop :=
  ∀ (X Y : Finset V), Several G p X → #Y ≤ q → ∀ j : B,
    ∃ c : V → ℕ, (∀ x ∈ X, c x < 6) ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c x ≠ c y) ∧
      (∀ x ∈ X, x ∈ Y → c x < 5 ∧ (lab x = j → c x < 2))

variable {V B P E I : Type} {p q : ℕ}

namespace Schedule

def pick (tag : (I × B) ⊕ Unit) (i : I) (b : B) :=
  match tag with
  | .inl (t,j) => if i = t then j else b
  | .inr _ => b

def perm (tag : (I × B) ⊕ Unit) (x : ℕ) :=
  match tag with
  | .inl _ => x
  | .inr _ => if x < 2 then x+2 else if x < 4 then x-2 else x

theorem perm_inj (t : (I × B) ⊕ Unit) : Function.Injective (perm t) := by
  intro x y h
  cases t with
  | inl => exact h
  | inr => simp only [perm] at h; split_ifs at h <;> omega

theorem perm_six (t : (I × B) ⊕ Unit) {x : ℕ} (h : x < 6) : perm t x < 6 := by
  cases t with
  | inl => exact h
  | inr => simp only [perm]; split_ifs <;> omega

theorem perm_five (t : (I × B) ⊕ Unit) {x : ℕ} (h : x < 5) : perm t x < 5 := by
  cases t with
  | inl => exact h
  | inr => simp only [perm]; split_ifs <;> omega

/-- For a marked terminal, one exception comes from the allocation and at
most one more from honoring the specified label. -/
theorem terminal_color (t : (I × B) ⊕ Unit) (b : I → B) (d : I → ℕ)
    (active : I → Prop) (j : I) (h : ∀ i ≠ j, active i → pick t i (b i) = b i → d i < 2) :
    ∃ m : ℕ, m < 5 ∧ (t = .inr () → m < 2) ∧ ∀ i, active i → perm t (d i) ≠ m := by
  rcases t with ⟨i₀,t⟩|⟨⟩
  · have hfree : ∃ m, 2 ≤ m ∧ m < 5 ∧ d i₀ ≠ m ∧ d j ≠ m := by
      by_cases a : d i₀ ≠ 2 ∧ d j ≠ 2
      · exact ⟨2,by omega⟩
      by_cases b : d i₀ ≠ 3 ∧ d j ≠ 3
      · exact ⟨3,by omega⟩
      exact ⟨4,by omega⟩
    obtain ⟨m,hm,hu,hi,hj⟩ := hfree
    refine ⟨m,hu, by simp, ?_⟩
    intro i hac
    change d i ≠ m
    by_cases he : i = i₀
    · simpa [he] using hi
    by_cases he' : i = j
    · simpa [he'] using hj
    have := h i he' hac (by simp [pick, he])
    omega
  · obtain ⟨m,hm,he⟩ : ∃ m, m < 2 ∧ perm (.inr () : (I × B) ⊕ Unit) (d j) ≠ m := by
      by_cases he : perm (.inr () : (I × B) ⊕ Unit) (d j) = 0
      · exact ⟨1, by omega⟩
      exact ⟨0, by omega⟩
    refine ⟨m,by omega,fun _ => hm, ?_⟩
    intro i hac
    by_cases he' : i = j
    · simpa [he'] using he
    have ha := h i he' hac rfl
    simp only [perm, if_pos ha]
    omega

def price (P : Type) [Fintype P] (p : ℕ) := cost P p

variable [LinearOrder P] [Fintype P] [Fintype V] [Inhabited V]
    (D : Schedule I B P E q) (lab : V → B) {H : SimpleGraph V}

theorem paint_cores
    (hF : Flexible H lab (p + price P p) (q + price P p))
    (X Y : Finset (Tree P V E)) (hx : Several (branch H (D.matchLink lab)) p X)
    (hy : #Y ≤ q) (t : (I × B) ⊕ Unit) (z : P → B) :
    ∃ d : Ctx P V → V → ℕ,
      ∀ c, (∀ x ∈ slice X c, d c x < 6) ∧
        (∀ x ∈ slice X c, ∀ y ∈ slice X c, H.Adj x y → d c x ≠ d c y) ∧
        ∀ x ∈ slice X c, (x ∈ slice Y c ∨ x ∈ live X c) →
          d c x < 5 ∧ (lab x = pick t (D.part c.1) (z c.1) → d c x < 2) := by
  choose d hd ha hm using fun c : Ctx P V => hF (slice X c) (slice Y c ∪ live X c)
    (several_slice H _ hx c)
    ((card_union_le _ _).trans (Nat.add_le_add ((card_slice _ _).trans hy)
      (several_live H _ hx c))) (pick t (D.part c.1) (z c.1))
  exact ⟨d,fun c => ⟨hd c,ha c,fun x h₁ h₂ => hm c _ h₁ (mem_union.mpr h₂)⟩⟩

end Schedule
end PathSpan

open SimpleGraph Finset
open scoped Classical
namespace PathSpan.Schedule

variable {V B P E I : Type} {p q : ℕ} [LinearOrder P] [Fintype V] [Inhabited V]
  (D : Schedule I B P E q) (lab : V → B) {H : SimpleGraph V}

omit [LinearOrder P] [Fintype V] in
include lab in
theorem request (X : Finset (Tree P V E)) (hq : #X ≤ q) :
    ∃ z : P → B, ∀ (f : P → V) (e : E), Sum.inr (f,e) ∈ X →
      ∃ i₀, ∀ i ≠ i₀, z (D.pos e i) = D.want e i := by
  obtain ⟨e, _⟩ := D.complete (fun _ => lab default)
  let get : Tree P V E → E := Sum.elim (fun _ => e) Prod.snd
  obtain ⟨z,hz⟩ := D.reserve (X.image get) (card_image_le.trans hq)
  exact ⟨z,fun _ _ h => hz _ (mem_image_of_mem get h)⟩

theorem paint_leaf
    (X Y : Finset (Tree P V E)) (t : (I × B) ⊕ Unit) (z : P → B)
    (d : Ctx P V → V → ℕ)
    (hd : ∀ c, ∀ x ∈ slice X c, x ∈ live X c →
      d c x < 5 ∧ (lab x = pick t (D.part c.1) (z c.1) → d c x < 2))
    (f : P → V) (e : E)
    (hz : Sum.inr (f,e) ∈ Y → ∃ i₀, ∀ i ≠ i₀, z (D.pos e i) = D.want e i) :
    ∃ m : ℕ, m < 6 ∧
      (Sum.inr (f,e) ∈ Y → m < 5 ∧ (Sum.inr () = t → m < 2)) ∧
      (Sum.inr (f,e) ∈ X → ∀ c, ∀ x ∈ slice X c,
        ties (D.matchLink lab) c x f e → perm t (d c x) ≠ m) := by
  by_cases hy : Sum.inr (f,e) ∈ Y
  · obtain ⟨j,hj⟩ := hz hy
    let g := fun i : I => d (key f (D.pos e i)) (f (D.pos e i))
    let enabled := fun i : I => Sum.inr (f,e) ∈ X ∧
      f (D.pos e i) ∈ slice X (key f (D.pos e i)) ∧
      lab (f (D.pos e i)) = D.want e i
    have good : ∀ i ≠ j, enabled i →
        pick t i (D.want e i) = D.want e i → g i < 2 := by
      intro i hij ha hp
      obtain ⟨he,hx,hh⟩ := ha
      refine (hd _ _ hx (mem_live.mpr ⟨.inr (f,e), he, And.intro rfl rfl⟩)).2 ?_
      rw [key_level,D.same,hj i hij,hp,hh]
    obtain ⟨m,hm,hs,he⟩ := terminal_color t (D.want e) g enabled j good
    refine ⟨m, by omega,fun _ => ⟨hm,fun h => hs h.symm⟩, ?_⟩
    intro hx c x hc ht
    obtain ⟨ha,hb,hl,hi⟩ := ht
    have hi' : enabled (D.part c.1) := by
      refine ⟨hx,?_,hl _⟩
      rw [hi,ha,hb]
      exact hc
    have h := he _ hi'
    dsimp only [g] at h
    rw [hi,ha,hb] at h
    exact h
  · refine ⟨5,by decide,by simp [hy],?_⟩
    intro hf c x hx ht
    have hv := mem_live.mpr (show ∃ y ∈ X, below c x y from
      ⟨.inr (f,e),hf,And.intro ht.1 ht.2.1⟩)
    exact (perm_five t (hd c x hx hv).1).ne
end PathSpan.Schedule

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {V B P E I : Type} {p q : ℕ} [LinearOrder P] [Fintype P] [Fintype V] [Inhabited V]

theorem Schedule.flex (D : Schedule I B P E q) (lab : V → B) {H : SimpleGraph V}
    (hF : Flexible H lab (p + Schedule.price P p) (q + Schedule.price P p)) :
    Flexible (branch H (D.matchLink lab)) (D.tag lab) p q := by
  intro X Y hx hy t
  obtain ⟨z,hz⟩ := D.request lab Y hy
  obtain ⟨d,hd⟩ := D.paint_cores lab hF X Y hx hy t z
  choose m hm hmy hmx using fun f e =>
    D.paint_leaf lab X Y t z d (fun c v hv hl =>
      (hd c).2.2 v hv (Or.inr hl)) f e (hz f e)
  let color : Tree P V E → ℕ := Sum.elim (fun x => Schedule.perm t (d x.1 x.2))
    (fun y => m y.1 y.2)
  refine ⟨color,?_,?_,?_⟩
  · rintro (⟨c,v⟩|⟨f,e⟩) hv
    · exact Schedule.perm_six t ((hd c).1 _ (mem_slice.mpr hv))
    · exact hm f e
  · rintro (⟨c,v⟩|⟨f,e⟩) hv (⟨c',w⟩|⟨g,b⟩) hw he
    · have hc : c = c' := he.1
      subst c'
      exact fun heq => (hd c).2.1 v (mem_slice.mpr hv) w (mem_slice.mpr hw) he.2
        (Schedule.perm_inj t heq)
    · exact hmx g b hw c v (mem_slice.mpr hv) he
    · exact (hmx f e hv c' w (mem_slice.mpr hw) he).symm
    · exact False.elim he
  · rintro (⟨c,v⟩|⟨f,e⟩) hv hw
    · obtain ⟨ha,hb⟩ := (hd c).2.2 v (mem_slice.mpr hv) (Or.inl (mem_slice.mpr hw))
      refine ⟨Schedule.perm_five t ha,?_⟩
      intro ht
      subst t
      exact hb (by simp [Schedule.tag,Schedule.pick])
    · exact hmy f e hw
end PathSpan

/- Weights on independent sets and the greedy inequality -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {V Ω : Type} [Fintype Ω] {s δ : ℝ} {H : SimpleGraph V}

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_mem (p : Prop) : 0 ≤ bit p ∧ bit p ≤ 1 := by
  unfold bit
  split <;> norm_num

def Independent (H : SimpleGraph V) (A : Ω → V → Prop) : Prop :=
  ∀ w x y, H.Adj x y → A w x → A w y → False

def visit (μ : Ω → ℝ) (A : Ω → V → Prop) (v : V) : ℝ :=
  ∑ w, μ w * bit (A w v)

/-- A lower bound on fractional chromatic number. This homogeneous form
allows zero total mass and arbitrary repetitions of the independent sets. -/
def Scarce (H : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (A : Ω → V → Prop), (∀ w, 0 ≤ μ w) →
    Independent H A → ∃ v, s * visit μ A v ≤ ∑ w, μ w

theorem mass_upper (μ : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w) (A : Ω → V → Prop) (v : V) :
    visit μ A v ≤ ∑ w, μ w :=
  sum_le_sum fun w _ => mul_le_of_le_one_right (hμ w) (bit_mem _).2

theorem normalized [Inhabited V] (hs : 0 < s) (hd : s * δ = 1)
    (h : ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (A : Ω → V → Prop),
      (∀ w, 0 ≤ μ w) → (∑ w, μ w) = 1 → Independent H A →
      (∀ v, δ ≤ visit μ A v) → False) : Scarce H s := by
  intro Ω inst μ A hn hi
  let c := ∑ w, μ w
  by_cases hp : 0 < c
  · by_contra! ha
    let ν := fun w => c⁻¹ * μ w
    apply h Ω ν A (fun w => mul_nonneg (inv_nonneg.mpr hp.le) (hn w))
    · exact (mul_sum _ _ _).symm.trans (inv_mul_cancel₀ hp.ne')
    · exact hi
    intro v
    have he : visit ν A v = c⁻¹ * visit μ A v := by
      unfold visit
      rw [mul_sum]
      exact sum_congr rfl fun w _ => mul_assoc _ _ _
    rw [he, inv_mul_eq_div, le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_assoc, hd, one_mul]
    exact (ha v).le
  · have hz : c = 0 := le_antisymm (not_lt.mp hp) (sum_nonneg fun w _ => hn w)
    refine ⟨default, le_trans (mul_le_mul_of_nonneg_left (mass_upper μ hn A default) hs.le) ?_⟩
    change s*c ≤ c
    rw [hz, mul_zero]

theorem spend_mass (low : Scarce H s) (hs : 0 ≤ s)
    (μ : Ω → ℝ) (A : Ω → V → Prop) (hn : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (hi : Independent H A) (ha : ∀ v, δ ≤ visit μ A v) (u : Ω → ℝ) (hu : ∀ w, u w ≤ 1) :
    ∃ v, s * (∑ w, μ w * u w * (1 - bit (A w v))) ≤
      (s-1) * (∑ w, μ w * u w) + (1-s*δ) := by
  let ν := fun w => μ w * (1-u w)
  obtain ⟨v,hv⟩ := low Ω ν A (fun w =>
    mul_nonneg (hn w) (sub_nonneg.mpr (hu w))) hi
  have total : (∑ w, ν w) = 1 - (∑ w, μ w * u w) := by
    simp only [ν,mul_sub,mul_one,sum_sub_distrib,hm]
  have he : (∑ w, μ w * u w * (1 - bit (A w v))) =
      (∑ w, μ w * u w) - visit μ A v + visit ν A v := by
    unfold visit
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by dsimp [ν];ring
  rw [total] at hv
  refine ⟨v,?_⟩
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (ha v) hs]

end PathSpan

/- Uncovered weight as a product of averages -/

open Finset
open scoped Classical
namespace PathSpan

variable {r L : ℕ} {Ω : Type} [Fintype Ω]

abbrev Board (r L : ℕ) := Fin r × Fin L

def blankMask (A : Ω → Board r L → Prop) (w : Ω) : Finset (Board r L) :=
  univ.filter fun p => ¬ A w p

def factor (A : Ω → Board r L → Prop) (i : Fin r) (w : Ω) : ℝ :=
  (∑ t : Fin L, (1 - bit (A w (i,t)))) / (L:ℝ)

def partialWeight (A : Ω → Board r L → Prop) (n : ℕ) (w : Ω) : ℝ :=
  ∏ i ∈ univ.filter (fun i : Fin r => i.val < n), factor A i w

omit [Fintype Ω] in
theorem density_eq (A : Ω → Board r L → Prop) (w : Ω) :
    density (blankMask A w) = partialWeight A r w := by
  have h (g : Fin r → Fin L) : survives (blankMask A w) g =
      ∏ i : Fin r, (1 - bit (A w (i,g i))) := by
    by_cases ha : ∀ i, ¬ A w (i,g i)
    · simp [survives,blankMask,ha,bit]
    · push Not at ha
      obtain ⟨i,hi⟩ := ha
      have hz : ¬ (∀ j, (j,g j) ∈ blankMask A w) :=
        fun he => (mem_filter.mp (he i)).2 hi
      rw [survives, if_neg hz]
      exact (prod_eq_zero (mem_univ i) (by simp [bit,hi])).symm
  have hR : univ.filter (fun i : Fin r => i.val < r) = univ :=
    filter_true_of_mem (fun i _ => i.isLt)
  unfold density partialWeight
  rw [hR]
  simp_rw [h, factor]
  rw [prod_div_distrib, Fintype.prod_sum]
  simp
  congr 1
  refine sum_congr ?_ (fun _ _ => rfl)
  ext g
  simp

omit [Fintype Ω] in
theorem factor_mem (A : Ω → Board r L → Prop) (i : Fin r) (w : Ω) (hL : 0 < L) :
    0 ≤ factor A i w ∧ factor A i w ≤ 1 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  constructor
  · exact div_nonneg (sum_nonneg fun t _ => sub_nonneg.mpr (bit_mem _).2) hp.le
  · rw [factor, div_le_iff₀ hp, one_mul]
    have h := sum_le_sum (s := univ) (fun t : Fin L => fun _ =>
      show 1 - bit (A w (i,t)) ≤ 1 from sub_le_self _ (bit_mem _).1)
    simpa using h

omit [Fintype Ω] in
theorem partial_mem (A : Ω → Board r L → Prop) (n : ℕ) (w : Ω) (hL : 0 < L) :
    0 ≤ partialWeight A n w ∧ partialWeight A n w ≤ 1 :=
  ⟨prod_nonneg (fun i _ => (factor_mem A i w hL).1),
    prod_le_one (fun i _ => (factor_mem A i w hL).1) (fun i _ => (factor_mem A i w hL).2)⟩

omit [Fintype Ω] in
theorem partial_succ (A : Ω → Board r L → Prop) (i : Fin r) (w : Ω) :
    partialWeight A (i.val+1) w = factor A i w * partialWeight A i.val w := by
  have eq : univ.filter (fun j : Fin r => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin r => j.val < i.val) := by
    ext x
    simp only [mem_insert, mem_filter, mem_univ,true_and,Fin.ext_iff]
    omega
  unfold partialWeight
  rw [eq,prod_insert (by simp)]

omit [Fintype Ω] in
theorem partial_congr (A B : Ω → Board r L → Prop) (n : ℕ)
    (h : ∀ w p, p.1.val < n → A w p = B w p) :
    partialWeight A n = partialWeight B n := by
  funext w
  refine prod_congr rfl fun i hi => ?_
  unfold factor
  congr 1
  exact sum_congr rfl fun t _ => by rw [h w (i,t) (mem_filter.mp hi).2]

end PathSpan

/- A bound for the final uncovered weight -/

open Finset
open scoped Classical
namespace PathSpan

variable {r L : ℕ} {Ω : Type} [Fintype Ω] {s δ c : ℝ}

def rest (μ : Ω → ℝ) (A : Ω → Board r L → Prop) (n : ℕ) : ℝ :=
  ∑ w, μ w * partialWeight A n w

def decline (μ : Ω → ℝ) (A : Ω → Board r L → Prop) (s δ : ℝ) : Prop :=
  ∀ p : Board r L, s * (∑ w, μ w * partialWeight A p.1.val w * (1 - bit (A w p))) ≤
    (s-1) * rest μ A p.1.val + (1-s*δ)

theorem block_step {μ : Ω → ℝ} {A : Ω → Board r L → Prop}
    (h : decline μ A s δ) (hL : 0 < L) (i : Fin r) :
    s * rest μ A (i.val+1) ≤ (s-1) * rest μ A i.val + (1-s*δ) := by
  have hs := sum_le_sum (s := univ) (fun t : Fin L => fun _ => h (i,t))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hs
  rw [sum_comm] at hs
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by exact_mod_cast hL)
  refine le_trans (le_of_eq ?_) hs
  rw [mul_left_comm, rest, mul_sum]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  simp only [partial_succ,factor,← mul_sum]
  have h0 : (L:ℝ) ≠ 0 := by positivity
  rw [show ∀ a b c : ℝ, (L:ℝ) * (a * (b / L * c)) = a*c*b from fun a b c => by
    rw [show (L:ℝ) * (a * (b/L*c)) = a*c*((L:ℝ) * (b/L)) by ring, mul_div_cancel₀ b h0]]

theorem iterate_decay (U : ℕ → ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hr : 1 < (r:ℝ) * (c/s))
    (h0 : U 0 = 1)
    (h : ∀ i : Fin r, s * U (i.val+1) ≤ (s-1) * U i.val + c) :
    U r < 2*c := by
  have hsp : 0 < s := by linarith
  by_contra! hbad
  have big (n : ℕ) (hn : n ≤ r) :
      2*c + (n:ℝ)*(c/s) ≤ U (r-n) := by
    induction n with
    | zero => simpa using hbad
    | succ n ih =>
      have htop := ih (by omega)
      let i : Fin r := ⟨r-(n+1),by omega⟩
      have he : r-n = i.val+1 := by dsimp [i]; omega
      rw [he] at htop
      have hstep := h i
      have hn' : 0 ≤ (n:ℝ) * (c/s) := by positivity
      have hcur : 2*c ≤ U i.val := by
        by_contra! hh
        have hx := mul_le_mul_of_nonneg_left hh.le (show 0 ≤ s-1 by linarith)
        nlinarith [mul_le_mul_of_nonneg_left htop hsp.le]
      have drop : U (i.val+1) + c/s ≤ U i.val := by
        apply le_of_mul_le_mul_left _ hsp
        rw [mul_add,mul_div_cancel₀ _ hsp.ne']
        linarith
      rw [Nat.cast_succ]
      change _ ≤ U i.val
      linarith
  have he := big r le_rfl
  rw [Nat.sub_self,h0] at he
  linarith

end PathSpan

/- Choosing the branch a level at a time -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {r L : ℕ} {Ω V E : Type} [Fintype Ω] [Inhabited V] {H : SimpleGraph V}
    {s δ : ℝ} {μ : Ω → ℝ} [ordP : LinearOrder (Board r L)]

def core (f : Board r L → V) (p : Board r L) : Tree (Board r L) V E :=
  .inl (key f p, f p)

def traceEvent (A : Ω → Tree (Board r L) V E → Prop)
    (f : Board r L → V) (w : Ω) (p : Board r L) : Prop :=
  A w (core f p)

omit [Fintype Ω] in
theorem past_agrees (ord : ∀ p t : Board r L, p.1 < t.1 → @LT.lt _ ordP.toLT p t)
    (A : Ω → Tree (Board r L) V E → Prop)
    (f : Board r L → V) (p : Board r L) :
    partialWeight (traceEvent A (key f p).2) p.1.val = partialWeight (traceEvent A f) p.1.val := by
  apply partial_congr
  intro w t ht
  obtain ⟨h1,h2⟩ := key_inside (ord t p ht) f
  simp [traceEvent,core,h1,h2]

theorem choose_thin (hL : 0 < L)
    (ord : ∀ p t : Board r L, p.1 < t.1 → @LT.lt _ ordP.toLT p t)
    (low : Scarce H s) (hs : 0 ≤ s)
    (link : (Board r L → V) → E → Board r L → Prop)
    (A : Ω → Tree (Board r L) V E → Prop) (hn : ∀ w, 0 ≤ μ w)
    (hm : ∑ w, μ w = 1) (hi : Independent (branch H link) A) (ha : ∀ v, δ ≤ visit μ A v) :
    ∃ f : Board r L → V, decline μ (traceEvent A f) s δ := by
  let item := fun (c : Ctx (Board r L) V) w (v : V) => A w (.inl (c,v))
  let weight := fun (c : Ctx (Board r L) V) => partialWeight (traceEvent A c.2) c.1.1.val
  let good := fun (c : Ctx (Board r L) V) v =>
    s * (∑ w, μ w * weight c w * (1 - bit (item c w v))) ≤
      (s-1) * (∑ w, μ w * weight c w) + (1-s*δ)
  have avail (c : Ctx (Board r L) V) : ∃ v, good c v := by
    have hind : Independent H (item c) := fun w x y hxy =>
      hi w (.inl (c,x)) (.inl (c,y)) (And.intro rfl hxy)
    exact spend_mass low hs μ (item c) hn hm hind (fun v => ha (.inl (c,v)))
      (weight c) (fun w => (partial_mem _ _ w hL).2)
  let rule := fun c v => if good c v then 0 else 1
  have can (p : Board r L) (f : Board r L → V) : ∃ v, rule (key f p) v = 0 := by
    obtain ⟨v,hv⟩ := avail (key f p)
    exact ⟨v,if_pos hv⟩
  obtain ⟨f,hf⟩ := Schedule.pick_branch rule (fun _ => 0) can
  refine ⟨f,fun p => ?_⟩
  have hh : good (key f p) (f p) := by simpa [rule] using hf p
  have hw : weight (key f p) = partialWeight (traceEvent A f) p.1.val :=
    past_agrees ord A f p
  dsimp only [good] at hh
  rw [hw] at hh
  exact hh

omit ordP in
theorem small_end {A : Ω → Board r L → Prop} (hL : 0 < L)
    (h : decline μ A s δ) (hm : ∑ w, μ w = 1)
    (hs : 1 ≤ s) {c : ℝ} (hc : 0 < c) (he : 1-s*δ = c)
    (hr : 1 < (r:ℝ) * (c/s)) :
    ∑ w, μ w * density (blankMask A w) < 2*c := by
  simp_rw [density_eq]
  apply iterate_decay (rest μ A) hs hc hr
  · simpa [rest, partialWeight] using hm
  · intro i
    rw [← he]
    exact block_step h hL i

end PathSpan

/- Raising the fractional chromatic number -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan
variable {r L q : ℕ} {V B : Type} [Inhabited V] [Nonempty (Fin r)]
    [Nonempty B] {H : SimpleGraph V} {s δ : ℝ}
    [ordP : LinearOrder (Board r L)]

omit [Nonempty (Fin r)] in
theorem upper_terminal {Ω E I : Type} [Fintype Ω] [Fintype I]
    (link : (Board r L → V) → E → Board r L → Prop)
    {μ : Ω → ℝ} {A : Ω → Tree (Board r L) V E → Prop}
    (hn : ∀ w, 0 ≤ μ w) (hi : Independent (branch H link) A)
    (f : Board r L → V) (e : E) (p : I → Board r L)
    (h : ∀ i, link f e (p i)) :
    visit μ A (.inr (f,e)) ≤ ∑ w, μ w *
      (if ∀ i, ¬traceEvent A f w (p i) then 1 else 0) := by
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hn w)
  by_cases ha : A w (.inr (f,e))
  · have he : ∀ i, ¬traceEvent A f w (p i) := fun i hx =>
      hi w (core f (p i)) (.inr (f,e)) ⟨rfl,rfl,h i⟩ hx ha
    simp [bit,ha,he]
  · simp only [bit, if_neg ha]
    split <;> norm_num

theorem raise_bound [Fintype B] (hL : 0 < L)
    (ord : ∀ p t : Board r L, p.1 < t.1 → @LT.lt _ ordP.toLT p t)
    (low : Scarce H s) (hs : 1 ≤ s) (hd : 0 < δ) (he : (s + 1/64)*δ = 1)
    (hr : 1 < (r:ℝ) * (δ/64/s))
    {T : Finset (Test (Fin r) B L)}
    (hT : surplus scope (Fintype.card (Fin r)) q T) (h : Accurate T δ)
    (lab : V → B) :
    Scarce (branch H ((asSchedule hT h hd).matchLink lab)) (s + 1/64) := by
  let D := asSchedule hT h hd
  let _ : Inhabited (Fin r) := Classical.inhabited_of_nonempty inferInstance
  let _ : Inhabited (Fin L) := ⟨⟨0,hL⟩⟩
  let _ : Inhabited (Tree (Board r L) V T) := ⟨.inl (default,default)⟩
  apply normalized (by linarith) he
  intro Ω inst μ A hn hm hi ha
  obtain ⟨f,hf⟩ := choose_thin hL ord low (by linarith) (D.matchLink lab) A hn hm hi ha
  have hu := small_end hL hf hm hs (c := δ/64) (by positivity) (by linarith) hr
  rw [show 2*(δ/64) = δ/32 by ring] at hu
  obtain ⟨t,ht,ht',hd'⟩ := h Ω μ (blankMask (traceEvent A f))
    (fun p => lab (f p)) hn hm hu
  let e : T := ⟨t,ht⟩
  have hl : ∀ i : Fin r, D.matchLink lab f e (i,t.1 i) :=
    fun _ => ⟨fun j => (congrFun ht' j).symm, rfl⟩
  have hh := upper_terminal (D.matchLink lab) hn hi f e _ hl
  apply hd'.not_ge
  refine le_trans (ha (.inr (f,e))) (le_trans hh ?_)
  exact le_of_eq (sum_congr rfl fun w _ => by simp [survives,blankMask])

def FractionalStage (s : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B), ∀ p q : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : Inhabited V) (H : SimpleGraph V)
      (lab : V → B), Scarce H s ∧ Flexible H lab p q

theorem start_fractional : FractionalStage 1 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ =>
    ⟨Unit, inferInstance, inferInstance, ⊥, fun _ => (), ?_, ?_⟩⟩
  · intro Ω inst μ A hn hi
    exact ⟨(),by rw [one_mul];exact mass_upper μ hn A ()⟩
  · intro X Y _ _ _
    exact ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ _, fun _ _ _ _ he => False.elim he,
      fun _ _ _ => ⟨Nat.zero_lt_succ _,fun _ => Nat.zero_lt_succ _⟩⟩

theorem step_fractional (h : FractionalStage s) (hs : 1 ≤ s) :
    FractionalStage (s + 1/64) := by
  obtain ⟨B,hB,hne,ih⟩ := h
  have hpos : 0 < s := by linarith
  let δ := (s+1/64)⁻¹
  have hd : 0 < δ := by dsimp [δ];positivity
  have he : (s+1/64)*δ = 1 := mul_inv_cancel₀ (by positivity)
  have hu : δ ≤ 1 := by nlinarith
  have hp : 0 < δ/64/s := by positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (1/(δ/64/s))
  have hr' : 1 < (r:ℝ)*(δ/64/s) := (div_lt_iff₀ hp).mp hr
  have h0 : 0 < r := by exact_mod_cast lt_trans (one_div_pos.mpr hp) hr
  let _ : Nonempty (Fin r) := ⟨⟨0,h0⟩⟩
  refine ⟨(Fin r × B) ⊕ Unit, inferInstance, inferInstance, ?_⟩
  intro p q
  obtain ⟨L,hL,T,hT,ht⟩ := sample_schedule (Fin r) B hd hu q
  let D := asSchedule hT ht hd
  let ordP : LinearOrder (Board r L) :=
    LinearOrder.lift' (fun x : Board r L => toLex x) toLex.injective
  have ord : ∀ p t : Board r L, p.1 < t.1 → @LT.lt _ ordP.toLT p t :=
    fun p t h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  let d := Schedule.price (Board r L) p
  obtain ⟨V,hV,hI,H,lab,hl,hf⟩ := ih (p+d) (q+d)
  let p₀ : Board r L := (⟨0,h0⟩,⟨0,hL⟩)
  refine ⟨Tree (Board r L) V T, inferInstance, ⟨.inl ((p₀,default),default)⟩,
    branch H (D.matchLink lab), D.tag lab, ?_, ?_⟩
  · exact raise_bound hL ord hl hs hd he hr' hT ht lab
  · exact D.flex lab hf

theorem fractional_stage (n : ℕ) : FractionalStage (1+(n:ℝ)/64) := by
  induction n with
  | zero => simpa using start_fractional
  | succ n ih =>
    rw [Nat.cast_succ, show 1+((n:ℝ)+1)/64 = 1+(n:ℝ)/64+1/64 by ring]
    exact step_fractional ih (by simp; positivity)

end PathSpan

/- Numbering the vertices of a simple path -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {V W B : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem trace_path {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (f : V → W) (hf : Function.Injective f)
    (hom : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) :
    Trace H 2 (p.support.toFinset.image f) := by
  let X := p.support.toFinset.image f
  let g := fun i : ℕ => f (p.getVert i)
  let g' := fun i : Fin (p.length+1) => g i
  have hg : Function.Injective g' := by
    intro i j he
    exact Fin.ext (hp.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) (hf he))
  let r := fun x : W => (Function.invFun g' x).val
  have left (i : ℕ) (hi : i ≤ p.length) : r (g i) = i :=
    congrArg Fin.val (Function.leftInverse_invFun hg (⟨i,by omega⟩ : Fin (p.length+1)))
  have inside (i : ℕ) : g i ∈ X :=
    mem_image_of_mem f (List.mem_toFinset.mpr (p.getVert_mem_support i))
  have right (x : W) (hx : x ∈ X) : g (r x) = x ∧ r x ≤ p.length := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
    change g (r (g i)) = g i ∧ r (g i) ≤ _
    rw [left i hi]
    exact ⟨rfl,hi⟩
  refine ⟨r,{0,p.length},?_,?_,?_⟩
  · intro x hx y hy he
    exact (right _ hx).1.symm.trans ((congrArg g he).trans (right _ hy).1)
  · exact (card_insert_le _ _).trans (by simp)
  intro x hx h
  obtain ⟨hx',hx''⟩ := right x hx
  simp only [mem_insert, mem_singleton, not_or] at h
  refine ⟨⟨g (r x - 1),inside _,?_,by rw [left _ (by omega)]; omega⟩,
    g (r x + 1),inside _,?_,(left _ (by omega)).symm⟩
  · have hh : H.Adj (g (r x-1)) (g (r x-1+1)) :=
      hom _ _ (p.adj_getVert_succ (by omega))
    rw [show r x-1+1 = r x by omega,hx'] at hh
    exact hh.symm
  · have hh : H.Adj (g (r x)) (g (r x+1)) :=
      hom _ _ (p.adj_getVert_succ (by omega))
    rw [hx'] at hh
    exact hh
end PathSpan

/- The fractional lower bound and the path-union theorem -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

variable {V W B : Type} {G : SimpleGraph V} {H : SimpleGraph W} {s : ℝ} {p : ℕ}

/-- Every fractional coloring by independent sets costs at least s. -/
def FractionalLower (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ (C : Type) [Fintype C] (A : C → Set V) (μ : C → ℝ),
    (∀ c, G.IsIndepSet (A c)) → (∀ c, 0 ≤ μ c) →
    (∀ v : V, 1 ≤ ∑ c ∈ univ.filter (fun c => v ∈ A c), μ c) →
    s ≤ ∑ c, μ c

theorem fractional_lower (h : Scarce H s) (hs : 0 ≤ s)
    (e : V ≃ W) : FractionalLower (H.comap e) s := by
  intro C inst A μ hi hn hc
  let Z := fun c w => e.symm w ∈ A c
  have hz : Independent H Z := by
    intro c x y hxy hx hy
    have he : (H.comap e).Adj (e.symm x) (e.symm y) := by simpa using hxy
    exact hi c hx hy he.ne he
  obtain ⟨w,hw⟩ := h C μ Z hn hz
  have h1 : 1 ≤ visit μ Z w := by
    simpa [visit,Z,bit,sum_filter] using hc (e.symm w)
  exact le_trans (le_mul_of_one_le_right hs h1) hw

theorem chromatic_lower {N : ℕ} (h : FractionalLower G (N:ℝ)) :
    (N : ℕ∞) ≤ G.chromaticNumber := by
  rw [le_chromaticNumber_iff_coloring]
  intro m C
  have hI : ∀ j, G.IsIndepSet {v | C v = j} := by
    intro j v hv w hw _ he
    exact C.valid he (Eq.trans hv (Eq.symm hw))
  have h' := h (Fin m) (fun j => {v | C v = j}) (fun _ => 1) hI
    (fun _ => zero_le_one) (fun v => by simp;exact ⟨C v, by simp⟩)
  simp at h'
  exact_mod_cast h'

/-- The paths may intersect, including in long subpaths. The coloring
must respect all edges of the induced graph on their union. -/
def PathUnionBound (G : SimpleGraph V) (p k : ℕ) : Prop :=
  ∀ (m : ℕ), m ≤ p → ∀ (u v : Fin m → V) (P : ∀ i, G.Walk (u i) (v i)),
    (∀ i, (P i).IsPath) →
    (G.induce {x | ∃ i, x ∈ (P i).support}).Colorable k

theorem path_union [Nonempty B] {lab : W → B} (hf : Flexible H lab (p+2) 0)
    (e : V ≃ W) : PathUnionBound (H.comap e) p 6 := by
  intro m hm u v P hp
  let Y := fun i => (P i).support.toFinset.image e
  let X := univ.biUnion Y
  have hs : Several H (p+2) X := by
    refine ⟨Fin m,inferInstance,by simp; omega,Y,?_,?_⟩
    · intro i
      refine more_trace (trace_path (P i) (hp i) e e.injective ?_) (by omega)
      exact fun _ _ h => h
    · intro x hx
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
      exact ⟨i,h⟩
  obtain ⟨c,hc,hv,_⟩ := hf X ∅ hs (by simp) (Classical.arbitrary B)
  let S := {x | ∃ i, x ∈ (P i).support}
  have hX (x : S) : e x.val ∈ X := by
    obtain ⟨i,hi⟩ := x.property
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (List.mem_toFinset.mpr hi)⟩
  refine ⟨Coloring.mk (fun x : S => (⟨c (e x.val),hc _ (hX x)⟩ : Fin 6)) ?_⟩
  exact fun {a b} hab heq => hv _ (hX a) _ (hX b) hab (congrArg Fin.val heq)

/-- Arbitrarily high fractional chromatic number is compatible with a
six-color bound on the induced union of any prescribed number of paths. -/
theorem fractional_paths (N p : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), FractionalLower G (N:ℝ) ∧
      (N : ℕ∞) ≤ G.chromaticNumber ∧ PathUnionBound G p 6 := by
  obtain ⟨B,_,_,h⟩ := fractional_stage (64*N)
  obtain ⟨V,_,_,H,lab,hl,hf⟩ := h (p+2) 0
  let e := (Fintype.equivFin V).symm
  have hN : FractionalLower (H.comap e) (N:ℝ) := by
    intro C inst A μ hi hn hc
    refine le_trans ?_ (fractional_lower hl (by positivity) e C A μ hi hn hc)
    push_cast
    linarith
  exact ⟨Fintype.card V, H.comap e, hN, chromatic_lower hN, path_union hf e⟩

end PathSpan
