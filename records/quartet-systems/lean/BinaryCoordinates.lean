import Std

/-!
# A dimension count for binary coordinates, without linear algebra imports

The list of tests may be triangular. Each probe is additive for XOR, sees
its row, and vanishes on the subsequent rows. No choices of row ordering or
coordinates are needed in the numerical bound.
-/

namespace Five.Parity

variable {α : Type}

abbrev Row (α : Type) := α → Bool
def add (x y : Row α) : Row α := fun a => x a ^^ y a
def nullRow : Row α := fun _ => false

def Linear (p : Row α → Bool) : Prop :=
  ∀ x y : Row α, p (add x y) = (p x ^^ p y)

theorem Linear.zero {p : Row α → Bool} (h : Linear p) : p nullRow = false := by
  have eq : add (nullRow : Row α) nullRow = nullRow := rfl
  have hh := h nullRow nullRow
  rw [eq] at hh
  simpa using hh

inductive Tri : List (Row α) → Prop
  | nil : Tri []
  | cons {v : Row α} {L : List (Row α)} (p : Row α → Bool)
      (lin : Linear p) (yes : p v = true) (no : ∀ w ∈ L, p w = false)
      (tail : Tri L) : Tri (v :: L)

def sums : List (Row α) → List (Row α)
  | [] => [nullRow]
  | v :: vs =>
    let S := sums vs
    S ++ S.map (add v)

theorem sums_length (L : List (Row α)) : (sums L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    simp only [sums, List.length_append, List.length_map, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_two]

theorem closed_sums {P : Row α → Prop} (hz : P nullRow)
    (hs : ∀ u v, P u → P v → P (add u v)) {L : List (Row α)}
    (hp : ∀ u ∈ L, P u) : ∀ u ∈ sums L, P u := by
  induction L with
  | nil =>
    intro u h
    have eq := List.mem_singleton.mp h
    exact eq ▸ hz
  | cons v vs ih =>
    have h := ih fun u m => hp u (.tail _ m)
    intro u m
    rcases List.mem_append.mp m with old | new
    · exact h u old
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp new
    exact hs v w (hp v (.head _)) (h w hw)

theorem Tri.free {L : List (Row α)} (h : Tri L) : (sums L).Nodup := by
  induction h with
  | nil => simp [sums]
  | @cons v L probe lin yes no rest ih =>
    have zero : ∀ w ∈ sums L, probe w = false :=
      closed_sums (P := fun w => probe w = false) lin.zero
        (by intro x y a b; rw [lin x y,a,b]; rfl) no
    apply List.pairwise_append.mpr
    refine ⟨ih, List.pairwise_map.mpr (List.Pairwise.imp ?_ ih), ?_⟩
    · intro u w neq eq
      apply neq
      funext a
      exact Bool.xor_right_inj.mp (congrFun eq a)
    · intro u m w n eq
      obtain ⟨z,k,rfl⟩ := List.mem_map.mp n
      have ht := congrArg probe eq
      rw [zero u m,lin v z,yes,zero z k] at ht
      contradiction

def Separate (C : List α) (u v : Row α) : Prop :=
  ∃ x ∈ C, u x ≠ v x

theorem split_length {β : Type} (S : List β) (f : β → Bool) :
    (S.filter f).length + (S.filter fun x => !(f x)).length = S.length := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega

theorem count (C : List α) (S : List (Row α)) (h : S.Pairwise (Separate C)) :
    S.length ≤ 2 ^ C.length := by
  induction C generalizing S with
  | nil =>
    cases S with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      have e : xs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y m
        obtain ⟨a,ha,_⟩ := (List.pairwise_cons.mp h).1 y m
        exact List.not_mem_nil ha
      rw [e]
      exact Nat.le_refl 1
  | cons x xs ih =>
    have aux (f : Row α → Bool) (v : Bool) (hv : ∀ u, f u = true → u x = v) :
        (S.filter f).length ≤ 2 ^ xs.length := by
      apply ih
      apply List.Pairwise.imp_of_mem _ (h.filter f)
      intro u w a b sep
      obtain ⟨y,m,ne⟩ := sep
      rcases List.mem_cons.mp m with e | t
      · subst y
        exact False.elim (ne ((hv u (List.mem_filter.mp a).2).trans
          (hv w (List.mem_filter.mp b).2).symm))
      · exact ⟨y,t,ne⟩
    have a := aux (fun u => u x) true (fun _ t => t)
    have b := aux (fun u => !(u x)) false (by intro u e; simpa using e)
    rw [← split_length S (fun u => u x),List.length_cons,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add a b

theorem rank {L : List (Row α)} (tri : Tri L) (C : List α)
    (cover : ∀ u ∈ sums L, ∀ v ∈ sums L, u ≠ v → Separate C u v) :
    L.length ≤ C.length := by
  have h := count C (sums L)
    (List.Pairwise.imp_of_mem (fun a b e => cover _ a _ b e) tri.free)
  rw [sums_length] at h
  exact Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h
    (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)

#print axioms sums_length
#print axioms Tri.free
#print axioms count
#print axioms rank
end Five.Parity
