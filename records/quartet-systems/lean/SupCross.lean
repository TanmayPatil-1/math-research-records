import SupBranches

namespace Five.Universal
open Parity
variable {α β γ ι : Type}

/-!
# At most n t^4 crossed tests with supporting sets in t dimensions

The mixed evaluations are multiplied by four membership bits. This
avoids enumerating the 4^t pairs of subsets of a t-dimensional space.
The statement permits a triangular order of the tests.
-/
abbrev Lift (α ι : Type) := ι × ι × ι × ι × α

structure Frame (α ι : Type) where
  read : α → Row ι → Bool
  lin : ∀ x, Linear (read x)

structure Entry (F : Frame α ι) where
  query : Query α
  cuts : CutData α
  u : Row ι
  w : Row ι
  ubit : ∀ x, F.read x u = cuts.U x
  wbit : ∀ x, F.read x w = cuts.W x

variable {F : Frame α ι} {e f : Entry F} {E : List (Entry F)}

def Entry.vector (e : Entry F) : Row (Lift α ι) :=
  tensor e.u (tensor e.u (tensor e.w (tensor e.w e.cuts.active)))

def Entry.probe (e : Entry F) : Row (Lift α ι) → Bool :=
  product (F.read e.query.a) (product (F.read e.query.c)
    (product (F.read e.query.b) (product (F.read e.query.d)
      (distinguish e.query.a e.query.b))))

theorem Entry.linear (e : Entry F) : Linear e.probe :=
  product_linear (F.lin _) (product_linear (F.lin _) (product_linear (F.lin _)
    (product_linear (F.lin _) (distinguish_linear _ _))))

theorem Entry.value (o : e.query.off f.cuts) :
    e.probe f.vector = (f.cuts.U e.query.a && f.cuts.U e.query.c &&
      f.cuts.W e.query.b && f.cuts.W e.query.d && e.query.eval f.cuts.active) := by
  unfold probe vector
  rw [product_tensor (F.lin _) (product_linear (F.lin _) (product_linear (F.lin _)
      (product_linear (F.lin _) (distinguish_linear _ _)))),
    product_tensor (F.lin _) (product_linear (F.lin _)
      (product_linear (F.lin _) (distinguish_linear _ _))),
    product_tensor (F.lin _) (product_linear (F.lin _) (distinguish_linear _ _)),
    product_tensor (F.lin _) (distinguish_linear _ _),f.ubit,f.ubit,f.wbit,f.wbit]
  simp only [← Bool.and_assoc]
  exact Query.mask o

def Entry.good (e : Entry F) :=
  e.query.straddles e.cuts ∧ e.query.off e.cuts ∧ e.query.eval e.cuts.active = true

def Entry.quiet (e f : Entry F) :=
  e.query.off f.cuts ∧ e.query.eval f.cuts.active = false

theorem cross_triangular (g : ∀ e ∈ E, e.good) (h : E.Pairwise Entry.quiet) :
    Tri (E.map Entry.vector) := by
  induction E with
  | nil => exact .nil
  | cons e E ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    apply Tri.cons _ e.linear
    · obtain ⟨⟨i,j,k,l⟩,o,u⟩ := g e (.head _)
      rw [Entry.value o,i,j,k,l,u]; rfl
    · intro v m
      obtain ⟨f,r,rfl⟩ := List.mem_map.mp m
      obtain ⟨o,k⟩ := a f r
      rw [Entry.value o,k,Bool.and_false]
    exact ih (fun x m => g x (.tail _ m)) b

theorem crossed_bound {X : List α} {I : List ι} (all : ∀ x, x ∈ X) (base : ∀ i, i ∈ I)
    (g : ∀ e ∈ E, e.good) (h : E.Pairwise Entry.quiet) :
    E.length ≤ I.length^4 * X.length := by
  have j := full_rank
    (coord_all base (coord_all base (coord_all base (coord_all base all))))
    (cross_triangular g h)
  simp only [List.length_map,coord_size] at j
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using j

#print axioms Entry.linear
#print axioms Entry.value
#print axioms cross_triangular
#print axioms crossed_bound
end Five.Universal
