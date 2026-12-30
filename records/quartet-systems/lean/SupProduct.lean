import BinaryCoordinates

namespace Five.Universal
open Parity
variable {α β γ ι : Type}

/-!
# Products of binary tests

All dimensions in this file are represented by explicit lists of coordinates.
-/
variable {F : Row α → Bool} {G : Row β → Bool}

def tensor (x : Row α) (y : Row β) : Row (α × β) :=
  fun z => x z.1 && y z.2

def product (F : Row α → Bool) (G : Row β → Bool) (v : Row (α × β)) :=
  F fun i => G (fun j => v (i,j))

theorem product_linear (f : Linear F) (g : Linear G) : Linear (product F G) := by
  intro x y
  let row (v : Row (α × β)) : Row α := fun i => G (fun j => v (i,j))
  have e : row (add x y) = add (row x) (row y) := by
    funext i
    exact g (fun j => x (i,j)) (fun j => y (i,j))
  change F (row (add x y)) = _
  rw [e]
  exact f _ _

theorem product_tensor (f : Linear F) (g : Linear G) (x : Row α) (y : Row β) :
    product F G (tensor x y) = (F x && G y) := by
  have e : (fun i => G (fun j => tensor x y (i,j))) = fun i => x i && G y := by
    funext i
    cases t : x i with
    | false => simp only [tensor,t,Bool.false_and]; exact g.zero
    | true => simp only [tensor,t,Bool.true_and]
  unfold product
  rw [e]
  cases G y with
  | true => simp
  | false => simp;exact f.zero

def distinguish (a b : α) (x : Row α) := x a ^^ x b

theorem distinguish_linear (a b : α) : Linear (distinguish a b) := by
  intro x y
  simp only [distinguish,add]
  cases x a <;> cases x b <;> cases y a <;> cases y b <;> rfl

theorem full_rank {C : List α} {R : List (Row α)}
    (all : ∀ x, x ∈ C) (t : Tri R) : R.length ≤ C.length := by
  apply rank t
  intro u _ v _ ne
  apply Classical.byContradiction
  intro h
  apply ne
  funext a
  exact Classical.byContradiction fun e => h ⟨a,all _,e⟩

def coords (I : List α) (J : List β) : List (α × β) :=
  I.flatMap (fun x => J.map (fun y => (x,y)))

theorem coord_size (I : List α) (J : List β) :
    (coords I J).length = I.length*J.length := by
  induction I with
  | nil => simp [coords]
  | cons i I ih =>
    change ((J.map (fun y => (i,y))) ++ coords I J).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem coord_all {I : List α} {J : List β} (a : ∀ i, i ∈ I) (b : ∀ j, j ∈ J) :
    ∀ z, z ∈ coords I J := by
  rintro ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,a i,List.mem_map.mpr ⟨j,b j,rfl⟩⟩

#print axioms product_linear
#print axioms product_tensor
#print axioms distinguish_linear
#print axioms full_rank
#print axioms coord_size
#print axioms coord_all
end Five.Universal
