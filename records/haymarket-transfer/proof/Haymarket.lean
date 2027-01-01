import Snapshot
/-!
A speed-independent bound in a specific directed station graph.
Charge each ride its published traversal seconds and everything else zero.
Device 905 is the only difference between the two scenarios.
-/
open Atlas
namespace Haymarket

inductive Journey (g : Graph) (charge : Nat → Nat) (off : Closures) :
    Nat → Nat → Nat → Prop where
  | stay (u) : Journey g charge off u u 0
  | step (i : Nat) {v t : Nat} : permits off (g.get i) = true →
      Journey g charge off (g.get i).dst v t →
      Journey g charge off (g.get i).src v (charge (g.get i).device + t)

/-- A certificate may bound the gradient in both directions even though
    the permitted walk has to follow the actual edge directions. -/
def gradual (off : Closures) (charge potential : Nat → Nat) (e : Link) : Bool :=
  !(permits off e) ||
  (decide (potential e.src ≤ potential e.dst + charge e.device) &&
   decide (potential e.dst ≤ potential e.src + charge e.device))

theorem telescope {g : Graph} {off : Closures} {charge p : Nat → Nat}
    {u v t : Nat} (cert : g.all (gradual off charge p) = true)
    (w : Journey g charge off u v t) :
    p u ≤ p v + t ∧ p v ≤ p u + t := by
  induction w with
  | stay => simp
  | step i avail _ ih =>
    have h := Graph.check cert i
    simp only [gradual, avail, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h
    omega

/-- A witness consumes its prescribed cost exactly, without truncation. -/
def followsAt (g : Graph) (charge : Nat → Nat) (off : Closures)
    (v : Nat) : List Nat → Nat → Nat → Bool
  | [], u, t => u == v && t == 0
  | i :: tail, u, t =>
    let e := g.get i
    u == e.src && permits off e && decide (charge e.device ≤ t) &&
      followsAt g charge off v tail e.dst (t - charge e.device)

theorem realizes {g : Graph} {off : Closures} {charge : Nat → Nat}
    {u v t : Nat} {seq : List Nat}
    (ok : followsAt g charge off v seq u t = true) : Journey g charge off u v t := by
  induction seq generalizing u t with
  | nil =>
    simp only [followsAt, Bool.and_eq_true, beq_iff_eq] at ok
    rw [ok.1,ok.2]
    exact .stay _
  | cons i rest ih =>
    simp only [followsAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have h := Journey.step i ok.1.1.2 (ih ok.2)
    rw [Nat.add_sub_of_le ok.1.2] at h
    rw [ok.1.1.1]
    exact h

/-- Closing additional devices never creates a cheaper journey. -/
theorem relax {g : Graph} {charge : Nat → Nat} {off fewer : Closures} {u v t : Nat}
    (h : ∀ k, fewer k = true → off k = true) (w : Journey g charge off u v t) :
    Journey g charge fewer u v t := by
  induction w with
  | stay => exact .stay _
  | step i avail _ ih =>
    refine .step i ?_ ih
    unfold permits at *
    cases eq : fewer (g.get i).device with
    | false => simp
    | true => simpa [h _ eq] using avail

-- Encodings match the projected Haymarket graph in source/haymarket.json.
abbrev net := TransferSnapshot.Module32.g32
def secs (k : Nat) : Nat :=
  if k == 0 then 0 else if k == 908 then 40 else if k == 906 then 50 else 60
def outage (closed : Bool) : Closures := fun k => closed && k == 905

def priceTag (closed : Bool) (j : Nat) : Nat :=
  let data := if closed then
    [0,120,230,230,270,60,230,60,120,120,60,0,180,0,230,180,180,120,
     230,230,230,230,180,230,60,60,120,0,120,0,60,120,120,120,120,120,
     60,120,60,120,230,180,180,0,180,120]
  else
    [0,120,110,110,150,60,110,60,120,120,60,0,60,0,110,60,60,120,
     110,110,110,110,60,110,60,60,120,0,120,0,60,120,120,120,120,120,
     60,120,60,120,110,60,60,0,60,120]
  data[j]?.getD 0

set_option maxHeartbeats 8000000
theorem gradient (closed : Bool) :
    net.all (gradual (outage closed) secs (priceTag closed)) = true := by
  cases closed <;> decide +kernel

def Best (closed : Bool) (u v t : Nat) : Prop :=
  Journey net secs (outage closed) u v t ∧
  ∀ (off : Closures), (∀ k, outage closed k = true → off k = true) →
    ∀ n, Journey net secs off u v n → t ≤ n

theorem squeeze {closed : Bool} {u v t : Nat} (seq : List Nat)
    (ok : followsAt net secs (outage closed) v seq u t = true)
    (gap : t + priceTag closed u = priceTag closed v ∨
           t + priceTag closed v = priceTag closed u) : Best closed u v t := by
  refine ⟨realizes ok, ?_⟩
  intro off h n w
  have hl := telescope (gradient closed) (relax h w)
  omega

/-- Vertex 0 is Orange Line 70024, vertices 2 and 3 are 70203 and 70204. -/
def BothDirections (closed : Bool) (t : Nat) : Prop :=
  Best closed 0 2 t ∧ Best closed 0 3 t ∧ Best closed 2 0 t ∧ Best closed 3 0 t

theorem normal : BothDirections false 110 := by
  refine ⟨squeeze [67,84,102,120,135] ?_ ?_, squeeze [67,84,102,120,127] ?_ ?_,
          squeeze [131,121,107,85,72] ?_ ?_, squeeze [123,121,107,85,72] ?_ ?_⟩
  all_goals decide +kernel

theorem detour : BothDirections true 230 := by
  refine ⟨squeeze [64,15,10,7,16,79,77,86,116,120,135] ?_ ?_,
          squeeze [64,15,10,7,16,79,77,86,116,120,127] ?_ ?_,
          squeeze [131,121,119,87,82,74,17,12,5,14,69] ?_ ?_,
          squeeze [123,121,119,87,82,74,17,12,5,14,69] ?_ ?_⟩
  all_goals decide +kernel

#print axioms normal
#print axioms detour
end Haymarket

