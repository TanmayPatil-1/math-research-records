/-
  Resource certificates for directed networks. Lean 4, core only.

  A nonzero label identifies one device, which may occur on many links.
  A zero label marks an unconditionally present link. No connectivity
  between incident nodes is implied by having the same device label.
-/
namespace Atlas

structure Link where
  src : Nat
  dst : Nat
  device : Nat

/-- Balanced lookup on explicit directed links, taking low bits first. -/
inductive Graph where
  | edge (e : Link)
  | pair (l r : Graph)

def Graph.get : Graph → Nat → Link
  | .edge e, _ => e
  | .pair l r, i => if i % 2 == 0 then l.get (i/2) else r.get (i/2)

def Graph.all (p : Link → Bool) : Graph → Bool
  | .edge e => p e
  | .pair a b => a.all p && b.all p

theorem Graph.check {g : Graph} {p : Link → Bool} (h : g.all p = true)
    (i : Nat) : p (g.get i) = true := by
  induction g generalizing i with
  | edge e => exact h
  | pair a b ha hb =>
    simp only [Graph.all, Bool.and_eq_true] at h
    rw [Graph.get]
    split
    · exact ha h.1 _
    · exact hb h.2 _

abbrev Closures := Nat → Bool

def permits (off : Closures) (e : Link) : Bool :=
  e.device == 0 || !off e.device
end Atlas
