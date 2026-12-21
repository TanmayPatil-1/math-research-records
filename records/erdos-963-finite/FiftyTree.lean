import FiftyBase

namespace Balanced.Fifty
def sums : List Nat → Nat
  | [] => 1
  | x :: xs => sums xs ||| (sums xs <<< x)

def separate : List Nat → Bool
  | [] => true
  | x :: xs => (sums xs &&& (sums xs <<< x) == 0) && separate xs

def packed (xs : List Nat) (b : Nat) : Bool :=
  (Nat.beq xs.length 8 && decide xs.Nodup) &&
  ((xs.all fun x => Nat.ble x 46 && b.testBit x) &&
    separate (xs.map fun x => x + 200))

inductive Cut where
  | allow
  | hit (xs : List Nat)
  | fork (x : Nat) (keep drop : Cut)

def gate (x r n : Nat) : Bool :=
  Nat.ble x 46 && (r.testBit x && Nat.ble 1 n)

def cert : Cut → Nat → Nat → Nat → Bool
  | .allow, r, _, _ => options.contains r
  | .hit xs, r, b, n => packed xs (if n = 0 then r else b)
  | .fork x l t, r, b, n =>
    gate x r n &&
    (cert l r (b ||| (1 <<< x)) n &&
     cert t (r ^^^ (1 <<< x)) b (n-1))

def HasTree (r b n : Nat) : Prop := ∃ t, cert t r b n = true

theorem leaf (r b n : Nat) (t : Cut) (ht : cert t r b n = true) : HasTree r b n :=
  ⟨t, ht⟩

theorem glue (r b n x : Nat) (g : gate x r n = true)
    (l : HasTree r (b ||| (1 <<< x)) n) (t : HasTree (r ^^^ (1 <<< x)) b (n-1)) :
    HasTree r b n := by
  obtain ⟨L,l⟩ := l
  obtain ⟨T,t⟩ := t
  exact ⟨.fork x L T, by rw [cert, g, l, t]; rfl⟩
end Balanced.Fifty
