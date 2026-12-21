import Init

/-!
The Boolean search used to exclude a dissociated eight-set.
Only the parameter f controls the depth of recursion.
-/
namespace Eight

def next (p x : Nat) : Nat :=
  Nat.lor (Nat.lor p (Nat.shiftLeft p x)) (Nat.shiftRight p x)

def trim (c p : Nat) : Nat :=
  Nat.xor c (Nat.land c (Nat.shiftRight p 512))

def rest (c : Nat) : Nat := Nat.xor c (Nat.shiftLeft 1 c.log2)

def scan (f k c p : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun l t _ => Nat.ble 1 l && Nat.beq t 0)
    (fun _ go l t u =>
      Nat.ble 1 l &&
        (Nat.beq t 0 ||
        (go l (rest t) u &&
         go (Nat.sub l 1) (trim (rest t) (next u t.log2)) (next u t.log2))))
    f k c p

theorem unfold_step (f k c p : Nat) :
    scan (f+1) (k+1) c p =
    (Nat.beq c 0 || (scan f (k+1) (rest c) p &&
       scan f k (trim (rest c) (next p c.log2)) (next p c.log2))) := by
  change (Nat.ble 1 (k+1) && (Nat.beq c 0 ||
      (scan f (k+1) (rest c) p &&
       scan f ((k+1).sub 1) (trim (rest c) (next p c.log2)) (next p c.log2)))) = _
  have b : Nat.ble 1 (k+1) = true := Nat.ble_eq.mpr (Nat.succ_pos k)
  rw [b, Bool.true_and]
  rfl

theorem branch (f k c p : Nat)
    (l : scan f (k+1) (rest c) p = true)
    (r : scan f k (trim (rest c) (next p c.log2)) (next p c.log2) = true) :
    scan (f+1) (k+1) c p = true := by
  rw [unfold_step, l, r, Bool.and_self, Bool.or_true]

end Eight
