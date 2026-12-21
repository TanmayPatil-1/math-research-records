import Init

/-! All binary supports for the finite classification and the executable lower check. -/
namespace Balanced.Fifty

def options : List Nat :=
  [1099511627775,
   3848290697211,
   4947802324991,
   5428838662143,
   6047313952765,
   6597067669501,
   6597069766645,
   6871947673599,
   7112465842175,
   7146825580539,
   7696579297275,
   7696581394419,
   8796093022067,
   8796093022137,
   8796093022179,
   8796093022193,
   11544872091643,
   12094627905467,
   12506944765947,
   12644379525115,
   12644383719405,
   13194135338939,
   14293649063931,
   14293651161075,
   15255721738237,
   15255723835381,
   15393156497403,
   15393158594547,
   15393160691693,
   15393162788781,
   15393162788837,
   23089742086139,
   23089744183283,
   25013887434747,
   25013889531891,
   25288759050227,
   25288765341659,
   25288767438747,
   25288767438803,
   28037546508269,
   28587296030715,
   28587298127859,
   28587300225005,
   28587302322093,
   28587302322149,
   28862180229115,
   29137058136027,
   29961687662587,
   29961691856877,
   30236561375213,
   30236565569499,
   30236569763787,
   30511443476411,
   30786310897659,
   30786312994803,
   30786317189037,
   30786317189093,
   30786321383323,
   30786325577611,
   43430709297081,
   46179484172275,
   46179488366509,
   46179488366565,
   50027774869491,
   50027779063725,
   50027779063781,
   54975577194483,
   54975581388771,
   57174592061427,
   57174596255661,
   57174596255715,
   57174596255717,
   57174600449947,
   57174604644235,
   57724360458227,
   59785944760283,
   59923375325171,
   59923383709659,
   59923383713691,
   60464549592987,
   60473139527323,
   92358968344549]

-- An eight-set is moved until its maximum is 246. Its original maximum
-- must have been between 40 and 46, so there are seven possible shifts.
def clear (v : Nat) : Bool :=
  options.all fun m =>
    (List.range 7).all fun j => !(Nat.beq (Nat.land v (Nat.shiftLeft m (200+j))) v)

def advance (p x : Nat) : Nat :=
  Nat.lor (Nat.lor p (Nat.shiftLeft p x)) (Nat.shiftRight p x)

def removeKnown (c p : Nat) : Nat :=
  Nat.xor c (Nat.land c (Nat.shiftRight p 1024))

def tailBits (c : Nat) : Nat := Nat.xor c (Nat.shiftLeft 1 c.log2)
def mark (v x : Nat) : Nat := Nat.lor v (Nat.shiftLeft 1 x)

def audit (f k c p v : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun l t _ s => bif Nat.ble 1 l then Nat.beq t 0 else clear s)
    (fun _ go l t u s =>
      bif Nat.ble 1 l then
        Nat.beq t 0 ||
        (go l (tailBits t) u s &&
         go (Nat.sub l 1) (removeKnown (tailBits t) (advance u t.log2))
           (advance u t.log2) (mark s t.log2))
      else clear s)
    f k c p v

theorem done (f c p v : Nat) : audit f 0 c p v = clear v := by
  cases f <;> rfl

theorem expand (f k c p v : Nat) :
    audit (f+1) (k+1) c p v =
    (Nat.beq c 0 || (audit f (k+1) (tailBits c) p v &&
       audit f k (removeKnown (tailBits c) (advance p c.log2)) (advance p c.log2)
         (mark v c.log2))) := by
  change (bif Nat.ble 1 (k+1) then (Nat.beq c 0 ||
      (audit f (k+1) (tailBits c) p v &&
       audit f ((k+1).sub 1) (removeKnown (tailBits c) (advance p c.log2))
         (advance p c.log2) (mark v c.log2))) else clear v) = _
  have b : Nat.ble 1 (k+1) = true := Nat.ble_eq.mpr (Nat.succ_pos k)
  rw [b]
  rfl

theorem branch (f k c p v : Nat)
    (l : audit f (k+1) (tailBits c) p v = true)
    (r : audit f k (removeKnown (tailBits c) (advance p c.log2))
       (advance p c.log2) (mark v c.log2) = true) :
    audit (f+1) (k+1) c p v = true := by
  rw [expand, l, r, Bool.and_self, Bool.or_true]

end Balanced.Fifty
