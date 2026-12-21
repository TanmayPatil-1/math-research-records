import Init

/-!
These are the final numerical implications of the two parity arguments.
The hypotheses are the local bounds on the four residue classes. The
mathematical proof deriving those hypotheses is separate from this file.
-/
namespace FourClasses
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def Six (a b c d : Nat) : Prop :=
  a ≤ 22 ∧ (14 ≤ a → c = 0 ∧ d ≤ 6) ∧ (15 ≤ a → d = 0 ∨ a+d ≤ 19) ∧
  (19 ≤ a → a+b ≤ 30) ∧ (11 ≤ a → b = 0 ∨ c = 0) ∧
  (9 ≤ a → 6 ≤ c → b ≤ 5) ∧ (8 ≤ a → 6 ≤ c → b ≠ 13)

def Seven (a b c d : Nat) : Prop :=
  a ≤ 44 ∧ (23 ≤ a → c ≤ 1 ∧ d ≤ 28) ∧ (27 ≤ a → a+d ≤ 46) ∧
  (19 ≤ a → 15 ≤ c → a+b ≤ 30)

private theorem high6 {a b c d : Nat} (h : Six a b c d) (j : Six b c d a)
    (e : 14 ≤ a) : a+b+c+d ≤ 33 := by
  have i := h.2.1 e
  have v := j.2.1
  have z := h.2.2.1
  have w := h.2.2.2.1
  omega

private def Small (a b c : Nat) : Prop :=
  (11 ≤ a → b = 0 ∨ c = 0) ∧ (9 ≤ a → 6 ≤ c → b ≤ 5) ∧
  (8 ≤ a → 6 ≤ c → b ≠ 13)

private theorem small {a b c d : Nat} (h : Six a b c d) : Small a b c :=
  h.2.2.2.2

private theorem low6 {a b c d : Nat} (w : a ≤ 13) (x : b ≤ 13)
    (y : c ≤ 13) (z : d ≤ 13) (ha : Small a b c) (hb : Small b c d)
    (hc : Small c d a) (hd : Small d a b) : a+b+c+d ≤ 33 := by
  unfold Small at *
  by_cases h : 11 ≤ a
  · omega
  by_cases j : 11 ≤ b
  · omega
  by_cases k : 11 ≤ c
  · omega
  by_cases l : 11 ≤ d
  · omega
  omega

theorem odd_six (a b c d : Nat) (ha : Six a b c d) (hb : Six b c d a)
    (hc : Six c d a b) (hd : Six d a b c) : a+b+c+d ≤ 33 := by
  by_cases u : 14 ≤ a
  · exact high6 ha hb u
  by_cases v : 14 ≤ b
  · have f := high6 hb hc v
    omega
  by_cases w : 14 ≤ c
  · have f := high6 hc hd w
    omega
  by_cases z : 14 ≤ d
  · have f := high6 hd ha z
    omega
  exact low6 (by omega) (by omega) (by omega) (by omega)
    (small ha) (small hb) (small hc) (small hd)

private theorem high7 {a b c d : Nat} (h : Seven a b c d) (j : Seven b c d a)
    (k : Seven d a b c) (e : 23 ≤ a) : a+b+c+d ≤ 72 := by
  have i := h.2.1 e
  have v := j.2.1
  have w := k.2.1
  have r := h.2.2.1
  have s := j.2.2.1
  have x := h.1
  have y := j.1
  omega

theorem odd_seven (a b c d : Nat) (ha : Seven a b c d) (hb : Seven b c d a)
    (hc : Seven c d a b) (hd : Seven d a b c) : a+b+c+d ≤ 72 := by
  by_cases u : 23 ≤ a
  · exact high7 ha hb hd u
  by_cases v : 23 ≤ b
  · have f := high7 hb hc ha v
    omega
  by_cases w : 23 ≤ c
  · have f := high7 hc hd hb w
    omega
  by_cases z : 23 ≤ d
  · have f := high7 hd ha hc z
    omega
  have i := ha.2.2.2
  have j := hb.2.2.2
  have k := hc.2.2.2
  have l := hd.2.2.2
  omega

#print axioms odd_six
#print axioms odd_seven
end FourClasses
