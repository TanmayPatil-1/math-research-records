import Init

/-!
Arithmetic at the end of the residue argument in Ranges.md. Each hypothesis
below is a local inequality on the four residue sizes. The interpretation of
these hypotheses as restrictions on dissociated sets is outside this file.
-/

namespace ResidueBounds
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def cost (u : Nat) : Nat :=
  if u ≤ 9 then 15 else if u = 10 then 9 else if u = 11 then 5 else if u = 12 then 3 else 0

theorem split21 (u v : Nat) (hu : 8 ≤ u ∧ u ≤ 13) (hv : 8 ≤ v ∧ v ≤ 13)
    (t : 21 ≤ u+v) : cost u + cost v ≤ 18 := by
  unfold cost
  repeat' first | omega | split

theorem split24 (u v : Nat) (hu : 8 ≤ u ∧ u ≤ 13) (hv : 8 ≤ v ∧ v ≤ 13)
    (t : 24 ≤ u+v) : cost u + cost v ≤ 10 := by
  unfold cost
  repeat' first | omega | split

def Six (a b c d : Nat) : Prop :=
  a ≤ 26 ∧ (14 ≤ a → c = 0 ∧ d ≤ 6) ∧ (19 ≤ a → d = 0) ∧
  (24 ≤ a → b ≤ 10) ∧
  (6 ≤ c → (10 ≤ a → b ≤ 9) ∧ (11 ≤ a → b ≤ 5) ∧
    (12 ≤ a → b ≤ 3) ∧ (13 ≤ a → b = 0))

def Seven (a b c d : Nat) : Prop :=
  a ≤ 52 ∧ (27 ≤ a → c ≤ 1 ∧ d ≤ 28) ∧ (40 ≤ a → d ≤ 12) ∧
  (23 ≤ c → 21 ≤ a → b ≤ 18)

private def Small (a b c : Nat) : Prop :=
  10 ≤ a → 6 ≤ c → a+b ≤ 19 ∧ (b ≤ 5 → a+b ≤ 16)

private theorem small {a b c d : Nat} (h : Six a b c d) : Small a b c := by
  intro x y
  have t := h.2.2.2.2 y
  have lim := h.2.1
  omega

private theorem large {a b c d : Nat} (h : Six a b c d) (j : Six b c d a)
    (t : 14 ≤ a) : a+b+c+d ≤ 38 := by
  have u := h.2.1 t
  have v := j.2.1
  have w := h.2.2.1
  have x := h.2.2.2.1
  have y := h.1
  omega

private theorem low_sum {a b c d : Nat} (u : a ≤ 13) (v : b ≤ 13)
    (w : c ≤ 13) (z : d ≤ 13) (ha : Small a b c) (hb : Small b c d)
    (hc : Small c d a) (hd : Small d a b) : a+b+c+d ≤ 38 := by
  unfold Small at *
  omega

theorem total_six (a b c d : Nat) (ha : Six a b c d) (hb : Six b c d a)
    (hc : Six c d a b) (hd : Six d a b c) : a+b+c+d ≤ 38 := by
  by_cases u : 14 ≤ a
  · exact large ha hb u
  by_cases v : 14 ≤ b
  · have f := large hb hc v
    omega
  by_cases w : 14 ≤ c
  · have f := large hc hd w
    omega
  by_cases z : 14 ≤ d
  · have f := large hd ha z
    omega
  exact low_sum (by omega) (by omega) (by omega) (by omega)
    (small ha) (small hb) (small hc) (small hd)

private theorem high {a b c d : Nat} (ha : Seven a b c d) (hb : Seven b c d a)
    (hd : Seven d a b c) (e : 27 ≤ a) : a+b+c+d ≤ 92 := by
  have i := ha.2.1 e
  have j := hb.2.1
  have k := hd.2.1
  have l := ha.2.2.1
  have t := ha.1
  have s := hb.1
  omega

theorem total_seven (a b c d : Nat) (ha : Seven a b c d) (hb : Seven b c d a)
    (hc : Seven c d a b) (hd : Seven d a b c) : a+b+c+d ≤ 92 := by
  by_cases u : 27 ≤ a
  · exact high ha hb hd u
  by_cases v : 27 ≤ b
  · have f := high hb hc ha v
    omega
  by_cases w : 27 ≤ c
  · have f := high hc hd hb w
    omega
  by_cases z : 27 ≤ d
  · have f := high hd ha hc z
    omega
  have i := ha.2.2.2
  have j := hb.2.2.2
  have k := hc.2.2.2
  have l := hd.2.2.2
  omega

#print axioms split21
#print axioms split24
#print axioms total_six
#print axioms total_seven
end ResidueBounds
