import Init

/-!
Four residue-class sizes for an odd set without a dissociated nine.
The hypotheses are derived in Forty.md. This file proves their
numerical consequences.
-/
namespace NinthCounts

def Restrictions (a _b c d : Nat) : Prop :=
  a ≤ 80 ∧ (41 ≤ a → c ≤ 8) ∧ (63 ≤ a → d ≤ 56) ∧ (73 ≤ a → c = 0)

private theorem high {a b c d : Nat} (ha : Restrictions a b c d)
    (hb : Restrictions b c d a) (hd : Restrictions d a b c) (t : 73 ≤ a) :
    a+b+c+d ≤ 160 := by
  have g := ha.1
  have h := ha.2.2.2 t
  have j := ha.2.2.1 (show 63 ≤ a by omega)
  have u := hb.2.2.1
  have v := hb.2.1
  have w := hd.2.1
  omega

theorem total (a b c d : Nat) (ha : Restrictions a b c d)
    (hb : Restrictions b c d a) (hc : Restrictions c d a b)
    (hd : Restrictions d a b c) : a+b+c+d ≤ 160 := by
  by_cases u : 73 ≤ a
  · exact high ha hb hd u
  by_cases v : 73 ≤ b
  · have := high hb hc ha v
    omega
  by_cases w : 73 ≤ c
  · have := high hc hd hb w
    omega
  by_cases z : 73 ≤ d
  · have := high hd ha hc z
    omega
  have e := ha.2.1
  have f := hb.2.1
  have g := hc.2.1
  have h := hd.2.1
  omega

theorem threshold (evens odds a b c d : Nat) (p : evens ≤ 127)
    (q : odds = a+b+c+d) (ha : Restrictions a b c d)
    (hb : Restrictions b c d a) (hc : Restrictions c d a b)
    (hd : Restrictions d a b c) : evens+odds < 288 := by
  have := total a b c d ha hb hc hd
  omega

#print axioms total
#print axioms threshold
end NinthCounts
