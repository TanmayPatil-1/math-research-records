module
public import RestartBlock
@[expose] public section

namespace Wave781.RestartWide

/-- 36-bit row budgets, least significant first. -/
def budget (F s : Nat) : Nat := Nat.shiftRight F (36*s) % 68719476736

/-- Each 12-bit action is zero (ordinary) or the index of a fixed restart.
A restart must invoke a strictly later, nonterminal row. -/
def rowOK (n F s : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, P, _ => Nat.ble P (budget F s)
  | r+1, t, d, P, w =>
    if w%4096 = 0 then
      rowOK n F s r (t+1) (d+2*t+1) (P+(3*d+3*t+1)) (w/4096)
    else
      let j := w%4096
      let Q := P + (3*d+3*j+0)
      (Nat.ble (s+1) j && Nat.ble (j+1) n &&
       Nat.ble (Q + budget F j) (budget F s)) &&
      rowOK n F s r (t+1) (d+2*j+0) Q (w/4096)

def certOK (n F : Nat) : Nat → List Nat → Bool
  | s, [] => Nat.beq s n
  | s, w::ws => (Nat.ble (s+1) n && rowOK n F s (n-s) s 0 0 w) &&
                 certOK n F (s+1) ws

def Finish (c : Nat → Bool) (n m p b : Nat) : Prop :=
  ∃ q G, Reach c (n*m) q G ∧ 6*q ≤ 6*p + b*(m+1)^3

theorem rowSound {c : Nat → Bool} {n m F s : Nat} (hm : 1 ≤ m)
    (later : ∀ j, s < j → j < n → ∀ x, Reach c (j*m) x 1 → Finish c n m x (budget F j))
    {r t d P w p x D : Nat}
    (check : rowOK n F s r t d P w = true) (ht : t+r=n)
    (hr : Reach c (t*m) x D) (hd : 2*D ≤ 2+d*m^2)
    (hp : 6*x ≤ 6*p+P*(m+1)^3) : Finish c n m p (budget F s) := by
  induction r generalizing t d P w x D with
  | zero =>
    simp only [rowOK, Nat.ble_eq] at check
    rw [Nat.add_zero] at ht
    rw [ht] at hr
    exact ⟨x, D, hr, Nat.le_trans hp (Nat.add_le_add_left (Nat.mul_le_mul_right _ check) _)⟩
  | succ r ih =>
    simp only [rowOK] at check
    split at check
    · obtain ⟨y,hy,hs⟩ := hr.restartBlock (a:=t) (e:=1) hm hd (.inl ⟨rfl,rfl⟩)
      rcases hs with ⟨G,hg,hD⟩ | ⟨hb,_⟩
      · exact ih check (by omega) hg hD (by rw [Nat.add_mul]; omega)
      · contradiction
    · simp only [Bool.and_eq_true,Nat.ble_eq] at check
      obtain ⟨⟨⟨hj,hjn⟩,hb⟩,hc⟩ := check
      obtain ⟨y,hy,hs⟩ := hr.restartBlock (a:=w%4096) (e:=0) hm hd (.inr ⟨by omega,rfl⟩)
      have hy' : 6*y ≤ 6*p + (P+(3*d+3*(w%4096)+0))*(m+1)^3 := by
        rw [Nat.add_mul]; omega
      rcases hs with ⟨G,hg,hD⟩ | ⟨_,hjg⟩
      · exact ih hc (by omega) hg hD hy'
      · obtain ⟨z,G,hz,hb'⟩ := later _ hj hjn y hjg
        have he := Nat.mul_le_mul_right ((m+1)^3) hb
        rw [Nat.add_mul] at he
        exact ⟨z,G,hz,by omega⟩

theorem certSound {c : Nat → Bool} {n m F s : Nat} {ws : List Nat} (hm : 1 ≤ m)
    (check : certOK n F s ws = true) :
    ∀ j, s ≤ j → j < n → ∀ x, Reach c (j*m) x 1 → Finish c n m x (budget F j) := by
  induction ws generalizing s with
  | nil =>
    simp only [certOK, Nat.beq_eq] at check
    intro j h1 h2
    omega
  | cons w ws ih =>
    simp only [certOK, Bool.and_eq_true,Nat.ble_eq] at check
    obtain ⟨⟨hs,hr⟩,ht⟩ := check
    intro j hj hjn x hx
    by_cases h : j=s
    · subst j
      exact rowSound hm (ih ht) hr (by omega) hx (by simp) (by simp)
    · exact ih ht j (by omega) hjn x hx

theorem certificate {n m F : Nat} {ws : List Nat} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (check : certOK n F 0 ws = true) (c : Nat → Bool) :
    ∃ q G, Reach c (n*m) q G ∧ 6*q ≤ budget F 0 * (m+1)^3 := by
  have h := certSound (c:=c) hm check 0 (Nat.le_refl _) hn 0
    (by simpa using reach_start c)
  simpa [Finish] using h

end Wave781.RestartWide
#print axioms Wave781.RestartWide.certificate
