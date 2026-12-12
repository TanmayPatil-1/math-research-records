module
public import Wave781.Forced
@[expose] public section

namespace Wave781

/-- Soundness of one row action for a restart certificate.
Ordinary action (a,e)=(t,1); fixed action (a,e)=(j,0) for j>0.
The endpoint budget is common to both branches, not charged twice. -/
theorem Reach.restartBlock {c : Nat → Bool} {t m p D d a e : Nat}
    (hr : Reach c (t*m) p D) (hm : 1 ≤ m) (hd : 2*D ≤ 2 + d*m^2)
    (act : (a=t ∧ e=1) ∨ (1 ≤ a ∧ e=0)) :
    ∃ q, 6*q ≤ 6*p + (3*d + 3*a + e)*(m+1)^3 ∧
      ((∃ G, Reach c ((t+1)*m) q G ∧ 2*G ≤ 2 + (d + 2*a + e)*m^2) ∨
       (e=0 ∧ Reach c (a*m) q 1)) := by
  have hmul := Nat.mul_le_mul_left m hd
  have ht : t*m+m = (t+1)*m := by rw [Nat.add_mul, Nat.one_mul]
  rcases act with ⟨rfl,rfl⟩ | ⟨ha,rfl⟩
  · have ho := Reach.ords m _ _ _ hr
    rw [ht] at ho
    refine ⟨_, ?_, Or.inl ⟨_, ho, ?_⟩⟩
    · have hp := ordP_closed m (a*m) p D
      obtain ⟨u,rfl⟩ : ∃ u, m=u+1 := ⟨m-1, by omega⟩
      grind
    · have hg := ordD_closed m (a*m) D
      grind
  · have ham := Nat.mul_le_mul ha hm
    have hA : a*m-1+1 = a*m := by omega
    have hf := Reach.fixs (a*m-1) m _ _ _ hr
    rw [ht,hA] at hf
    refine ⟨fixP p D (a*m-1) m, ?_, ?_⟩
    · have hp := fixP_closed m p D (a*m-1)
      have hle := Nat.mul_le_mul_right (m+1) (Nat.mul_le_mul_right m (Nat.sub_le (a*m) 1))
      obtain ⟨v,rfl⟩ : ∃ v, a=v+1 := ⟨a-1, by omega⟩
      grind
    · rcases hf with hs | hx
      · refine Or.inl ⟨_, hs, ?_⟩
        have hle := Nat.mul_le_mul_left m (Nat.sub_le (a*m) 1)
        grind
      · exact Or.inr ⟨rfl,hx⟩
end Wave781

#check Wave781.Reach.restartBlock
#print axioms Wave781.Reach.restartBlock
