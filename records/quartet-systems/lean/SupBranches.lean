import SupProduct

namespace Five.Universal
open Parity
variable {α β γ ι : Type}

/-!
# Four branches of a failed test

Take complementary pairs of branches in each of two disjoint parts
U and W. In a crossing test ab|cd the a,c entries are in U, the b,d
entries in W. On that support the evaluation on the active edge
becomes a single linear difference.
-/
structure Query (α : Type) where
  a : α
  b : α
  c : α
  d : α

def Query.eval (q : Query α) (S : Row α) :=
  (S q.a ^^ S q.b) && (S q.c ^^ S q.d)

structure CutData (α : Type) where
  U : Row α
  W : Row α
  A : Row α
  B : Row α
  dis : ∀ x, U x = true → W x = false
  left : ∀ x, U x = false → A x = false
  right : ∀ x, W x = false → B x = false

def CutData.active (p : CutData α) : Row α := add p.A p.B

def Query.straddles (q : Query α) (p : CutData α) : Prop :=
  p.U q.a = true ∧ p.U q.c = true ∧ p.W q.b = true ∧ p.W q.d = true

def Query.off (q : Query α) (p : CutData α) : Prop :=
  q.eval p.A = false ∧ q.eval (add p.U p.A) = false ∧
  q.eval p.B = false ∧ q.eval (add p.W p.B) = false

variable {p : CutData α} {q : Query α}

theorem CutData.back (p : CutData α) (x : α) (s : p.W x = true) : p.U x = false := by
  cases h : p.U x with
  | false => rfl
  | true => rw [p.dis x h] at s;contradiction

theorem Query.linear_on (h : q.straddles p) (r : q.off p) :
    q.eval p.active = distinguish q.a q.b p.active := by
  obtain ⟨a,c,b,d⟩ := h
  have eb := p.back _ b
  have ed := p.back _ d
  have ea := p.dis _ a
  have ec := p.dis _ c
  obtain ⟨u,v,i,j⟩ := r
  simp only [eval,CutData.active,distinguish,add,p.left _ eb,p.left _ ed,p.right _ ea,
    p.right _ ec,a,b,c,d,ea,eb,ec,ed,Bool.xor_false,Bool.false_xor] at *
  cases h₁ : p.A q.a <;> cases h₂ : p.A q.c <;> cases h₃ : p.B q.b <;> cases h₄ : p.B q.d <;>
    simp [h₁,h₂,h₃,h₄] at *

theorem Query.mask (o : q.off p) :
    (p.U q.a && p.U q.c && p.W q.b && p.W q.d && distinguish q.a q.b p.active) =
    (p.U q.a && p.U q.c && p.W q.b && p.W q.d && q.eval p.active) := by
  by_cases s : q.straddles p
  · rw [q.linear_on s o]
  have z : (p.U q.a && p.U q.c && p.W q.b && p.W q.d) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true] at h
    exact s ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  rw [z];rfl

#print axioms CutData.back
#print axioms Query.linear_on
#print axioms Query.mask
end Five.Universal
