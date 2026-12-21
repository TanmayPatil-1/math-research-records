import FiftyTree
import Forty

/-!
# Classification of forty-point obstructions with minimum 0 in [0,46]

The list contains both orientations. A set is represented by its binary
mask and is an obstruction if no eight elements have distinct four-sums.
-/
namespace Balanced.Fifty
open Finset Function Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

def points (m : ℕ) : Finset ℤ :=
  (Icc 0 46).filter (fun z => m.testBit z.toNat = true)

def Avoids (A : Finset ℤ) : Prop :=
  ∀ D ⊆ A, D.card = 8 → ¬ Free D
private theorem interval_bounds (A : Finset ℤ) (h : A ⊆ Icc 200 246) :
    200 * (A.card : ℤ) ≤ (∑ z ∈ A, z) ∧ (∑ z ∈ A, z) ≤ 246 * (A.card : ℤ) := by
  have lo : (∑ _z ∈ A, (200 : ℤ)) ≤ ∑ z ∈ A, z :=
    sum_le_sum (fun z m => (mem_Icc.mp (h m)).1)
  have hi : (∑ z ∈ A, z) ≤ ∑ _z ∈ A, (246 : ℤ) :=
    sum_le_sum (fun z m => (mem_Icc.mp (h m)).2)
  simp only [sum_const, nsmul_eq_mul] at lo hi
  omega

private theorem ordinary {S : Finset ℤ} (h : S ⊆ Icc 200 246)
    (c : S.card = 8) (t : Free S) : AddDissociated (S : Set ℤ) := by
  intro P p Q q e
  change (∑ z ∈ P, z) = ∑ z ∈ Q, z at e
  change P ⊆ S at p
  change Q ⊆ S at q
  apply t P p Q q _ e
  have cp := card_le_card p
  have cq := card_le_card q
  have b := interval_bounds P (p.trans h)
  have d := interval_bounds Q (q.trans h)
  have x := interval_bounds (S \ P) (sdiff_subset.trans h)
  have y := interval_bounds (S \ Q) (sdiff_subset.trans h)
  have g : (∑ z ∈ S \ P, z) = ∑ z ∈ S \ Q, z := by
    rw [sum_sdiff_eq_sub p, sum_sdiff_eq_sub q, e]
  rw [card_sdiff_of_subset p] at x
  rw [card_sdiff_of_subset q] at y
  omega


private def inside (u v : ℕ) : Prop := ∀ j : ℕ, u.testBit j = true → v.testBit j = true

private theorem no_clear {u a j : ℕ} (ha : a ∈ options) (hj : j < 7)
    (i : inside u (a <<< (200+j))) (e : clear u = true) : False := by
  have eq : u &&& (a <<< (200+j)) = u := by
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and]
    cases h : u.testBit x with
    | false => rfl
    | true => rw [i x h]; rfl
  obtain t := List.all_eq_true.mp (List.all_eq_true.mp e a ha) j (List.mem_range.mpr hj)
  change (!Nat.beq (u &&& (a <<< (200+j))) u) = true at t
  rw [eq, Nat.beq_eq.mpr rfl] at t
  contradiction

private theorem sound {D : Finset ℤ} (d : AddDissociated (D : Set ℤ))
    {a j : ℕ} (ha : a ∈ options) (hj : j < 7)
    (fit : ∀ x : ℕ, (x : ℤ) ∈ D → (a <<< (200+j)).testBit x = true)
    (f k c p v : ℕ) (check : audit f k c p v = true)
    (i : inside v (a <<< (200+j))) (R : Finset ℤ) (s : R ⊆ D)
    (h : Tracks D R p) (b : Covers R c) : R.card < k := by
  induction f generalizing k c p v R with
  | zero =>
    cases k with
    | zero => exact (no_clear ha hj i ((done 0 c p v) ▸ check)).elim
    | succ k =>
      change (bif Nat.ble 1 (k+1) then Nat.beq c 0 else clear v) = true at check
      rw [show Nat.ble 1 (k+1) = true from Nat.ble_eq.mpr (Nat.succ_pos k)] at check
      have zero := Nat.beq_eq.mp (show Nat.beq c 0 = true from check)
      subst c
      simp [covers_empty b]
  | succ f ih =>
    cases k with
    | zero =>
      rw [done] at check
      exact (no_clear ha hj i check).elim
    | succ k =>
      rw [expand, Bool.or_eq_true, Bool.and_eq_true] at check
      rcases check with e | ⟨l,r⟩
      · have z := Nat.beq_eq.mp e
        subst c
        simp [covers_empty b]
      by_cases m : (c.log2 : ℤ) ∈ R
      · have s' := (erase_subset (c.log2 : ℤ) R).trans s
        have h' := track_step h s m
        have b' : Covers (R.erase (c.log2 : ℤ)) (c ^^^ (1 <<< c.log2)) := by
          intro z hz
          exact drop_bit b z (mem_of_mem_erase hz) (mem_erase.mp hz).1
        have i' : inside (mark v c.log2) (a <<< (200+j)) := by
          intro x hx
          change (v ||| (1 <<< c.log2)).testBit x = true at hx
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
            Nat.testBit_two_pow, decide_eq_true_eq] at hx
          rcases hx with g | g
          · exact i x g
          · subst x
            exact fit _ (s m)
        have t := ih _ _ _ _ r i' _ s' h' (covers_trim d s' h' b')
        rw [card_erase_of_mem m] at t
        omega
      · apply ih _ _ _ _ l i _ s h
        intro z hz
        exact drop_bit b z hz (fun q => m (q ▸ hz))

def candidateBits : ℕ := 113078212145814990155286781057271243050866628237437091116789014089892364288

def Passed : Prop :=
  audit 46 7 candidateBits (advance (1 <<< 1024) 246) (1 <<< 246) = true

private theorem bits : ∀ z ∈ Icc (200 : ℤ) 245, candidateBits.testBit z.toNat = true := by
  decide +kernel

private theorem reject (proof : Passed) {a j : ℕ} (ha : a ∈ options) (hj : j < 7)
    (D : Finset ℤ) (h : D ⊆ Icc 200 246) (c : D.card = 8) (m : 246 ∈ D)
    (fit : ∀ x : ℕ, (x : ℤ) ∈ D → (a <<< (200+j)).testBit x = true) : ¬ Free D := by
  intro t
  have d := ordinary h c t
  have p : Tracks D D (1 <<< 1024) := by
    intro i hi
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    exact ⟨∅,∅,empty_subset _,empty_subset _,by simp⟩
  have r := track_step (x := 246) p (Subset.refl _) m
  have b : Covers (D.erase 246) candidateBits := by
    intro z hz
    obtain ⟨ne,mz⟩ := mem_erase.mp hz
    have y := mem_Icc.mp (h mz)
    exact ⟨z.toNat, by omega, bits z (mem_Icc.mpr (by omega))⟩
  have i : inside (1 <<< 246) (a <<< (200+j)) := by
    intro x hx
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hx
    subst x
    exact fit _ m
  have e := sound d ha hj fit 46 7 candidateBits (advance (1 <<< 1024) 246) (1 <<< 246)
    proof i (D.erase 246) (erase_subset _ _) r b
  rw [card_erase_of_mem m] at e
  omega

theorem avoid (proof : Passed) {a : ℕ} (ha : a ∈ options) : Avoids (points a) := by
  intro D h c t
  have ne : D.Nonempty := card_pos.mp (by omega)
  let m := D.max' ne
  have hm : m ∈ D := max'_mem D ne
  have sub : D ⊆ Icc 0 46 := h.trans (filter_subset _ _)
  have bound := mem_Icc.mp (sub hm)
  by_cases b : m < 40
  · apply Forty.narrow D c 0 _ t
    intro z hz
    have lo := mem_Icc.mp (sub hz)
    have hi : z ≤ m := le_max' _ _ hz
    exact mem_Icc.mpr (by omega)
  let j := (46-m).toNat
  let f : ℤ → ℤ := fun z => z + (246 - m)
  have inj : Injective f := fun _ _ e => add_right_cancel e
  have top : 246 ∈ D.image f := mem_image.mpr ⟨m,hm,by dsimp [f]; omega⟩
  have small : D.image f ⊆ Icc (200 : ℤ) 246 := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have limits := mem_Icc.mp (sub hz)
    have upper : z ≤ m := le_max' D z hz
    apply mem_Icc.mpr
    dsimp [f]
    omega
  have fit : ∀ x : ℕ, (x : ℤ) ∈ D.image f → (a <<< (200+j)).testBit x = true := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_image.mp hx
    have y := mem_Icc.mp (sub hz)
    have mem := (mem_filter.mp (h hz)).2
    dsimp [f] at hx
    have eq : x = z.toNat + (200+j) := by dsimp [j]; omega
    rw [eq]
    simp [Nat.testBit_shiftLeft,mem]
  exact reject proof ha (show j < 7 by dsimp [j]; omega) _ small
    ((card_image_of_injective _ inj).trans c) top fit (Forty.translate t _)
private def row : List ℕ → Finset ℤ
  | [] => ∅
  | x :: xs => insert (x : ℤ) (row xs)

private theorem represents (xs : List ℕ) (S : Finset ℤ) (h : S ⊆ row xs) :
    ∃ n : ℕ, (∑ z ∈ S, z) = (n : ℤ) ∧ (sums xs).testBit n = true := by
  induction xs generalizing S with
  | nil =>
    have e : S = ∅ := subset_empty.mp h
    subst S
    exact ⟨0, by simp, by decide⟩
  | cons x xs ih =>
    rw [row] at h
    by_cases m : (x : ℤ) ∈ S
    · have sub : S.erase (x : ℤ) ⊆ row xs := by
        intro a ha
        exact (mem_insert.mp (h (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
      obtain ⟨n,e,r⟩ := ih _ sub
      refine ⟨n+x,?_,?_⟩
      · rw [← sum_erase_add _ _ m,e]
        simp
      · simp [sums,Nat.testBit_or,Nat.testBit_shiftLeft,r]
    · have sub : S ⊆ row xs := by
        intro a ha
        exact (mem_insert.mp (h ha)).resolve_left (fun e => m (e ▸ ha))
      obtain ⟨n,e,r⟩ := ih _ sub
      exact ⟨n,e,by simp [sums,Nat.testBit_or,r]⟩

private theorem different (xs : List ℕ) (x : ℕ) (zero : sums xs &&& (sums xs <<< x) = 0)
    (P Q : Finset ℤ) (p : P ⊆ row xs) (q : Q ⊆ row xs) :
    (∑ z ∈ P, z) ≠ (∑ z ∈ Q, z) + x := by
  obtain ⟨m,a,b⟩ := represents xs P p
  obtain ⟨n,c,d⟩ := represents xs Q q
  intro eq
  have e : m = n+x := by omega
  subst m
  have z := congrArg (fun u : ℕ => u.testBit (n+x)) zero
  simp [Nat.testBit_and,Nat.testBit_shiftLeft,b,d] at z

private theorem independent (xs : List ℕ) (h : separate xs = true) :
    AddDissociated (row xs : Set ℤ) := by
  induction xs with
  | nil =>
    intro P p Q q _
    have a : P = ∅ := subset_empty.mp p
    have b : Q = ∅ := subset_empty.mp q
    exact a.trans b.symm
  | cons x xs ih =>
    rw [separate, Bool.and_eq_true, beq_iff_eq] at h
    intro P p Q q eq
    change P ⊆ row (x :: xs) at p
    change Q ⊆ row (x :: xs) at q
    rw [row] at p q
    change (∑ z ∈ P, z) = ∑ z ∈ Q, z at eq
    have del : ∀ S : Finset ℤ, S ⊆ insert (x : ℤ) (row xs) → S.erase (x : ℤ) ⊆ row xs := by
      intro S b y m
      exact (mem_insert.mp (b (mem_of_mem_erase m))).resolve_left (mem_erase.mp m).1
    have keep : ∀ S : Finset ℤ, S ⊆ insert (x : ℤ) (row xs) → (x : ℤ) ∉ S → S ⊆ row xs := by
      intro S b m y n
      exact (mem_insert.mp (b n)).resolve_left (fun e => m (e ▸ n))
    by_cases a : (x : ℤ) ∈ P <;> by_cases b : (x : ℤ) ∈ Q
    · rw [← sum_erase_add _ _ a, ← sum_erase_add _ _ b] at eq
      have e := ih h.2 (x₁ := P.erase (x : ℤ)) (x₂ := Q.erase (x : ℤ))
        (del P p) (del Q q) (add_right_cancel eq)
      exact (insert_erase a).symm.trans ((congrArg (insert (x : ℤ)) e).trans (insert_erase b))
    · rw [← sum_erase_add _ _ a] at eq
      exact (different xs x h.1 Q _ (keep Q q b) (del P p) eq.symm).elim
    · rw [← sum_erase_add _ _ b] at eq
      exact (different xs x h.1 P _ (keep P p a) (del Q q) eq).elim
    · exact ih h.2 (x₁ := P) (x₂ := Q) (keep P p a) (keep Q q b) eq

private theorem shifted (xs : List ℕ) :
    row (xs.map fun x => x+200) =
    xs.toFinset.image (fun x : ℕ => ((x+200 : ℕ) : ℤ)) := by
  induction xs with
  | nil => simp [row]
  | cons x xs ih => simp [row,ih]

private theorem has_edge {b : ℕ} {xs : List ℕ} (h : packed xs b = true) :
    ¬ Avoids (points b) := by
  intro obs
  rw [packed, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq,
     Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨len,nd⟩,w,ok⟩ := h
  let X := row (xs.map fun x => x + 200)
  have f : Free X := of_dissociated (independent _ ok)
  have card : X.card = 8 := by
    rw [show X = _ from shifted xs, card_image_of_injective _ (show Injective (fun x : ℕ => ((x+200 : ℕ) : ℤ)) from by intro x y e; dsimp at e; omega)]
    exact (List.toFinset_card_of_nodup nd).trans len
  let g : ℤ → ℤ := fun z => z + (-200)
  have inj : Injective g := fun _ _ e => add_right_cancel e
  apply obs (X.image g) _ ((card_image_of_injective _ inj).trans card) (Forty.translate f _)
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  rw [show X = _ from shifted xs] at hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have wh := w x (List.mem_toFinset.mp hx)
  rw [Bool.and_eq_true, Nat.ble_eq] at wh
  refine mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_⟩
  · dsimp [g]; omega
  · simpa [g] using wh.2

private theorem drop {r x : ℕ} :
    points (r ^^^ (1 <<< x)) = (points r).erase (x : ℤ) ∨ r.testBit x = false := by
  cases h : r.testBit x with
  | false => exact Or.inr rfl
  | true =>
    left
    ext z
    simp only [points, mem_filter, mem_erase, mem_Icc, Nat.testBit_xor,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases e : z.toNat = x
    · rw [e,h]; simp; omega
    · have a : z ≠ (x : ℤ) := by omega
      simp [Ne.symm e,a]

private theorem fit_tree (t : Cut) {r b n : ℕ} (certified : cert t r b n = true)
    {A : Finset ℤ} (avoidA : Avoids A) (sub : A ⊆ points r)
    (fixed : points b ⊆ A) (count : (points r).card ≤ A.card + n) :
    ∃ m ∈ options, A ⊆ points m := by
  induction t generalizing r b n with
  | allow =>
    refine ⟨r,?_,sub⟩
    simpa [cert] using certified
  | hit xs =>
    rw [cert] at certified
    have q : points (if n = 0 then r else b) ⊆ A := by
      split
      · have eq := eq_of_subset_of_card_le sub (by omega)
        exact eq.symm.subset
      · exact fixed
    exact (has_edge certified (fun S s => avoidA S (s.trans q))).elim
  | fork x l u il iu =>
    rw [cert, Bool.and_eq_true, Bool.and_eq_true] at certified
    obtain ⟨h,p,q⟩ := certified
    rw [gate, Bool.and_eq_true, Nat.ble_eq, Bool.and_eq_true, Nat.ble_eq] at h
    by_cases e : (x : ℤ) ∈ A
    · apply il p sub _ count
      intro z hz
      obtain ⟨i,f⟩ := mem_filter.mp hz
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq] at f
      rcases f with f | f
      · exact fixed (mem_filter.mpr ⟨i,f⟩)
      · have := mem_Icc.mp i
        have ez : z = (x : ℤ) := by omega
        exact ez.symm ▸ e
    · have d := (drop (r := r) (x := x)).resolve_right (by rw [h.2.1]; decide)
      refine iu q ?_ fixed ?_
      · rw [d]
        intro z hz
        exact mem_erase.mpr ⟨fun a => e (a ▸ hz),sub hz⟩
      · have m : (x : ℤ) ∈ points r := mem_filter.mpr
          ⟨mem_Icc.mpr (by omega), by simpa using h.2.1⟩
        rw [d,card_erase_of_mem m]
        omega

theorem card_checked : ∀ m ∈ options, (points m).card = 40 := by
  decide +kernel

theorem upper (tree : HasTree 140737488355327 1 7)
    {A : Finset ℤ} (h : A ⊆ Icc 0 46) (z : 0 ∈ A) (k : 40 ≤ A.card) (obs : Avoids A) :
    ∃ m ∈ options, A = points m := by
  obtain ⟨t,ok⟩ := tree
  have all : points 140737488355327 = Icc 0 46 := by decide +kernel
  have one : points 1 = {0} := by decide +kernel
  obtain ⟨m,mok,sub⟩ := fit_tree t ok obs (by rw [all]; exact h)
    (by rw [one]; exact singleton_subset_iff.mpr z) (by
      rw [all, show (Icc (0 : ℤ) 46).card = 47 by decide +kernel]
      omega)
  exact ⟨m,mok,eq_of_subset_of_card_le sub ((card_checked m mok).le.trans k)⟩

#print axioms avoid
#print axioms upper
end Balanced.Fifty
