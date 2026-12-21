import BalancedPart0
import BalancedPart1
import BalancedPart2
import BalancedPart3
import BalancedPart4
import BalancedPart5
import BalancedUpper

/-!
Verification of each of the 23 complements. A candidate is discarded only
when a signed difference of already chosen entries equals it. Positive
search answers give a proved upper bound on dissociation dimension.
-/

open Finset Function
namespace Balanced
namespace Check
def liftMask (p x : Nat) : Nat :=
  p ||| (p <<< x) ||| (p >>> x)

def trimMask (c p : Nat) : Nat :=
  c ^^^ (c &&& (p >>> 1024))

def search : Nat → Nat → Nat → Nat → Bool
  | 0, k, c, _ => decide (0 < k ∧ c = 0)
  | _+1, 0, _, _ => false
  | f+1, k+1, c, p =>
    if c = 0 then true else
    let x := c.log2
    let rest := c ^^^ (1 <<< x)
    let p' := liftMask p x
    search f (k+1) rest p && search f k (trimMask rest p') p'

/-- Equivalence with the reference specification with four pattern arguments. -/
theorem scan_eq (f k c p : ℕ) : scan f k c p = search f k c p := by
  induction f generalizing k c p with
  | zero =>
    change (Nat.ble 1 k && Nat.beq c 0) = _
    rw [search]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq]
    simp only [Nat.succ_le_iff]
  | succ f ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [unfold_step, search]
      by_cases e : c = 0
      · subst c
        simp
      · have b : Nat.beq c 0 = false := by
          cases t : Nat.beq c 0 with
          | false => rfl
          | true => exact False.elim (e (Nat.beq_eq.mp t))
        rw [b, Bool.false_or, if_neg e, ih, ih]
        rfl

/-- Each set bit i certifies a difference i - 1024 of two subset sums
of the chosen elements D ∖ R. Missing bits need no interpretation. -/
def Tracks (D R : Finset ℤ) (p : ℕ) : Prop :=
  ∀ i : ℕ, p.testBit i = true →
    ∃ S T : Finset ℤ, S ⊆ D \ R ∧ T ⊆ D \ R ∧
      (∑ z ∈ S, z) - (∑ z ∈ T, z) = (i : ℤ) - 1024

/-- All remaining elements are represented in the candidate mask. -/
def Covers (R : Finset ℤ) (c : ℕ) : Prop :=
  ∀ z ∈ R, ∃ j : ℕ, (j : ℤ) = z ∧ c.testBit j = true

variable {D R : Finset ℤ} {p c x : ℕ}

/-- Selecting x lets us attach it to either side, or to neither side. -/
theorem track_step (h : Tracks D R p) (s : R ⊆ D) (m : (x : ℤ) ∈ R) :
    Tracks D (R.erase (x : ℤ)) (liftMask p x) := by
  have inc : D \ R ⊆ D \ R.erase (x : ℤ) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨a, fun e => b (mem_of_mem_erase e)⟩
  have self : (x : ℤ) ∈ D \ R.erase (x : ℤ) :=
    mem_sdiff.mpr ⟨s m, notMem_erase _ _⟩
  intro i hi
  simp only [liftMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at hi
  rcases hi with (hi | ⟨e,hi⟩) | hi
  · obtain ⟨S,T,a,b,r⟩ := h _ hi
    exact ⟨S,T,a.trans inc,b.trans inc,r⟩
  · obtain ⟨S,T,a,b,r⟩ := h _ hi
    refine ⟨insert (x : ℤ) S, T, insert_subset self (a.trans inc), b.trans inc, ?_⟩
    rw [sum_insert (show (x : ℤ) ∉ S from fun t => (mem_sdiff.mp (a t)).2 m)]
    omega
  · obtain ⟨S,T,a,b,r⟩ := h _ hi
    refine ⟨S, insert (x : ℤ) T, a.trans inc, insert_subset self (b.trans inc), ?_⟩
    rw [sum_insert (show (x : ℤ) ∉ T from fun t => (mem_sdiff.mp (b t)).2 m)]
    omega

/-- A difference of two already chosen subset sums cannot be a fresh
element of the same dissociated set. -/
theorem absent (d : AddDissociated (D : Set ℤ)) (h : Tracks D R p) (s : R ⊆ D)
    (m : (x : ℤ) ∈ R) : p.testBit (1024 + x) = false := by
  by_contra! bad
  obtain ⟨S,T,a,b,e⟩ := h (1024 + x) (by simpa using bad)
  have sub : D \ R ⊆ D := sdiff_subset
  have out : (x : ℤ) ∉ T := fun t => (mem_sdiff.mp (b t)).2 m
  have eq : (∑ z ∈ S, z) = ∑ z ∈ insert (x : ℤ) T, z := by
    rw [sum_insert out]
    omega
  have et : S = insert (x : ℤ) T :=
    d (x₁ := S) (x₂ := insert (x : ℤ) T) (a.trans sub)
      (insert_subset (s m) (b.trans sub)) eq
  exact (mem_sdiff.mp (a (et.symm ▸ mem_insert_self ..))).2 m

theorem covers_trim (d : AddDissociated (D : Set ℤ)) (s : R ⊆ D)
    (h : Tracks D R p) (b : Covers R c) : Covers R (trimMask c p) := by
  intro z hz
  obtain ⟨j,rfl,t⟩ := b z hz
  refine ⟨j, rfl, ?_⟩
  rw [trimMask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, t, absent d h s hz]
  rfl

theorem drop_bit (b : Covers R c) (z : ℤ) (m : z ∈ R) (ne : z ≠ (x : ℤ)) :
    ∃ j : ℕ, (j : ℤ) = z ∧ (c ^^^ (1 <<< x)).testBit j = true := by
  obtain ⟨j,rfl,t⟩ := b z m
  have e : x ≠ j := fun a => ne (by rw [a])
  refine ⟨j,rfl,?_⟩
  rw [Nat.testBit_xor, t, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_of_ne e]
  rfl

theorem covers_empty (b : Covers R 0) : R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z m
  obtain ⟨j,_,bad⟩ := b z m
  simp at bad

/-- Search either skips a bit or selects its element and prunes all
certified differences. The fuel parameter cannot certify an unfinished case. -/
theorem search_sound (d : AddDissociated (D : Set ℤ)) (f k c p : ℕ)
    (check : search f k c p = true) (R : Finset ℤ) (s : R ⊆ D)
    (h : Tracks D R p) (b : Covers R c) : R.card < k := by
  induction f generalizing k c p R with
  | zero =>
    obtain ⟨a,e⟩ := (of_decide_eq_true check : 0 < k ∧ c = 0)
    subst c
    simpa [covers_empty b] using a
  | succ f ih =>
    cases k with
    | zero => simp [search] at check
    | succ k =>
      by_cases e : c = 0
      · subst c
        simp [covers_empty b]
      rw [search, if_neg e] at check
      rw [Bool.and_eq_true] at check
      obtain ⟨l,r⟩ := check
      by_cases m : (c.log2 : ℤ) ∈ R
      · have s' := (erase_subset (c.log2 : ℤ) R).trans s
        have h' := track_step h s m
        have b' : Covers (R.erase (c.log2 : ℤ)) (c ^^^ (1 <<< c.log2)) := by
          intro z hz
          exact drop_bit b z (mem_of_mem_erase hz) (mem_erase.mp hz).1
        have t := ih _ _ _ r _ s' h' (covers_trim d s' h' b')
        rw [card_erase_of_mem m] at t
        omega
      · apply ih _ _ _ l _ s h
        intro z hz
        exact drop_bit b z hz (fun q => m (q ▸ hz))


set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

theorem mask_result (B : Finset ℤ) (m : ℕ)
    (packed : ∀ z ∈ Icc (256 : ℤ) 281 \ B, m.testBit z.toNat = true)
    (cert : scan 22 7 m (1 <<< 1024) = true) : Obstruction (Icc 256 281 \ B) := by
  intro D sub k f
  have h : D ⊆ Icc (256 : ℤ) 281 := sub.trans sdiff_subset
  have d := to_dissociated h k f
  rw [scan_eq] at cert
  have tracked : Tracks D D (1 <<< 1024) := by
    intro i hi
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    exact ⟨∅,∅,empty_subset _,empty_subset _,by simp⟩
  have covered : Covers D m := by
    intro z hz
    have bound := (mem_Icc.mp (h hz)).1
    exact ⟨z.toNat, by omega, packed z (sub hz)⟩
  have c := search_sound d 22 7 _ _ cert D (Subset.refl _) tracked covered
  omega

private theorem solved0 : Obstruction (Icc 256 281 \ {256,257,258,259}) :=
  mask_result {256,257,258,259} 7770673716229488486618720850158315487563101703888803434758225007634273014210759753728
    (by decide +kernel) done0

private theorem solved1 : Obstruction (Icc 256 281 \ {256,257,260,279}) :=
  mask_result {256,257,260,279} 6799338806948267001894208202462615999490266871282795011570062644934484839955636944896
    (by decide +kernel) done1

private theorem solved2 : Obstruction (Icc 256 281 \ {256,259,260,279}) :=
  mask_result {256,259,260,279} 6799338112195731577997035661036705947362819751662887017726678408188980792476859105280
    (by decide +kernel) done2

private theorem solved3 : Obstruction (Icc 256 281 \ {256,259,269,279}) :=
  mask_result {256,259,269,279} 6798391396074127280783252544663274915028211416268260740475091802982132094728922988544
    (by decide +kernel) done3

private theorem solved4 : Obstruction (Icc 256 281 \ {257,259,275,279}) :=
  mask_result {257,259,275,279} 6738631446195016104273733830013246111848862336992277642296019862248400152261140938752
    (by decide +kernel) done4

private theorem solved5 : Obstruction (Icc 256 281 \ {256,259,278,279}) :=
  mask_result {256,259,278,279} 6313672741812727107326296961466586359708743694219606787662749937075598847785631219712
    (by decide +kernel) done5

private theorem solved6 : Obstruction (Icc 256 281 \ {258,259,278,279}) :=
  mask_result {258,259,278,279} 6313672394436459395377710690753631333645020134409652790741057818702846824046242299904
    (by decide +kernel) done6

private theorem solved7 : Obstruction (Icc 256 281 \ {256,258,260,280}) :=
  mask_result {256,258,260,280} 5828004129251223991802086401908886528793247745216755919663028361149864681526773415936
    (by decide +kernel) done7

private theorem solved8 : Obstruction (Icc 256 281 \ {256,258,269,280}) :=
  mask_result {256,258,269,280} 5827057413129619694588303285535455496458639409822129642411441755943015983778837299200
    (by decide +kernel) done8

private theorem solved9 : Obstruction (Icc 256 281 \ {256,258,278,280}) :=
  mask_result {256,258,278,280} 5342338758868219521131347702338766941139171687773475689599099890036482736835545530368
    (by decide +kernel) done9

private theorem solved10 : Obstruction (Icc 256 281 \ {258,262,278,280}) :=
  mask_result {258,262,278,280} 5342331463966597570211036017366711393800976931764441754243565404208690238308378214400
    (by decide +kernel) done10

private theorem solved11 : Obstruction (Icc 256 281 \ {256,257,258,281}) :=
  mask_result {256,257,258,281} 3885336858114744243309360425079157743781550851944401717379112503817136507105379876864
    (by decide +kernel) done11

private theorem solved12 : Obstruction (Icc 256 281 \ {256,259,278,281}) :=
  mask_result {256,259,278,281} 3399669403474133500947104101231307999745133435641397505785031322467242419977818472448
    (by decide +kernel) done12

private theorem solved13 : Obstruction (Icc 256 281 \ {258,259,278,281}) :=
  mask_result {258,259,278,281} 3399669056097865788998517830518352973681409875831443508863339204094490396238429552640
    (by decide +kernel) done13

private theorem solved14 : Obstruction (Icc 256 281 \ {258,268,278,281}) :=
  mask_result {258,268,278,281} 3399195698037063640391626272331637457514105708134130370237545901491066047364461494272
    (by decide +kernel) done14

private theorem solved15 : Obstruction (Icc 256 281 \ {258,277,278,281}) :=
  mask_result {258,277,278,281} 3156836370906363553663148480733293179854371847109803393831374968537799423892815609856
    (by decide +kernel) done15

private theorem solved16 : Obstruction (Icc 256 281 \ {257,259,279,281}) :=
  mask_result {257,259,279,281} 2914002064625611995901043200954443264396623872608377959831514180574932340763386707968
    (by decide +kernel) done16

private theorem solved17 : Obstruction (Icc 256 281 \ {257,268,279,281}) :=
  mask_result {257,268,279,281} 2913528706564809847294151642767727748229319704911064821205720877971507991889418649600
    (by decide +kernel) done17

private theorem solved18 : Obstruction (Icc 256 281 \ {257,277,279,281}) :=
  mask_result {257,277,279,281} 2671169379434109760565673851169383470569585843886737844799549945018241368417772765184
    (by decide +kernel) done18

private theorem solved19 : Obstruction (Icc 256 281 \ {256,257,280,281}) :=
  mask_result {256,257,280,281} 1942668429057372121654680212539578871890775425972200858689556251908568253552689938432
    (by decide +kernel) done19

private theorem solved20 : Obstruction (Icc 256 281 \ {258,277,280,281}) :=
  mask_result {258,277,280,281} 1699834701737066750473552050615653999872566717820698752892515661233621209988909236224
    (by decide +kernel) done20

private theorem solved21 : Obstruction (Icc 256 281 \ {256,279,280,281}) :=
  mask_result {256,279,280,281} 971334214528686060827340106269789435945387712986100429344778125954284126776344969216
    (by decide +kernel) done21

private theorem solved22 : Obstruction (Icc 256 281 \ {278,279,280,281}) :=
  mask_result {278,279,280,281} 485667107264343030413670053134894717972693856493050214672389062977142063388172484608
    (by decide +kernel) done22

theorem all_rows (B : Finset ℤ) (h : B ∈ options) :
    Obstruction (Icc 256 281 \ B) := by
  simp only [options, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solved0
  · exact solved1
  · exact solved2
  · exact solved3
  · exact solved4
  · exact solved5
  · exact solved6
  · exact solved7
  · exact solved8
  · exact solved9
  · exact solved10
  · exact solved11
  · exact solved12
  · exact solved13
  · exact solved14
  · exact solved15
  · exact solved16
  · exact solved17
  · exact solved18
  · exact solved19
  · exact solved20
  · exact solved21
  · exact solved22

end Check

/-- Complete classification in the interval. Both directions are kernel checked. -/
theorem classification (A : Finset ℤ) (h : A ⊆ Icc 256 281) (k : 22 ≤ A.card) :
    Obstruction A ↔ A.card = 22 ∧ (Icc 256 281 \ A) ∈ options := by
  refine ⟨only_possible _ h k, fun t => ?_⟩
  have s := Check.all_rows _ t.2
  have e : (Icc 256 281 \ (Icc 256 281 \ A)) = A := by
    ext i
    simp only [mem_sdiff]
    have u : i ∈ A → i ∈ Icc (256 : ℤ) 281 := fun m => h m
    tauto
  exact e ▸ s

theorem sharp : ∃ A : Finset ℤ, A ⊆ Icc 256 281 ∧ A.card = 22 ∧ Obstruction A := by
  refine ⟨Icc 256 277, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · apply (classification _ (by decide +kernel) (by decide +kernel)).mpr
    decide +kernel

#print axioms classification
#print axioms sharp
end Balanced
