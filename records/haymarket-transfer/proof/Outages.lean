import Haymarket

/-!
This file classifies *arbitrary* sets of unavailable facilities in the Haymarket
component. Walks can repeat vertices and edges. The numerical cost counts only
listed elevator seconds. No assumption about observed passenger speeds is made.
-/
open Atlas
namespace Haymarket

set_option maxHeartbeats 8000000
def Four (P : Nat → Nat → Prop) : Prop := P 0 2 ∧ P 0 3 ∧ P 2 0 ∧ P 3 0

/-- A route in the given direction, optionally forbidding intermediate platform 70025. -/
inductive Path (off : Closures) (ban : Bool) : Nat → Nat → Prop where
  | stay (u) : Path off ban u u
  | step (i : Nat) {v : Nat} :
      permits off (net.get i) = true →
      (ban = false ∨ ((net.get i).src ≠ 1 ∧ (net.get i).dst ≠ 1)) →
      Path off ban (net.get i).dst v →
      Path off ban (net.get i).src v

theorem forgetTime {off : Closures} {u v t : Nat}
    (w : Journey net secs off u v t) : Path off false u v := by
  induction w with
  | stay => exact .stay _
  | step i h _ ih => exact .step i h (Or.inl rfl) ih

def frozen (ids : List Nat) : Closures := fun k => ids.contains k

/-- A single bit per vertex certifies that no allowed edge crosses the partition. -/
def sameSide (ids : List Nat) (ban : Bool) (bits : Nat) (e : Link) : Bool :=
  !(permits (frozen ids) e) || (ban && (e.src == 1 || e.dst == 1)) ||
    (bits.testBit e.src == bits.testBit e.dst)

def certificate (ids : List Nat) (ban : Bool) (bits : Nat) : Bool :=
  net.all (sameSide ids ban bits) && bits.testBit 0 &&
    !(bits.testBit 2) && !(bits.testBit 3)

theorem separate {off : Closures} {ids : List Nat} {ban : Bool} {bits : Nat}
    (valid : certificate ids ban bits = true)
    (closed : ∀ k ∈ ids, off k = true) :
    Four (fun u v => ¬Path off ban u v) := by
  simp only [certificate, Bool.and_eq_true, Bool.not_eq_true'] at valid
  obtain ⟨⟨⟨cert,h0⟩,h2⟩,h3⟩ := valid
  have same : ∀ {u v}, Path off ban u v → bits.testBit u = bits.testBit v := by
    intro u v w
    induction w with
    | stay => rfl
    | step i available bypass _ ih =>
      have usable : permits (frozen ids) (net.get i) = true := by
        unfold permits frozen at *
        by_cases h : (net.get i).device ∈ ids
        · simpa [h, closed _ h] using available
        · simp [h]
      have result := Graph.check cert i
      have excluded : (ban && ((net.get i).src == 1 || (net.get i).dst == 1)) = false := by
        rcases bypass with hb | ⟨hs,hd⟩
        · simp [hb]
        · simp [hs,hd]
      simp only [sameSide, usable, Bool.not_true, excluded, Bool.false_or, beq_iff_eq] at result
      exact result.trans ih
  refine ⟨?_,?_,?_,?_⟩ <;> intro w <;> have h := same w <;> simp [h0,h2,h3] at h

/-- If 905 is disabled, eliminating vertex 1 destroys every remaining walk
    between platform 70024 and either Green platform in either direction. -/
theorem platformEssential (off : Closures) (h : off 905 = true) :
    Four (fun u v => ¬Path off true u v) := by
  apply separate (ids := [905]) (bits := 9852638212001) (by decide +kernel)
  simpa using h

def Exact (off : Closures) (t u v : Nat) : Prop :=
  Journey net secs off u v t ∧ ∀ n, Journey net secs off u v n → t ≤ n

def available (ids : List Nat) : Closures := fun k => !(ids.contains k)

theorem optimal {off : Closures} {allow : List Nat} {blocked : Bool} {u v t : Nat}
    (ready : ∀ k ∈ allow, off k = false)
    (disabled : ∀ k, outage blocked k = true → off k = true)
    (prior : Best blocked u v t) (seq : List Nat)
    (ok : followsAt net secs (available allow) v seq u t = true) : Exact off t u v := by
  refine ⟨relax (fewer := off) ?_ (realizes ok), prior.2 off disabled⟩
  intro k hk
  by_cases hm : k ∈ allow
  · rw [ready k hm] at hk
    contradiction
  · simp [available, hm]

theorem shortPath (off : Closures) (a : off 905 = false) (b : off 906 = false) :
    Four (Exact off 110) := by
  have ready : ∀ k ∈ [905,906], off k = false := by simp [a,b]
  have disabled : ∀ k, outage false k = true → off k = true := by simp [outage]
  obtain ⟨p,q,r,s⟩ := normal
  refine ⟨optimal ready disabled p [67,84,102,120,135] ?_,
          optimal ready disabled q [67,84,102,120,127] ?_,
          optimal ready disabled r [131,121,107,85,72] ?_,
          optimal ready disabled s [123,121,107,85,72] ?_⟩
  all_goals decide +kernel

theorem longPath (off : Closures) (h : off 905 = true)
    (a : off 903 = false) (b : off 904 = false) (c : off 906 = false) (d : off 907 = false) :
    Four (Exact off 230) := by
  have ready : ∀ k ∈ [903,904,906,907], off k = false := by simp [a,b,c,d]
  have disabled : ∀ k, outage true k = true → off k = true := by simp [outage,h]
  obtain ⟨p,q,r,s⟩ := detour
  refine ⟨optimal ready disabled p [64,15,10,7,16,79,77,86,116,120,135] ?_,
          optimal ready disabled q [64,15,10,7,16,79,77,86,116,120,127] ?_,
          optimal ready disabled r [131,121,119,87,82,74,17,12,5,14,69] ?_,
          optimal ready disabled s [123,121,119,87,82,74,17,12,5,14,69] ?_⟩
  all_goals decide +kernel

def predict (off : Closures) : Option Nat :=
  if off 906 then none else if !off 905 then some 110
  else if off 903 || off 904 || off 907 then none else some 230

def Correct (off : Closures) : Option Nat → Prop
  | none => Four (fun u v => ¬ Path off false u v)
  | some t => Four (Exact off t)

/-- A complete characterization of the four modeled transfers for all closures. -/
theorem classify (off : Closures) : Correct off (predict off) := by
  by_cases c : off 906 = true
  · simp only [predict,c,ite_true,Correct]
    apply separate (ids := [906]) (bits := 69269220212643) (by decide +kernel)
    simpa using c
  have hc : off 906 = false := by simpa using c
  by_cases h : off 905 = true
  · by_cases a : off 903 = true
    · simp [predict,hc,h,a,Correct]
      apply separate (ids := [903,905]) (bits := 9141485579425) (by decide +kernel)
      simp [h,a]
    by_cases b : off 904 = true
    · simp [predict,hc,h,b,Correct]
      apply separate (ids := [904,905]) (bits := 8796764121089) (by decide +kernel)
      simp [h,b]
    by_cases d : off 907 = true
    · simp [predict,hc,h,d,Correct]
      apply separate (ids := [905,907]) (bits := 45079960104867) (by decide +kernel)
      simp [h,d]
    simpa [predict,hc,h,a,b,d,Correct] using longPath off h
      (by simpa using a) (by simpa using b) hc (by simpa using d)
  simpa [predict,hc,h,Correct] using shortPath off (by simpa using h) hc

/-- A three-minute gap clears the printed 167 seconds. Even if other elevators
    fail as well, no walk from 70203 to 70024 with 905 closed fits that gap. -/
theorem exampleGap (off : Closures) (h : off 905 = true) :
    167 ≤ 180 ∧ ∀ n, Journey net secs off 2 0 n → 180 + 50 ≤ n := by
  have disabled : ∀ k, outage true k = true → off k = true := by simp [outage,h]
  exact ⟨by decide, detour.2.2.1.2 off disabled⟩

/-- Edge-level seconds can incorporate walking, gates and other nonnegative
    additions. Each elevator ride must cost at least its published charge. -/
inductive Timed (off : Closures) (cost : Link → Nat) : Nat → Nat → Nat → Prop where
  | stay (u) : Timed off cost u u 0
  | step (i : Nat) {v t : Nat} : permits off (net.get i) = true →
      Timed off cost (net.get i).dst v t →
      Timed off cost (net.get i).src v (cost (net.get i) + t)

theorem floorOfTimed {off : Closures} {cost : Link → Nat}
    (floor : ∀ i, secs (net.get i).device ≤ cost (net.get i)) {u v t : Nat}
    (w : Timed off cost u v t) : ∃ n, Journey net secs off u v n ∧ n ≤ t := by
  induction w with
  | stay => exact ⟨0, .stay _, Nat.le_refl 0⟩
  | step i available _ ih =>
    obtain ⟨n,w,h⟩ := ih
    exact ⟨_,.step i available w,Nat.add_le_add (floor i) h⟩

/-- With 905 disabled the four printed allowances are all too short, even
    after arbitrary nonnegative edge surcharges, including on paths with loops. -/
theorem fourShortfalls (off : Closures) (h : off 905 = true)
    (cost : Link → Nat) (floor : ∀ i, secs (net.get i).device ≤ cost (net.get i)) :
    Four (fun u v => ∀ n, Timed off cost u v n →
      (if u = 0 then 212 + 18 else 167 + 63) ≤ n) := by
  have disabled : ∀ k, outage true k = true → off k = true := by simp [outage,h]
  have bound {u v n} (best : Best true u v 230) (w : Timed off cost u v n) : 230 ≤ n := by
    obtain ⟨m,w',le⟩ := floorOfTimed floor w
    exact Nat.le_trans (best.2 off disabled m w') le
  obtain ⟨a,b,c,d⟩ := detour
  exact ⟨fun _ => bound a, fun _ => bound b, fun _ => bound c, fun _ => bound d⟩

#print axioms fourShortfalls

#print axioms classify
#print axioms platformEssential
#print axioms exampleGap
end Haymarket
