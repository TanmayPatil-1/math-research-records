/-
For one source, destination and profile, consider a fixed family of valid routes.
Closures remove routes that use a closed facility. The theorem concerns existence,
independent of cost, tie breaking, travel time and representation of a route.
-/
namespace ClosureCoverage

variable {I P : Type}

def Avoids (uses : P → I → Prop) (p : P) (closed : List I) : Prop :=
  ∀ i ∈ closed, ¬ uses p i

def Possible (valid : P → Prop) (uses : P → I → Prop) (closed : List I) : Prop :=
  ∃ p, valid p ∧ Avoids uses p closed

def Covered (uses : P → I → Prop) (stored : List P) (closed : List I) : Prop :=
  ∃ p ∈ stored, Avoids uses p closed

def Known (uses : P → I → Prop) (stored : List P) (i : I) : Prop :=
  ∃ p ∈ stored, uses p i

def Bounded (uses : P → I → Prop) (stored : List P) (limit : Nat) : Prop :=
  ∃ ids : List I, ids.Nodup ∧ ids.length ≤ limit ∧ ∀ i, Known uses stored i → i ∈ ids

def Represents (uses : P → I → Prop) (p : P) (stored : List P) : Prop :=
  ∃ q ∈ stored, ∀ i, uses q i ↔ uses p i

/-- Local rules of the construction. The oracle need not optimize anything, but it
must find a valid route whenever one exists. A search can be shared between targets.
The rule for 'issue' only requires the searches used in the proof. Additional searches
for original subsets are allowed. Replacing a route by an equivalent one is allowed. -/
structure Build (valid : P → Prop) (uses : P → I → Prop) (limit : Nat) where
  store : Nat → List P
  answer : List I → Option P
  asked : Nat → List I → Prop
  seed : ∃ p, p ∈ store 0
  sound : ∀ n p, p ∈ store n → valid p
  retain : ∀ n p, p ∈ store n → Represents uses p (store (n+1))
  complete : ∀ c, Possible valid uses c → ∃ p, answer c = some p
  avoids : ∀ c p, answer c = some p → Avoids uses p c
  issue : ∀ n c, n < limit → Bounded uses (store n) limit →
    c.length = n+1 → c.Nodup → (∀ i ∈ c, Known uses (store n) i) →
    ¬ Covered uses (store n) c →
    (∀ d, d ⊆ c → answer d ≠ none) → asked n c
  save : ∀ n c p, asked n c → answer c = some p → Represents uses p (store (n+1))

variable {valid : P → Prop} {uses : P → I → Prop} {limit : Nat}

/-- Removing a closure cannot destroy a feasible route. This justifies pruning
supersets of any closure for which the complete oracle found no path. -/
theorem fewerClosures {c d : List I} (f : Possible valid uses c) (sub : d ⊆ c) :
    Possible valid uses d := by
  obtain ⟨p, hp, clear⟩ := f
  exact ⟨p, hp, fun i hi => clear i (sub hi)⟩

theorem representedOpen {p : P} {paths : List P} {c : List I}
    (r : Represents uses p paths) (h : Avoids uses p c) : Covered uses paths c := by
  obtain ⟨q, hq, same⟩ := r
  exact ⟨q, hq, fun i hi use => h i hi ((same i).mp use)⟩

namespace Build
variable (b : Build valid uses limit)

theorem knownLater {n m : Nat} (le : n ≤ m) {i : I}
    (seen : Known uses (b.store n) i) : Known uses (b.store m) i := by
  induction le with
  | refl => exact seen
  | @step m _ ih =>
    obtain ⟨p, hp, usesId⟩ := ih
    obtain ⟨q, hq, same⟩ := b.retain m p hp
    exact ⟨q, hq, (same i).mpr usesId⟩

theorem stillOpen {n : Nat} {c : List I} (h : Covered uses (b.store n) c) :
    Covered uses (b.store (n+1)) c := by
  obtain ⟨p, hp, clear⟩ := h
  exact representedOpen (b.retain n p hp) clear

/-- The nontrivial step. If any id in the reported closures is absent from every
stored path, discard it, invoke the previous round, then restore that id. -/
theorem round [DecidableEq I] (n : Nat) (bound : n ≤ limit) (safe : Bounded uses (b.store n) limit)
    (c : List I) (unique : c.Nodup) (len : c.length ≤ n)
    (feasible : Possible valid uses c) : Covered uses (b.store n) c := by
  induction n generalizing c with
  | zero =>
    have e : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    obtain ⟨p, hp⟩ := b.seed
    exact ⟨p, hp, by simp [Avoids]⟩
  | succ k ih =>
    have previous : Bounded uses (b.store k) limit := by
      obtain ⟨ids, distinct, short, incl⟩ := safe
      exact ⟨ids, distinct, short, fun i h => incl i (b.knownLater (Nat.le_succ k) h)⟩
    have earlier := ih (by omega) previous
    by_cases short : c.length ≤ k
    · exact b.stillOpen (earlier c unique short feasible)
    by_cases clear : Covered uses (b.store k) c
    · exact b.stillOpen clear
    have known : ∀ i ∈ c, Known uses (b.store k) i := by
      intro i hi
      obtain ⟨p, hp, available⟩ :=
        earlier (c.erase i) (unique.erase i)
          (by rw [List.length_erase_of_mem hi]; omega) (fewerClosures feasible List.erase_subset)
      by_cases usesId : uses p i
      · exact ⟨p, hp, usesId⟩
      · exfalso
        apply clear
        refine ⟨p, hp, ?_⟩
        intro j hj
        by_cases eq : j = i
        · exact eq.symm ▸ usesId
        · exact available j ((List.mem_erase_of_ne eq).mpr hj)
    have noMiss : ∀ d, d ⊆ c → b.answer d ≠ none := by
      intro d sub
      obtain ⟨p, found⟩ := b.complete d (fewerClosures feasible sub)
      simp [found]
    have ask := b.issue k c (by omega) previous (by omega) unique known clear noMiss
    obtain ⟨p, found⟩ := b.complete c feasible
    exact representedOpen (b.save k c p ask found) (b.avoids c p found)

/-- At the cap, arbitrary closures can be projected onto the ids of the final store.
The list of closures may contain duplicates, unrelated ids and more than 'limit' entries. -/
theorem completeAtLimit [DecidableEq I] (safe : Bounded uses (b.store limit) limit) (c : List I) :
    Covered uses (b.store limit) c ↔ Possible valid uses c := by
  constructor
  · rintro ⟨p, hp, clear⟩
    exact ⟨p, b.sound limit p hp, clear⟩
  · intro feasible
    obtain ⟨ids, unique, len, all⟩ := safe
    let d := ids.filter (fun i => decide (i ∈ c))
    have sub : d ⊆ c := by
      intro i h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    have small : d.length ≤ limit := Nat.le_trans (List.length_filter_le _ _) len
    have nd : d.Nodup := List.filter_sublist.nodup unique
    obtain ⟨p, hp, clear⟩ :=
      b.round limit (Nat.le_refl limit) ⟨ids, unique, len, all⟩ d nd small
        (fewerClosures feasible sub)
    exact ⟨p, hp, fun i hi u =>
      clear i (List.mem_filter.mpr ⟨all i ⟨p, hp, u⟩, decide_eq_true hi⟩) u⟩

end Build

/-- Appending an extra tier of detours cannot displace a previously selected open path. -/
theorem preserveChoice (original additional : List P) (ok : P → Bool) (p : P)
    (selected : original.find? ok = some p) :
    (original ++ additional).find? ok = some p := by
  rw [List.find?_append, selected]
  rfl

/-- A runtime first-match lookup finds a path exactly when an admissible route exists. -/
theorem firstOpen [DecidableEq I] (b : Build valid uses limit) (safe : Bounded uses (b.store limit) limit)
    (c : List I) (ok : P → Bool) (check : ∀ p, ok p = true ↔ Avoids uses p c) :
    ((b.store limit).find? ok).isSome = true ↔ Possible valid uses c := by
  rw [List.find?_isSome, ← b.completeAtLimit safe c]
  simp only [Covered, check]

#print axioms Build.round
#print axioms Build.completeAtLimit
#print axioms preserveChoice
#print axioms firstOpen
end ClosureCoverage
