import FixedChords

/-! The quantitative statement spelled out using Mathlib, plus numerical instances. -/
open Finset SimpleGraph
open scoped Classical

example (T : ℝ) (r g p R L b : ℕ) (τ : ℚ) (hT : 1 < T) (hr : 2 ≤ r)
    (hd : T * (1-1/T)^r < 1) (ht : 0 < τ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∃ s : ℝ, T < s ∧
        ∀ (C : Type) [Fintype C] (A : C → Set (Fin n)) (μ : C → ℝ),
        (∀ i, G.IsIndepSet (A i)) → (∀ i, 0 ≤ μ i) →
        (∀ v, 1 ≤ ∑ i ∈ univ.filter (fun i => v ∈ A i), μ i) → s ≤ ∑ i, μ i) ∧
      (∀ W : Finset (Fin n), W.Nonempty → ∃ x ∈ W, #(W.filter (G.Adj x)) ≤ r) ∧
      (∀ W : Finset (Fin n), W.Nonempty → ∀ F ≤ G, (∀ x ∈ W, 3 ≤ #(W.filter (F.Adj x))) →
         ∃ x ∈ W, ∃ y ∈ W, R * #(W.filter (F.Adj x)) < #(W.filter (F.Adj y))) ∧
      (∀ W : Finset (Fin n), W.Nonempty → ∀ F ≤ G,
        (∀ x ∈ W, #(W.filter (F.Adj x)) ≤ L) →
        #(W.filter fun x => #(W.filter (F.Adj x)) ≤ 1) ≤ b →
        ((G.induce (W : Set (Fin n))).edgeFinset.card : ℚ) ≤ (1+τ)*((W.card : ℚ)-1)) ∧
      (∀ F ≤ G, ∀ W : Finset (Fin n), W.Nonempty → (∀ x ∈ W, #(W.filter (F.Adj x)) ≤ L) →
        ((F.induce (W : Set (Fin n))).edgeFinset.card : ℚ) ≤ (1+τ)*((W.card : ℚ)-1)) ∧
      (∀ v, ∀ w : G.Walk v v, w.IsCycle → g < w.length ∧
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ)+1 ≤ τ*((w.length : ℚ)-1)) ∧
      (∀ u v, ∀ w : G.Walk u v, w.IsPath →
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) ≤ τ*w.length) ∧
      (∀ m ≤ p, ∀ (u v : Fin m → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) →
          let W := univ.biUnion fun i => (P i).support.toFinset
          ((G.induce (W : Set (Fin n))).edgeFinset.card : ℚ) ≤
            (1+τ)*((W.card-1 : ℕ) : ℚ)) := by
  obtain ⟨n,G,hf,hl,hu,hs,he,hc,hp,hm⟩ := Light.fixed_chords hT hr hd g p R L b ht
  refine ⟨n,G,hf,hl,hu,?_,he,hc,hp,?_⟩
  · intro W hw F hf hL hb
    exact hs W hw F hf hL (by simpa [Light.bad,Light.dn] using hb)
  · intro m h u v P hP
    dsimp only
    have vtx : Light.path_vertices P = univ.biUnion fun i => (P i).support.toFinset := by
      ext x
      simp [Light.path_vertices]
    have hh := hm m h u v P hP
    rw [vtx] at hh
    exact hh

example :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Light.Above G 100 ∧ (101 : ℕ∞) ≤ G.chromaticNumber ∧
      (∀ W : Finset (Fin n), W.Nonempty → ∃ x ∈ W, #(W.filter (G.Adj x)) ≤ 459) ∧
      (∀ v, ∀ w : G.Walk v v, w.IsCycle → 100 < w.length ∧
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) * 100 < w.length) ∧
      (∀ u v, ∀ w : G.Walk u v, w.IsPath →
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) * 100 ≤ w.length) ∧
      (∀ F ≤ G, ∀ W : Finset (Fin n), W.Nonempty → (∀ x ∈ W, #(W.filter (F.Adj x)) ≤ 1000000) →
        100*((F.induce (W : Set (Fin n))).edgeFinset.card : ℚ) ≤ 101*((W.card : ℚ)-1)) ∧
      (∀ (d : ℕ), 3 ≤ d → ∀ W : Finset (Fin n), W.Nonempty →
        ∀ F ≤ G, (∀ x ∈ W, Light.dn F W x = d) → False) ∧
      (∀ (u v : Fin 10 → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) → (Light.inducedEdgeCount G (Light.path_vertices P) : ℚ)*100 ≤
          101*(((Light.path_vertices P).card - 1 : ℕ) : ℚ)) := by
  obtain ⟨n,G,hf,hD,hu,_,he,hc,hp,hm⟩ :=
    Light.fixed_chords (T := 100) (r := 459) (by norm_num) (by decide) Light.hundred
      100 10 100 1000000 100 (show (0 : ℚ) < 1/100 by norm_num)
  have ho := hf.ordinary (N := 100) (by norm_num)
  refine ⟨n,G,hf,by simpa using ho,hD,?_,?_,?_,?_,?_⟩
  · intro v w hw
    exact ⟨(hc v w hw).1,by linarith only [(hc v w hw).2]⟩
  · intro u v w hw
    linarith only [hp u v w hw]
  · intro F hF W hw hL
    change 100*(Light.inducedEdgeCount F W : ℚ) ≤ _
    linarith only [he F hF W hw hL]
  · exact fun _ hd => hu.no_regular (by decide) hd
  · intro u v P hP
    linarith only [hm 10 le_rfl u v P hP]

example (g : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Light.Above G (2618/1000) ∧
      Light.LowDegree G 2 ∧ ∀ v, ∀ p : G.Walk v v, p.IsCycle → g < p.length := by
  obtain ⟨n,G,hf,hg,hD,_⟩ := Light.bounded_abundant (T := 2618/1000) (r := 2)
    (by norm_num) (by decide) (by norm_num [Light.drift]) g 2 0 (show (0 : ℚ) < 1 by norm_num)
  exact ⟨n,G,hf,hD,fun _ _ hp => hg.girth hp⟩

example (T : ℝ) (r g : ℕ) (hT : 1 < T) (hr : 2 ≤ r) (hd : T * Real.log T ≤ r) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Light.Above G T ∧
      Light.LowDegree G r ∧ ∀ v, ∀ p : G.Walk v v, p.IsCycle → g < p.length := by
  obtain ⟨n,G,hf,hg,hD,_⟩ := Light.bounded_abundant hT hr
    (Light.log_suffices hT hr hd) g 2 0 (show (0 : ℚ) < 1 by norm_num)
  exact ⟨n,G,hf,hD,fun _ _ hp => hg.girth hp⟩

#print axioms Light.compare_mean
#print axioms Light.pow_chord
#print axioms Light.weighted_miss
#print axioms Light.rise_exp
#print axioms Light.freq_le
#print axioms Light.tilt_one
#print axioms Light.tilt_many
#print axioms Light.small_trial
#print axioms Light.uniform_choice
#print axioms Light.wide_enough
#print axioms Light.draws_nonneg
#print axioms Light.draws_total
#print axioms Light.miss_product
#print axioms Light.hit_forbidden
#print axioms Light.priced_row
#print axioms Light.priced_total
#print axioms Light.drift_nonneg
#print axioms Light.tune
#print axioms Light.rescale
#print axioms Light.fixed_raise
#print axioms Light.fixed_step
#print axioms Light.first_rich
#print axioms Light.fixed_iterate
#print axioms Light.fixed_rich
#print axioms Light.Above.ordinary
#print axioms Light.bounded_abundant
#print axioms Light.log_suffices
#print axioms Light.hundred
#print axioms Light.edges_le
#print axioms Light.erase_vertex
#print axioms Light.Sparse.all_edges
#print axioms Light.fixed_chords
