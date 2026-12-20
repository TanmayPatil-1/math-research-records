import FractionalChords

/-! Check the statement directly with Mathlib graphs, walks, chords and weight functions. -/
open Finset SimpleGraph
open scoped Classical

example (N g p R : ℕ) {τ : ℚ} (ht : 0 < τ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ (C : Type) [Fintype C] (A : C → Set (Fin n)) (μ : C → ℝ),
        (∀ i, G.IsIndepSet (A i)) → (∀ i, 0 ≤ μ i) →
        (∀ v, 1 ≤ ∑ i ∈ univ.filter (fun i => v ∈ A i), μ i) → (N : ℝ) ≤ ∑ i, μ i) ∧
      (N : ℕ∞) ≤ G.chromaticNumber ∧
      (∀ W : Finset (Fin n), W.Nonempty →
         ∃ x ∈ W, #(W.filter (G.Adj x)) ≤ (2*N+1)*(2*N+2)) ∧
      (∀ W : Finset (Fin n), W.Nonempty → ∀ F ≤ G, (∀ x ∈ W, 3 ≤ #(W.filter (F.Adj x))) →
         ∃ x ∈ W, ∃ y ∈ W, R * #(W.filter (F.Adj x)) < #(W.filter (F.Adj y))) ∧
      (∀ v, ∀ w : G.Walk v v, w.IsCycle → g < w.length ∧
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ)+1 ≤ τ*((w.length : ℚ)-1)) ∧
      (∀ u v, ∀ w : G.Walk u v, w.IsPath →
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) ≤ τ*w.length) ∧
      (∀ m ≤ p, ∀ (u v : Fin m → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) →
          let W := univ.biUnion fun i => (P i).support.toFinset
          ((G.induce (W : Set (Fin n))).edgeFinset.card : ℚ) ≤
            (1+τ)*((W.card-1 : ℕ) : ℚ)) :=
by
  obtain ⟨n,G,hf,ho,hl,hu,hc,hp,hm⟩ := Light.few_chords N g p R ht
  refine ⟨n,G,hf,ho,hl,hu,hc,hp,?_⟩
  intro m h u v P hP
  dsimp only
  have vtx : Light.path_vertices P = univ.biUnion fun i => (P i).support.toFinset := by
    ext x
    simp [Light.path_vertices]
  have he := hm m h u v P hP
  rw [vtx] at he
  exact he

example :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Light.Fractional G 100 ∧ (100 : ℕ∞) ≤ G.chromaticNumber ∧
      (∀ v, ∀ w : G.Walk v v, w.IsCycle → 100 < w.length ∧
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) * 100 < w.length) ∧
      (∀ u v, ∀ w : G.Walk u v, w.IsPath →
        ({e : Sym2 (Fin n) | w.IsChord e}.ncard : ℚ) * 100 ≤ w.length) ∧
      (∀ (d : ℕ), 3 ≤ d → ∀ W : Finset (Fin n), W.Nonempty →
        ∀ F ≤ G, (∀ x ∈ W, Light.dn F W x = d) → False) ∧
      (∀ (u v : Fin 10 → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) → (Light.inducedEdgeCount G (Light.path_vertices P) : ℚ)*100 ≤
          101*(((Light.path_vertices P).card - 1 : ℕ) : ℚ)) := by
  obtain ⟨n,G,hf,ho,_,hu,hc,hp,hm⟩ :=
    Light.few_chords 100 100 10 100 (show (0 : ℚ) < 1/100 by norm_num)
  refine ⟨n,G,hf,ho,?_,?_,?_,?_⟩
  · intro v w hw
    exact ⟨(hc v w hw).1,by linarith only [(hc v w hw).2]⟩
  · intro u v w hw
    linarith only [hp u v w hw]
  · exact fun _ hd => hu.no_regular (by decide) hd
  · intro u v P hP
    linarith only [hm 10 le_rfl u v P hP]


#print axioms Light.p642_esp
#print axioms Light.random_matching_params
#print axioms Light.exists_dist_coloring
#print axioms Light.separated_charge
#print axioms Light.thin_join
#print axioms Light.walk_prefix
#print axioms Light.keeps_grow
#print axioms Light.good_grow
#print axioms Light.can_far
#print axioms Light.many_cells
#print axioms Light.can_round
#print axioms Light.many_rounds
#print axioms Light.trim_to_size
#print axioms Light.successor
#print axioms Light.supply
#print axioms Light.high_girth_boards
#print axioms Light.cycle_size
#print axioms Light.cycle_degree
#print axioms Light.chord_count
#print axioms Light.Thin.cycle_bound
#print axioms Light.Short.girth
#print axioms Light.dense
#print axioms Light.Thin.pull
#print axioms Light.LowDegree.pull
#print axioms Light.choose_ports
#print axioms Light.miss_bound
#print axioms Light.raw_total
#print axioms Light.raw_bound
#print axioms Light.scale_score
#print axioms Light.raise_score
#print axioms Light.get_network
#print axioms Light.sum_layers
#print axioms Light.edge_layers
#print axioms Light.one_port
#print axioms Light.project_left
#print axioms Light.project_right
#print axioms Light.weave_count
#print axioms Light.cycle_exit
#print axioms Light.projected_bounded
#print axioms Light.terminal_charge
#print axioms Light.block_charge
#print axioms Light.lift_arith
#print axioms Light.sum_copies
#print axioms Light.thin_weave
#print axioms Light.short_weave
#print axioms Light.LowDegree.weave
#print axioms Light.rich_next
#print axioms Light.rich_all
#print axioms Light.Thin.sparse
#print axioms Light.Score.fractional
#print axioms Light.Fractional.pull
#print axioms Light.Fractional.ordinary
#print axioms Light.abundant
#print axioms Light.Sparse.uneven
#print axioms Light.path_max
#print axioms Light.path_witness
#print axioms Light.Sparse.paths
#print axioms Light.Sparse.path
#print axioms Light.Sparse.cycle
#print axioms Light.few_chords
#print axioms Light.Uneven.no_regular
