import Games.FeigeKilian.McKayWormald.FixedD.ProfileGraphClass

/-!
# McKay--Wormald: sparse looped support graphs

The ratio lemma (Lemma 3.3 of McKay--Wormald) uses a support graph `L` consisting of the
mandatory loops together with only the currently prescribed simple edges.  This file defines that
support graph and computes its support degree, so the paper's `l_max` term stays visible in the
asymptotic hypotheses.  It also defines the multigraph profiles used as `H` (twice a double-link
graph `D`, a simple graph with multiplicity one, a single doubled edge), and reindexes the class
`g(L, 2D; d)` by its residual single-link graph `S`, identifying it with a disjoint union over `S`
of the fixed double-link and single-link fibres.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The support graph of a simple graph `G` with the mandatory loop added at every vertex:
`u ~ v` iff `u = v` or `G.Adj u v`. -/
def mckayWormaldLoopedSimpleGraphSupport {n : ℕ} (G : SimpleGraph (Fin n)) :
    MckayWormaldSupportGraph (Fin n) where
  Adj u v := u = v ∨ G.Adj u v
  adj_comm := by
    intro u v
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((G.adj_comm u v).mp h)
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((G.adj_comm v u).mp h)
  loop := by
    intro v
    exact Or.inl rfl

/-- The support neighbours of `v` in `mckayWormaldLoopedSimpleGraphSupport G` are its
`G`-neighbours together with `v` itself. -/
noncomputable def mckayWormaldLoopedSupportDegreeEquiv {n : ℕ}
    (G : SimpleGraph (Fin n)) (v : Fin n) :
    {w : Fin n // (mckayWormaldLoopedSimpleGraphSupport G).Adj v w} ≃
      (↑(insert v (G.neighborFinset v)) : Type) where
  toFun x :=
    ⟨x.1, by
      have hx := x.2
      change v = x.1 ∨ G.Adj v x.1 at hx
      apply Finset.mem_insert.mpr
      exact Or.imp Eq.symm
        (fun h => (SimpleGraph.mem_neighborFinset G v x.1).mpr h) hx⟩
  invFun x :=
    ⟨x.1, by
      have hx := x.2
      rw [Finset.mem_insert] at hx
      change v = x.1 ∨ G.Adj v x.1
      exact Or.imp Eq.symm
        (fun h => (SimpleGraph.mem_neighborFinset G v x.1).mp h) hx⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

theorem mckayWormaldLoopedSimpleGraphSupport_degree_eq {n : ℕ}
    (G : SimpleGraph (Fin n)) (v : Fin n) :
    mckayWormaldSupportDegree (mckayWormaldLoopedSimpleGraphSupport G) v =
      G.degree v + 2 := by
  have hcard := Fintype.card_congr (mckayWormaldLoopedSupportDegreeEquiv G v)
  rw [Fintype.card_coe] at hcard
  have hnot : v ∉ G.neighborFinset v := by
    simp
  unfold mckayWormaldSupportDegree
  rw [hcard, Finset.card_insert_eq_ite, ite_eq_right hnot,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The double-link profile `2D`, used as `H` in the paper: multiplicity two on the edges of `D`
and zero elsewhere. -/
def mckayWormaldDoubleProfileMultigraph {n : ℕ} (D : SimpleGraph (Fin n)) :
    MckayWormaldMultigraph (Fin n) where
  multiplicity u v := if D.Adj u v then 2 else 0
  multiplicity_comm := by
    intro u v
    by_cases hD : D.Adj u v
    · have hD' : D.Adj v u := (D.adj_comm u v).mp hD
      rw [ite_eq_left hD, ite_eq_left hD']
    · have hD' : ¬ D.Adj v u := by
        intro h
        exact hD ((D.adj_comm u v).mpr h)
      rw [ite_eq_right hD, ite_eq_right hD']

/-- The multigraph of a simple graph `S`: multiplicity one on its edges and zero elsewhere. -/
def mckayWormaldSimpleGraphMultigraph {n : ℕ} (S : SimpleGraph (Fin n)) :
    MckayWormaldMultigraph (Fin n) where
  multiplicity u v := if S.Adj u v then 1 else 0
  multiplicity_comm := by
    intro u v
    by_cases hS : S.Adj u v
    · have hS' : S.Adj v u := (S.adj_comm u v).mp hS
      rw [ite_eq_left hS, ite_eq_left hS']
    · have hS' : ¬ S.Adj v u := by
        intro h
        exact hS ((S.adj_comm u v).mpr h)
      rw [ite_eq_right hS, ite_eq_right hS']

/-- The multigraph consisting of the single edge `{x, x'}` with multiplicity two. -/
def mckayWormaldDoubleEdgeMultigraph {n : ℕ} (x x' : Fin n) :
    MckayWormaldMultigraph (Fin n) where
  multiplicity u v :=
    if (u = x ∧ v = x') ∨ (u = x' ∧ v = x) then 2 else 0
  multiplicity_comm := by
    intro u v
    by_cases h : (u = x ∧ v = x') ∨ (u = x' ∧ v = x)
    · have h' : (v = x ∧ u = x') ∨ (v = x' ∧ u = x) := by
        rcases h with h | h
        · exact Or.inr ⟨h.2, h.1⟩
        · exact Or.inl ⟨h.2, h.1⟩
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ ((v = x ∧ u = x') ∨ (v = x' ∧ u = x)) := by
        intro h'
        apply h
        rcases h' with h' | h'
        · exact Or.inr ⟨h'.2, h'.1⟩
        · exact Or.inl ⟨h'.2, h'.1⟩
      rw [ite_eq_right h, ite_eq_right h']

theorem mckayWormaldDoubleEdgeMultigraph_required_eq_multiplicity {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldDoubleEdgeMultigraph x x') u v =
      (mckayWormaldDoubleEdgeMultigraph x x').multiplicity u v := by
  classical
  by_cases huv : u = v
  · subst v
    have hzero :
        ¬ ((u = x ∧ u = x') ∨ (u = x' ∧ u = x)) := by
      intro h
      rcases h with h | h
      · exact hne (h.1.symm.trans h.2)
      · exact hne (h.2.symm.trans h.1)
    simp [mckayWormaldRequiredCellMultiplicity,
      mckayWormaldDoubleEdgeMultigraph, hzero]
  · simp [mckayWormaldRequiredCellMultiplicity,
      mckayWormaldDoubleEdgeMultigraph, huv]

theorem mckayWormaldDoubleEdgeMultigraph_loopCount_eq_zero {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') :
    mckayWormaldMultigraphLoopCount (mckayWormaldDoubleEdgeMultigraph x x') = 0 := by
  unfold mckayWormaldMultigraphLoopCount
  apply Finset.sum_eq_zero
  intro v hv
  have hzero :
      ¬ ((v = x ∧ v = x') ∨ (v = x' ∧ v = x)) := by
    intro h
    rcases h with h | h
    · exact hne (h.1.symm.trans h.2)
    · exact hne (h.2.symm.trans h.1)
  simp [mckayWormaldDoubleEdgeMultigraph, hzero]

theorem mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') :
    mckayWormaldMultigraphEdgeCount (mckayWormaldDoubleEdgeMultigraph x x') = 2 := by
  have hordered : ∀ (a b : Fin n), a < b →
      mckayWormaldMultigraphEdgeCount (mckayWormaldDoubleEdgeMultigraph a b) = 2 := by
    intro a b hab
    unfold mckayWormaldMultigraphEdgeCount
    have hloop :
        ∑ v : Fin n, (mckayWormaldDoubleEdgeMultigraph a b).multiplicity v v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hzero :
          ¬ ((v = a ∧ v = b) ∨ (v = b ∧ v = a)) := by
        intro h
        rcases h with h | h
        · exact (ne_of_lt hab) (h.1.symm.trans h.2)
        · exact (ne_of_lt hab) (h.2.symm.trans h.1)
      simp [mckayWormaldDoubleEdgeMultigraph, hzero]
    rw [hloop]
    have hsum :
        (∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
          (mckayWormaldDoubleEdgeMultigraph a b).multiplicity u v) = 2 := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [mckayWormaldDoubleEdgeMultigraph, (ne_of_lt hab)]
        · intro c hc hcb
          simp [mckayWormaldDoubleEdgeMultigraph, hcb, (ne_of_lt hab)]
        · intro hnot
          exact (hnot (Finset.mem_Ioi.mpr hab)).elim
      · intro c hc hca
        by_cases hcb : c = b
        · subst c
          rw [Finset.sum_eq_zero]
          intro v hv
          have hva : v ≠ a := by
            intro h
            subst v
            exact (not_lt_of_ge (le_of_lt hab)) (Finset.mem_Ioi.mp hv)
          simp [mckayWormaldDoubleEdgeMultigraph, Ne.symm (ne_of_lt hab), hva]
        · rw [Finset.sum_eq_zero]
          intro v hv
          simp [mckayWormaldDoubleEdgeMultigraph, hca, hcb]
      · intro hnot
        exact (hnot (Finset.mem_univ a)).elim
    simpa using hsum
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered x x' h
  · have hswap_count :
        mckayWormaldMultigraphEdgeCount (mckayWormaldDoubleEdgeMultigraph x x') =
          mckayWormaldMultigraphEdgeCount (mckayWormaldDoubleEdgeMultigraph x' x) := by
      simp [mckayWormaldMultigraphEdgeCount, mckayWormaldDoubleEdgeMultigraph,
        or_comm, and_comm]
    rw [hswap_count]
    exact hordered x' x h

theorem mckayWormaldDoubleEdgeMultigraph_degree_eq {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') (v : Fin n) :
    mckayWormaldMultigraphDegree (mckayWormaldDoubleEdgeMultigraph x x') v =
      (if v = x then 2 else if v = x' then 2 else 0) := by
  unfold mckayWormaldMultigraphDegree
  by_cases hvx : v = x
  · subst v
    have hloop :
        (mckayWormaldDoubleEdgeMultigraph x x').multiplicity x x = 0 := by
      simp [mckayWormaldDoubleEdgeMultigraph, hne]
    have hsum :
        ∑ u ∈ (Finset.univ.erase x),
          (mckayWormaldDoubleEdgeMultigraph x x').multiplicity x u = 2 := by
      rw [Finset.sum_eq_single x']
      · simp [mckayWormaldDoubleEdgeMultigraph, hne]
      · intro u hu hux'
        simp [mckayWormaldDoubleEdgeMultigraph, hux', hne]
      · exact (by
          intro hnot
          exact (hnot (Finset.mem_erase.mpr
            ⟨Ne.symm hne, Finset.mem_univ _⟩)).elim)
    simp [hloop, hsum]
  · by_cases hvx' : v = x'
    · subst v
      have hloop :
          (mckayWormaldDoubleEdgeMultigraph x x').multiplicity x' x' = 0 := by
        simp [mckayWormaldDoubleEdgeMultigraph, Ne.symm hne]
      have hsum :
          ∑ u ∈ (Finset.univ.erase x'),
            (mckayWormaldDoubleEdgeMultigraph x x').multiplicity x' u = 2 := by
        rw [Finset.sum_eq_single x]
        · simp [mckayWormaldDoubleEdgeMultigraph, hne]
        · intro u hu hux
          simp [mckayWormaldDoubleEdgeMultigraph, hux, Ne.symm hne]
        · exact (by
            intro hnot
            exact (hnot (Finset.mem_erase.mpr
              ⟨hne, Finset.mem_univ _⟩)).elim)
      simp [hloop, hsum]
    · have hloop :
          (mckayWormaldDoubleEdgeMultigraph x x').multiplicity v v = 0 := by
        simp [mckayWormaldDoubleEdgeMultigraph, hvx, hvx']
      have hsum :
          ∑ u ∈ (Finset.univ.erase v),
            (mckayWormaldDoubleEdgeMultigraph x x').multiplicity v u = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        simp [mckayWormaldDoubleEdgeMultigraph, hvx, hvx']
      simp [hloop, hsum, hvx, hvx']

theorem mckayWormaldDoubleEdgeMultigraph_supportedBy_loopedSimpleGraphSupport {n : ℕ}
    (G : SimpleGraph (Fin n)) (x x' : Fin n) (hG : G.Adj x x') :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldDoubleEdgeMultigraph x x')
      (mckayWormaldLoopedSimpleGraphSupport G) := by
  intro u v h
  have hE : (u = x ∧ v = x') ∨ (u = x' ∧ v = x) := by
    by_contra hE
    apply h
    simp [mckayWormaldDoubleEdgeMultigraph, hE]
  rcases hE with hE | hE
  · exact Or.inr (by simpa [hE.1, hE.2] using hG)
  · have hAdj : G.Adj x' x := (G.adj_comm x x').mp hG
    exact Or.inr (by simpa [hE.1, hE.2] using hAdj)

theorem mckayWormaldDoubleProfileMultigraph_required_eq_multiplicity {n : ℕ}
    (D : SimpleGraph (Fin n)) (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldDoubleProfileMultigraph D) u v =
      (mckayWormaldDoubleProfileMultigraph D).multiplicity u v := by
  classical
  by_cases huv : u = v
  · subst v
    simp [mckayWormaldRequiredCellMultiplicity,
      mckayWormaldDoubleProfileMultigraph, SimpleGraph.irrefl]
  · simp [mckayWormaldRequiredCellMultiplicity,
      mckayWormaldDoubleProfileMultigraph, huv]

theorem mckayWormaldSimpleGraphMultigraph_required_eq_multiplicity {n : ℕ}
    (S : SimpleGraph (Fin n)) (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldSimpleGraphMultigraph S) u v =
      (mckayWormaldSimpleGraphMultigraph S).multiplicity u v := by
  classical
  by_cases huv : u = v
  · subst v
    simp [mckayWormaldRequiredCellMultiplicity,
      mckayWormaldSimpleGraphMultigraph]
  · simp [mckayWormaldRequiredCellMultiplicity,
      mckayWormaldSimpleGraphMultigraph, huv]

theorem mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport {n : ℕ}
    (D G : SimpleGraph (Fin n))
    (hD : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v) :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldLoopedSimpleGraphSupport G) := by
  intro u v h
  by_cases hDuv : D.Adj u v
  · exact Or.inr (hD hDuv)
  · exfalso
    apply h
    simp [mckayWormaldDoubleProfileMultigraph, hDuv]

theorem mckayWormaldSimpleGraphMultigraph_supportedBy_loopedSimpleGraphSupport {n : ℕ}
    (S G : SimpleGraph (Fin n))
    (hS : ∀ ⦃u v : Fin n⦄, S.Adj u v → G.Adj u v) :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldSimpleGraphMultigraph S)
      (mckayWormaldLoopedSimpleGraphSupport G) := by
  intro u v h
  by_cases hSuv : S.Adj u v
  · exact Or.inr (hS hSuv)
  · exfalso
    apply h
    simp [mckayWormaldSimpleGraphMultigraph, hSuv]

theorem mckayWormaldDoubleProfile_add_simpleGraphMultigraph_required_eq {n : ℕ}
    (D S : SimpleGraph (Fin n)) (hdisjoint : Disjoint D S) (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph S)) u v =
      mckayWormaldRequiredCellMultiplicity
        (mckayWormaldFixedProfileMultigraph D S) u v := by
  classical
  by_cases huv : u = v
  · subst v
    simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph,
      mckayWormaldFixedProfileMultigraph, SimpleGraph.irrefl]
  · by_cases hD : D.Adj u v
    · have hS : ¬ S.Adj u v := by
        intro hS
        have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr hdisjoint
        exact (Set.disjoint_left.mp hdisjointEdge
          ((SimpleGraph.mem_edgeSet D).mpr hD))
          ((SimpleGraph.mem_edgeSet S).mpr hS)
      simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph,
        mckayWormaldFixedProfileMultigraph, hD, hS, huv]
    · by_cases hS : S.Adj u v
      · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph,
          mckayWormaldFixedProfileMultigraph, hD, hS, huv]
      · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph,
          mckayWormaldFixedProfileMultigraph, hD, hS, huv]

/-- For disjoint simple graphs `D` and `S`, the graph class with profile `2D + S` is the graph
class with the fixed profile `mckayWormaldFixedProfileMultigraph D S`; the two profiles prescribe
the same cell multiplicities, so the pairings and the simplicity condition outside the support
are unchanged. -/
noncomputable def mckayWormaldGraphClass_doubleProfile_add_simpleGraphMultigraph_equiv
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (D S : SimpleGraph (Fin n)) (hdisjoint : Disjoint D S)
    (k : Fin n → ℕ) :
    mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph S)) k ≃
      mckayWormaldGraphClass L
        (mckayWormaldFixedProfileMultigraph D S) k where
  toFun z := ⟨z.1, by
    constructor
    · intro u v huv
      calc
        mckayWormaldCellMultiplicity k z.1 u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph S)) u v := z.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldFixedProfileMultigraph D S) u v :=
          mckayWormaldDoubleProfile_add_simpleGraphMultigraph_required_eq
            D S hdisjoint u v
    · exact z.2.2⟩
  invFun z := ⟨z.1, by
    constructor
    · intro u v huv
      calc
        mckayWormaldCellMultiplicity k z.1 u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v := z.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph S)) u v :=
          (mckayWormaldDoubleProfile_add_simpleGraphMultigraph_required_eq
            D S hdisjoint u v).symm
    · exact z.2.2⟩
  left_inv z := by
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl

/-- Adding the doubled edge `{x, x'}` (not an edge of `R`) to the profile `2R` gives the profile
`2 (R ⊔ {x, x'})`. -/
theorem mckayWormaldDoubleProfile_add_doubleEdge_required_eq {n : ℕ}
    (R : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x')
    (hRx : ¬ R.Adj x x') (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph R)
          (mckayWormaldDoubleEdgeMultigraph x x')) u v =
      mckayWormaldRequiredCellMultiplicity
        (mckayWormaldDoubleProfileMultigraph
          (R ⊔ SimpleGraph.edge x x')) u v := by
  classical
  by_cases huv : u = v
  · subst v
    have hRloop : ¬ R.Adj u u := R.loopless.irrefl u
    have hzero :
        ¬ ((u = x ∧ u = x') ∨ (u = x' ∧ u = x)) := by
      intro h
      rcases h with h | h
      · exact hne (h.1.symm.trans h.2)
      · exact hne (h.2.symm.trans h.1)
    simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
      hzero]
  · by_cases hE :
        (u = x ∧ v = x') ∨ (u = x' ∧ v = x)
    · by_cases hRuv : R.Adj u v
      · exfalso
        rcases hE with hE | hE
        · exact hRx (by simpa [hE.1, hE.2] using hRuv)
        · have hRvu : R.Adj x' x := by
            simpa [hE.1, hE.2] using hRuv
          exact hRx ((R.adj_comm x' x).mp hRvu)
      · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
          SimpleGraph.sup_adj, SimpleGraph.edge_adj, hRuv, hE, huv]
    · by_cases hRuv : R.Adj u v
      · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
          SimpleGraph.sup_adj, SimpleGraph.edge_adj, hRuv, hE, huv]
      · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
          SimpleGraph.sup_adj, SimpleGraph.edge_adj, hRuv, hE, huv]

/-- Adding the doubled edge `{x, x'}` and then a disjoint simple residual graph `S` to the profile
`2R` gives the combined profile `2 (R ⊔ {x, x'}) + S`. -/
theorem mckayWormaldDoubleProfile_add_doubleEdge_add_simpleGraphMultigraph_required_eq
    {n : ℕ} (R S : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x')
    (hRx : ¬ R.Adj x x')
    (hdisjoint : Disjoint (R ⊔ SimpleGraph.edge x x') S) (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph R)
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleEdgeMultigraph x x')
            (mckayWormaldSimpleGraphMultigraph S))) u v =
      mckayWormaldRequiredCellMultiplicity
        (mckayWormaldFixedProfileMultigraph
          (R ⊔ SimpleGraph.edge x x') S) u v := by
  classical
  by_cases huv : u = v
  · subst v
    have hRloop : ¬ R.Adj u u := R.loopless.irrefl u
    have hSloop : ¬ S.Adj u u := S.loopless.irrefl u
    have hEloup : ¬ (SimpleGraph.edge x x').Adj u u :=
      (SimpleGraph.edge x x').loopless.irrefl u
    have hzero :
        ¬ ((u = x ∧ u = x') ∨ (u = x' ∧ u = x)) := by
      intro h
      rcases h with h | h
      · exact hne (h.1.symm.trans h.2)
      · exact hne (h.2.symm.trans h.1)
    simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
      mckayWormaldSimpleGraphMultigraph, mckayWormaldFixedProfileMultigraph,
      hzero]
  · by_cases hRuv : R.Adj u v
    · have hE : ¬ ((u = x ∧ v = x') ∨ (u = x' ∧ v = x)) := by
        intro hE
        rcases hE with hE | hE
        · exact hRx (by simpa [hE.1, hE.2] using hRuv)
        · have hRvu : R.Adj x' x := by
            simpa [hE.1, hE.2] using hRuv
          exact hRx ((R.adj_comm x' x).mp hRvu)
      have hSuv : ¬ S.Adj u v := by
        intro hSuv
        have hDuv : (R ⊔ SimpleGraph.edge x x').Adj u v := by
          rw [SimpleGraph.sup_adj]
          exact Or.inl hRuv
        have hDmem : s(u, v) ∈ (R ⊔ SimpleGraph.edge x x').edgeSet :=
          (SimpleGraph.mem_edgeSet _).mpr hDuv
        have hSmem : s(u, v) ∈ S.edgeSet := (SimpleGraph.mem_edgeSet _).mpr hSuv
        exact (Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hdisjoint) hDmem) hSmem
      simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
        mckayWormaldSimpleGraphMultigraph, mckayWormaldFixedProfileMultigraph,
        SimpleGraph.sup_adj, SimpleGraph.edge_adj, hRuv, hE, hSuv, huv]
    · by_cases hE : (u = x ∧ v = x') ∨ (u = x' ∧ v = x)
      · have hEadj : (SimpleGraph.edge x x').Adj u v := by
          rw [SimpleGraph.edge_adj]
          exact ⟨hE, huv⟩
        have hSuv : ¬ S.Adj u v := by
          intro hSuv
          have hDuv : (R ⊔ SimpleGraph.edge x x').Adj u v := by
            rw [SimpleGraph.sup_adj]
            exact Or.inr hEadj
          have hDmem : s(u, v) ∈ (R ⊔ SimpleGraph.edge x x').edgeSet :=
            (SimpleGraph.mem_edgeSet _).mpr hDuv
          have hSmem : s(u, v) ∈ S.edgeSet := (SimpleGraph.mem_edgeSet _).mpr hSuv
          exact (Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hdisjoint) hDmem) hSmem
        simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
          mckayWormaldSimpleGraphMultigraph, mckayWormaldFixedProfileMultigraph,
          SimpleGraph.sup_adj, SimpleGraph.edge_adj, hRuv, hE, hSuv, huv]
      · by_cases hSuv : S.Adj u v
        · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
            mckayWormaldSimpleGraphMultigraph, mckayWormaldFixedProfileMultigraph,
            SimpleGraph.sup_adj, SimpleGraph.edge_adj, hRuv, hE, hSuv, huv]
        · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph, mckayWormaldDoubleEdgeMultigraph,
            mckayWormaldSimpleGraphMultigraph, mckayWormaldFixedProfileMultigraph,
            SimpleGraph.sup_adj, SimpleGraph.edge_adj, hRuv, hE, hSuv, huv]

/-- The graph class with profile `2R + 2{x, x'} + S` is the graph class with the fixed profile
of `(R ⊔ {x, x'}, S)`. -/
noncomputable def
    mckayWormaldGraphClass_doubleProfile_add_doubleEdge_add_simpleGraphMultigraph_equiv
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (R S : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x')
    (hRx : ¬ R.Adj x x')
    (hdisjoint : Disjoint (R ⊔ SimpleGraph.edge x x') S)
    (k : Fin n → ℕ) :
    mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph R)
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleEdgeMultigraph x x')
            (mckayWormaldSimpleGraphMultigraph S))) k ≃
      mckayWormaldGraphClass L
        (mckayWormaldFixedProfileMultigraph
          (R ⊔ SimpleGraph.edge x x') S) k where
  toFun z := ⟨z.1, by
    constructor
    · intro u v huv
      calc
        mckayWormaldCellMultiplicity k z.1 u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R)
                (mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleEdgeMultigraph x x')
                  (mckayWormaldSimpleGraphMultigraph S))) u v := z.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldFixedProfileMultigraph
              (R ⊔ SimpleGraph.edge x x') S) u v :=
          mckayWormaldDoubleProfile_add_doubleEdge_add_simpleGraphMultigraph_required_eq
            R S x x' hne hRx hdisjoint u v
    · exact z.2.2⟩
  invFun z := ⟨z.1, by
    constructor
    · intro u v huv
      calc
        mckayWormaldCellMultiplicity k z.1 u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph
                (R ⊔ SimpleGraph.edge x x') S) u v := z.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph R)
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleEdgeMultigraph x x')
                (mckayWormaldSimpleGraphMultigraph S))) u v :=
          (mckayWormaldDoubleProfile_add_doubleEdge_add_simpleGraphMultigraph_required_eq
            R S x x' hne hRx hdisjoint u v).symm
    · exact z.2.2⟩
  left_inv z := by
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl

/-- The graph class with profile `2R + 2{x, x'}` is the graph class with profile
`2 (R ⊔ {x, x'})`. -/
noncomputable def mckayWormaldGraphClass_doubleProfile_add_doubleEdge_equiv {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (R : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x')
    (hRx : ¬ R.Adj x x') (k : Fin n → ℕ) :
    mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph R)
          (mckayWormaldDoubleEdgeMultigraph x x')) k ≃
      mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph
          (R ⊔ SimpleGraph.edge x x')) k where
  toFun z := ⟨z.1, by
    constructor
    · intro u v huv
      calc
        mckayWormaldCellMultiplicity k z.1 u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph R)
                (mckayWormaldDoubleEdgeMultigraph x x')) u v := z.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldDoubleProfileMultigraph
              (R ⊔ SimpleGraph.edge x x')) u v :=
          mckayWormaldDoubleProfile_add_doubleEdge_required_eq
            R x x' hne hRx u v
    · exact z.2.2⟩
  invFun z := ⟨z.1, by
    constructor
    · intro u v huv
      calc
        mckayWormaldCellMultiplicity k z.1 u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldDoubleProfileMultigraph
                (R ⊔ SimpleGraph.edge x x')) u v := z.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph R)
              (mckayWormaldDoubleEdgeMultigraph x x')) u v :=
          (mckayWormaldDoubleProfile_add_doubleEdge_required_eq
            R x x' hne hRx u v).symm
    · exact z.2.2⟩
  left_inv z := by
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl

/-- The fixed profile of `(D, S)` is supported by the looped support of `G` whenever both `D` and
`S` are subgraphs of `G`. -/
theorem mckayWormaldFixedProfileMultigraph_supportedBy_loopedSimpleGraphSupport
    {n : ℕ} (D S G : SimpleGraph (Fin n))
    (hD : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (hS : ∀ ⦃u v : Fin n⦄, S.Adj u v → G.Adj u v) :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldFixedProfileMultigraph D S)
      (mckayWormaldLoopedSimpleGraphSupport G) := by
  intro u v h
  by_cases hDuv : D.Adj u v
  · exact Or.inr (hD hDuv)
  · by_cases hSuv : S.Adj u v
    · exact Or.inr (hS hSuv)
    · exfalso
      apply h
      simp [mckayWormaldFixedProfileMultigraph, hDuv, hSuv]

/-- In the graph class with looped support `G ⊇ D` and profile `2D`, the cell multiplicity of a
pairing is two on the edges of `D`, one on the edges of its single-link graph, and zero
elsewhere. -/
theorem mckayWormaldGraphClass_doubleProfile_residualProfile
    {n d : ℕ}
    (G D : SimpleGraph (Fin n))
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport G)
      (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d)) :
    ∀ u v : Fin n,
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
        if D.Adj u v then 2 else
          if (mckayWormaldSingleLinkGraph
            (mckayWormaldConstantDegreePairing p.1)).Adj u v then 1 else 0 := by
  intro u v
  let q := mckayWormaldConstantDegreePairing p.1
  let S := mckayWormaldSingleLinkGraph q
  have hcell :
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
        pairingCellMultiplicity q u v := by
    simpa [q] using mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v
  by_cases hD : D.Adj u v
  · have hG : G.Adj u v := hDG hD
    have hp := p.2.1 u v (Or.inr hG)
    have hpair :
        pairingCellMultiplicity q u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldDoubleProfileMultigraph D) u v :=
      hcell.symm.trans hp
    have hne : u ≠ v := SimpleGraph.ne_of_adj D hD
    have hcell' :
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 2 := by
      have htmp := hcell
      rw [hpair] at htmp
      simpa [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldDoubleProfileMultigraph, hD, hne] using htmp
    simpa [hD, S, q] using hcell'
  · by_cases huv : u = v
    · subst v
      have hp := p.2.1 u u (Or.inl rfl)
      have hzero :
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u u = 0 := by
        simpa [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldDoubleProfileMultigraph, D.loopless.irrefl] using hp
      simpa [hD, S, q, D.loopless.irrefl, S.loopless.irrefl] using hzero
    · by_cases hG : G.Adj u v
      · have hp := p.2.1 u v (Or.inr hG)
        have hpair :
            pairingCellMultiplicity q u v =
              mckayWormaldRequiredCellMultiplicity
                (mckayWormaldDoubleProfileMultigraph D) u v :=
          hcell.symm.trans hp
        have hzero : pairingCellMultiplicity q u v = 0 := by
          simpa [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldDoubleProfileMultigraph, hD] using hpair
        have hS : ¬ S.Adj u v := by
          intro hS
          have hone :=
            (mckayWormaldSingleLinkGraph_adj_iff q u v).mp hS |>.2
          omega
        have hcell' :
            mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 0 :=
          hcell.trans hzero
        simpa [hD, hS, S, q] using hcell'
      · have hL0 :
            ¬ (mckayWormaldLoopedSimpleGraphSupport G).Adj u v := by
          intro hL
          rcases hL with huv' | hG'
          · exact huv huv'
          · exact hG hG'
        have hbound := p.2.2 u v hL0
        rw [hcell] at hbound
        by_cases hS : S.Adj u v
        · have hone :=
              (mckayWormaldSingleLinkGraph_adj_iff q u v).mp hS |>.2
          have hcell' :
              mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 1 :=
            hcell.trans hone
          simpa [hD, hS, S, q] using hcell'
        · have hneone : pairingCellMultiplicity q u v ≠ 1 := by
            intro hone
            apply hS
            exact (mckayWormaldSingleLinkGraph_adj_iff q u v).mpr ⟨huv, hone⟩
          have hzero : pairingCellMultiplicity q u v = 0 := by
            omega
          have hcell' :
              mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 0 :=
            hcell.trans hzero
          simpa [hD, hS, S, q] using hcell'

/-- The single-link graph of a pairing in the graph class with looped support `G` and profile `2D`
is disjoint from `G`. -/
theorem mckayWormaldGraphClass_doubleProfile_residual_disjoint
    {n d : ℕ}
    (G D : SimpleGraph (Fin n))
    (p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport G)
      (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d)) :
    Disjoint G
      (mckayWormaldSingleLinkGraph
        (mckayWormaldConstantDegreePairing p.1)) := by
  rw [← SimpleGraph.disjoint_edgeSet]
  refine Set.disjoint_left.2 ?_
  intro e heG heS
  rcases e with ⟨u, v⟩
  have hG : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp heG
  have hS :
      (mckayWormaldSingleLinkGraph
        (mckayWormaldConstantDegreePairing p.1)).Adj u v :=
    (SimpleGraph.mem_edgeSet _).mp heS
  have hmult :=
    (mckayWormaldSingleLinkGraph_adj_iff
      (mckayWormaldConstantDegreePairing p.1) u v).mp hS |>.2
  have hL :
      (mckayWormaldLoopedSimpleGraphSupport G).Adj u v := Or.inr hG
  have hp := p.2.1 u v hL
  have hcell := mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v
  have hcell_one :
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 1 :=
    hcell.trans hmult
  have hne : u ≠ v :=
    SimpleGraph.ne_of_adj
      (mckayWormaldSingleLinkGraph
        (mckayWormaldConstantDegreePairing p.1)) hS
  by_cases hD : D.Adj u v
  · have htwo :
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 2 := by
      simpa [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldDoubleProfileMultigraph, hD, hne] using hp
    omega
  · have hzero :
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 0 := by
      simpa [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldDoubleProfileMultigraph, hD] using hp
    omega

/-- Reindexing a pairing of the graph class with looped support `G ⊇ D` and profile `2D` by its
single-link graph `S` (disjoint from `G`): the same pairing lies in the complete-support class
with the fixed profile of `(D, S)`. -/
noncomputable def mckayWormaldGraphClass_doubleProfile_to_fixedProfile {n d : ℕ}
    (G D : SimpleGraph (Fin n))
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport G)
      (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d)) :
    Σ S : {S : SimpleGraph (Fin n) // Disjoint G S},
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D S.1) (fun _ : Fin n => d) := by
  let q := mckayWormaldConstantDegreePairing p.1
  let S := mckayWormaldSingleLinkGraph q
  have hdisjoint : Disjoint G S :=
    mckayWormaldGraphClass_doubleProfile_residual_disjoint G D p
  have hprofile :
      ∀ u v : Fin n,
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
          if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    simpa [q, S] using
      mckayWormaldGraphClass_doubleProfile_residualProfile G D hDG p u v
  have hclass :
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D S) (fun _ : Fin n => d) := by
    refine ⟨p.1, ?_⟩
    constructor
    · intro u v huv
      have h := hprofile u v
      rw [h]
      by_cases huv' : u = v
      · subst v
        simp [mckayWormaldFixedProfileMultigraph,
          mckayWormaldRequiredCellMultiplicity]
      · simp [mckayWormaldFixedProfileMultigraph,
          mckayWormaldRequiredCellMultiplicity, huv']
    · intro u v huv
      exact (huv trivial).elim
  exact ⟨⟨S, hdisjoint⟩, hclass⟩

/-- The inverse of `mckayWormaldGraphClass_doubleProfile_to_fixedProfile`: a pairing in the
complete-support class with fixed profile `(D, S)`, for `S` disjoint from `G`, lies in the class
with looped support `G` and profile `2D`. -/
noncomputable def mckayWormaldGraphClass_fixedProfile_to_doubleProfile {n d : ℕ}
    (G D : SimpleGraph (Fin n))
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (z : Σ S : {S : SimpleGraph (Fin n) // Disjoint G S},
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D S.1) (fun _ : Fin n => d)) :
    mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport G)
      (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d) := by
  let S := z.1.1
  let q := z.2.1
  have hclass :
      mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport G)
        (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d) := by
    refine ⟨q, ?_⟩
    constructor
    · intro u v huv
      have hprofile :
          mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldDoubleProfileMultigraph D) u v := by
        by_cases huv' : u = v
        · subst v
          simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldDoubleProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity]
        · have hne : u ≠ v := huv'
          have hG : G.Adj u v := by
            rcases huv with huv | hG
            · exact (huv' huv).elim
            · exact hG
          have hS : ¬ S.Adj u v := by
            intro hS
            have hdisjointEdge : Disjoint G.edgeSet S.edgeSet :=
              SimpleGraph.disjoint_edgeSet.mpr z.1.2
            exact (Set.disjoint_left.mp hdisjointEdge
              ((SimpleGraph.mem_edgeSet G).mpr hG))
              ((SimpleGraph.mem_edgeSet S).mpr hS)
          by_cases hD : D.Adj u v
          · simp [mckayWormaldFixedProfileMultigraph,
              mckayWormaldDoubleProfileMultigraph,
              mckayWormaldRequiredCellMultiplicity, hD, hne]
          · simp [mckayWormaldFixedProfileMultigraph,
              mckayWormaldDoubleProfileMultigraph,
              mckayWormaldRequiredCellMultiplicity, hD, hS, hne]
      calc
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) q u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v :=
          z.2.2.1 u v trivial
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldDoubleProfileMultigraph D) u v := hprofile
    · intro u v huv
      have hfixed :
          mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v ≤ 1 := by
        have hne : u ≠ v := by
          intro huv'
          subst v
          exact huv (Or.inl rfl)
        have hD : ¬ D.Adj u v := by
          intro hD
          exact huv (Or.inr (hDG hD))
        by_cases hS : S.Adj u v
        · simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity, hD, hS, hne]
        · simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity, hD, hS, hne]
      calc
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) q u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v :=
          z.2.2.1 u v trivial
        _ ≤ 1 := hfixed
  exact hclass

/-- The graph class with looped support `G ⊇ D` and profile `2D` is equivalent to the disjoint
union, over simple graphs `S` disjoint from `G`, of the complete-support classes with fixed
profile `(D, S)`. -/
noncomputable def mckayWormaldGraphClass_doubleProfile_fixedProfileEquiv {n d : ℕ}
    (G D : SimpleGraph (Fin n))
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v) :
    mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport G)
        (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d) ≃
      Σ S : {S : SimpleGraph (Fin n) // Disjoint G S},
        mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
          (mckayWormaldFixedProfileMultigraph D S.1) (fun _ : Fin n => d) where
  toFun := mckayWormaldGraphClass_doubleProfile_to_fixedProfile G D hDG
  invFun := mckayWormaldGraphClass_fixedProfile_to_doubleProfile G D hDG
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rcases z with ⟨⟨S, hSG⟩, z⟩
    let q := z.1
    have hgraph :
        mckayWormaldSingleLinkGraph
            (mckayWormaldConstantDegreePairing q) = S := by
      apply SimpleGraph.ext
      funext u v
      apply propext
      have hpair :
          pairingCellMultiplicity
              (mckayWormaldConstantDegreePairing q) u v =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v := by
        calc
          pairingCellMultiplicity
              (mckayWormaldConstantDegreePairing q) u v =
              mckayWormaldCellMultiplicity (fun _ : Fin n => d) q u v :=
            (mckayWormaldConstantDegreeCellMultiplicity_eq q u v).symm
          _ = mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v :=
            z.2.1 u v trivial
      rw [mckayWormaldSingleLinkGraph_adj_iff]
      constructor
      · rintro ⟨hne, hone⟩
        rw [hpair] at hone
        by_cases hD : D.Adj u v
        · simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity, hD, hne] at hone
        · by_cases hS : S.Adj u v
          · exact hS
          · simp [mckayWormaldFixedProfileMultigraph,
              mckayWormaldRequiredCellMultiplicity, hD, hS, hne] at hone
      · intro hS
        have hD : ¬ D.Adj u v := by
          intro hD
          have hG : G.Adj u v := hDG hD
          have hdisjointEdge : Disjoint G.edgeSet S.edgeSet :=
            SimpleGraph.disjoint_edgeSet.mpr hSG
          exact (Set.disjoint_left.mp hdisjointEdge
            ((SimpleGraph.mem_edgeSet G).mpr hG))
            ((SimpleGraph.mem_edgeSet _).mpr hS)
        have hne : u ≠ v := SimpleGraph.ne_of_adj S hS
        refine ⟨hne, ?_⟩
        rw [hpair]
        simp [mckayWormaldFixedProfileMultigraph,
          mckayWormaldRequiredCellMultiplicity, hD, hS, hne]
    have hres :
        (mckayWormaldGraphClass_doubleProfile_to_fixedProfile G D hDG
          (mckayWormaldGraphClass_fixedProfile_to_doubleProfile G D hDG
            ⟨⟨S, hSG⟩, z⟩)).1.1 = S := by
      change mckayWormaldSingleLinkGraph
          (mckayWormaldConstantDegreePairing q) = S
      exact hgraph
    apply Sigma.ext
    · apply Subtype.ext
      exact hgraph
    · apply (Subtype.heq_iff_coe_eq ?_).2
      · apply Subtype.ext
        rfl
      · intro r
        rw [hres]

/-- For a class index `i` with no loops, no triple links and `|E(D)|` double links, the graph class
with looped support `G ⊇ D` and profile `2D` is equivalent to the disjoint union, over `S`
disjoint from `G`, of the fibres `mckayWormaldDoubleLinkSingleLinkFiber i D S` of configurations
with double-link graph `D` and single-link graph `S`. -/
noncomputable def mckayWormaldGraphClass_doubleProfile_fiberSigmaEquiv {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (G D : SimpleGraph (Fin n))
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport G)
        (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d) ≃
      Σ S : {S : SimpleGraph (Fin n) // Disjoint G S},
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1 := by
  exact (mckayWormaldGraphClass_doubleProfile_fixedProfileEquiv G D hDG).trans
    (Equiv.sigmaCongrRight fun S =>
      mckayWormaldGraphClass_fixedProfileEquiv i D S.1 hiell hidouble hit (by
        rw [← SimpleGraph.disjoint_edgeSet]
        refine Set.disjoint_left.2 ?_
        intro e heD heS
        rcases e with ⟨u, v⟩
        have hD : D.Adj u v := (SimpleGraph.mem_edgeSet D).mp heD
        have hG : G.Adj u v := hDG hD
        have hGS : Disjoint G.edgeSet S.1.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr S.2
        exact (Set.disjoint_left.mp hGS
          ((SimpleGraph.mem_edgeSet G).mpr hG))
          heS))

/-- Cardinality form of `mckayWormaldGraphClass_doubleProfile_fiberSigmaEquiv`: the size of the
graph class is the sum over `S` of the fibre sizes. -/
theorem mckayWormaldGraphClass_doubleProfile_card_eq_sum_fiber_card {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (G D : SimpleGraph (Fin n))
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport G)
          (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d)) =
      ∑ S : {S : SimpleGraph (Fin n) // Disjoint G S},
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) := by
  have hcard := Fintype.card_congr
    (mckayWormaldGraphClass_doubleProfile_fiberSigmaEquiv
      i G D hDG hiell hidouble hit)
  simpa only [Fintype.card_sigma] using hcard

/-- The sum over the graph class of `∑_v deg(v)²`, where `deg` is the double-link degree, equals
   the sum over `S` of the fibre size times `∑_v (deg_D v)²`.  The degree-square statistic is kept
   exactly, not replaced by a uniform bound. -/
theorem mckayWormaldGraphClass_doubleProfile_degreeSquare_sum_eq_sum_fiber_degreeSquare
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (G D : SimpleGraph (Fin n))
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ p : mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport G)
        (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d),
      ∑ v : Fin n,
        (mckayWormaldDoubleLinkCellDegree
          (mckayWormaldConstantDegreePairing p.1) v)^2) =
      ∑ S : {S : SimpleGraph (Fin n) // Disjoint G S},
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) *
          ∑ v : Fin n, (D.degree v)^2 := by
  have hdoubleGraph : ∀ p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport G)
      (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d),
      mckayWormaldDoubleLinkGraph
          (mckayWormaldConstantDegreePairing p.1) = D := by
    intro p
    have hcell : ∀ u v : Fin n,
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
          pairingCellMultiplicity
            (mckayWormaldConstantDegreePairing p.1) u v := by
      intro u v
      simpa using mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v
    apply SimpleGraph.ext
    funext u v
    apply propext
    rw [mckayWormaldDoubleLinkGraph_adj_iff]
    constructor
    · rintro ⟨hne, htwo⟩
      by_contra hD
      by_cases hG : G.Adj u v
      · have hExact := p.2.1 u v (Or.inr hG)
        have hzero :
            mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 0 := by
          simpa [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldDoubleProfileMultigraph, hD, hne] using hExact
        have hzero' :
            pairingCellMultiplicity
              (mckayWormaldConstantDegreePairing p.1) u v = 0 :=
          (hcell u v).symm.trans hzero
        omega
      · have hL : ¬ (mckayWormaldLoopedSimpleGraphSupport G).Adj u v := by
          intro hL
          change (u = v ∨ G.Adj u v) at hL
          rcases hL with huv | hG'
          · exact hne huv
          · exact hG hG'
        have hsimple := p.2.2 u v hL
        rw [hcell u v] at hsimple
        omega
    · intro hD
      have hne : u ≠ v := SimpleGraph.ne_of_adj D hD
      have hExact := p.2.1 u v (Or.inr (hDG hD))
      have htwo :
          pairingCellMultiplicity
            (mckayWormaldConstantDegreePairing p.1) u v = 2 :=
        (hcell u v).symm.trans (by
          simpa [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldDoubleProfileMultigraph, hD, hne] using hExact)
      exact ⟨hne, htwo⟩
  have hdegree : ∀ (p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport G)
      (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d))
      (v : Fin n),
      mckayWormaldDoubleLinkCellDegree
          (mckayWormaldConstantDegreePairing p.1) v = D.degree v := by
    intro p v
    rw [← mckayWormaldDoubleLinkGraph_degree_eq_cellDegree
      (mckayWormaldConstantDegreePairing p.1),
      hdoubleGraph p]
  have hsum :
      (∑ p : mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport G)
          (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d),
        ∑ v : Fin n,
          (mckayWormaldDoubleLinkCellDegree
            (mckayWormaldConstantDegreePairing p.1) v)^2) =
        ∑ z : (Σ S : {S : SimpleGraph (Fin n) // Disjoint G S},
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1),
          ∑ v : Fin n, (D.degree v)^2 := by
    apply Fintype.sum_equiv
      (mckayWormaldGraphClass_doubleProfile_fiberSigmaEquiv
        i G D hDG hiell hidouble hit)
    intro p
    apply Finset.sum_congr rfl
    intro v hv
    rw [hdegree p v]
  rw [hsum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S hS
  change (∑ _q : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
      ∑ v : Fin n, (D.degree v)^2) =
    Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) *
      ∑ v : Fin n, (D.degree v)^2
  simp

/-- When the looped support is `D` itself, the graph class with profile `2D` has the same size as
   the fibre `mckayWormaldDoubleLinkFiber i D` of configurations with double-link graph `D`. -/
theorem mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport D)
          (mckayWormaldDoubleProfileMultigraph D) (fun _ : Fin n => d)) =
      Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
  let e :
      (Σ S : {S : SimpleGraph (Fin n) // Disjoint D S},
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1) ≃
      (Σ S : SimpleGraph (Fin n),
        mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z =>
        ⟨⟨z.1, mckayWormaldDoubleLinkSingleLinkFiber_disjoint
          i D z.1 z.2⟩, z.2⟩
      left_inv := by
        rintro ⟨⟨S, hS⟩, p⟩
        rfl
      right_inv := by
        rintro ⟨S, p⟩
        rfl }
  have hsource := Fintype.card_congr
    (mckayWormaldGraphClass_doubleProfile_fiberSigmaEquiv
      i D D (by
        intro u v hD
        exact hD) hiell hidouble hit)
  have hsumSigma :
      Fintype.card
          (Σ S : SimpleGraph (Fin n),
            mckayWormaldDoubleLinkSingleLinkFiber i D S) =
        Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
    rw [Fintype.card_sigma]
    exact (mckayWormaldDoubleLinkFiber_card_eq_sum_singleLinkFibers i D).symm
  exact hsource.trans ((Fintype.card_congr e).trans hsumSigma)

/-- The sum of two multigraphs supported by `L` is supported by `L`. -/
theorem mckayWormaldMultigraphAdd_supportedBy
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (H J : MckayWormaldMultigraph (Fin n))
    (hH : mckayWormaldMultigraphSupportedBy H L)
    (hJ : mckayWormaldMultigraphSupportedBy J L) :
    mckayWormaldMultigraphSupportedBy (mckayWormaldMultigraphAdd H J) L := by
  intro u v h
  by_contra hL
  apply h
  simp only [mckayWormaldMultigraphAdd] at h
  have hHzero : H.multiplicity u v = 0 := by
    by_contra hH'
    exact hL (hH hH')
  have hJzero : J.multiplicity u v = 0 := by
    by_contra hJ'
    exact hL (hJ hJ')
  omega

end
end
end Games.FeigeKilian
