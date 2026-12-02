import Games.FeigeKilian.McKayWormald.FixedD.ProfileGraphClass
import Games.FeigeKilian.McKayWormald.FixedD.EdgeDeletion
import Games.FeigeKilian.McKayWormald.SparseSupport

/-!
# McKay–Wormald: adding one edge to a fixed profile

When an absent single-link edge `xx'` is restored to the profile `(D, T)`, the required
multigraph becomes `H + J`, where `H` is the profile multigraph of `(D, T)` and `J` the one-edge
multigraph on `xx'`. This file proves that the required cell multiplicities of `H + J` are those
of the profile `(D, T ⊔ xx')`, and transports the corresponding graph class to the fixed
double-link/single-link fiber `mckayWormaldDoubleLinkSingleLinkFiber i D (T ⊔ xx')`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The multigraph with multiplicity `1` on the unordered pair `{x, x'}` and `0` elsewhere. -/
def mckayWormaldSingleEdgeMultigraph {n : ℕ} (x x' : Fin n) :
    MckayWormaldMultigraph (Fin n) where
  multiplicity u v :=
    if (u = x ∧ v = x') ∨ (u = x' ∧ v = x) then 1 else 0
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

theorem mckayWormaldSingleEdgeMultigraph_required_eq_multiplicity {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldSingleEdgeMultigraph x x') u v =
      (mckayWormaldSingleEdgeMultigraph x x').multiplicity u v := by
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
      mckayWormaldSingleEdgeMultigraph, hzero]
  · simp [mckayWormaldRequiredCellMultiplicity,
      mckayWormaldSingleEdgeMultigraph, huv]

theorem mckayWormaldSingleEdgeMultigraph_adj_iff {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') (u v : Fin n) :
    (SimpleGraph.edge x x').Adj u v ↔
      (u = x ∧ v = x') ∨ (u = x' ∧ v = x) := by
  rw [SimpleGraph.edge_adj]
  constructor
  · rintro ⟨hdir, hneuv⟩
    rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · intro h
    rcases h with h | h
    · exact ⟨Or.inl h, by simpa [h.1, h.2] using hne⟩
    · exact ⟨Or.inr h, by simpa [h.1, h.2] using hne.symm⟩

theorem mckayWormaldSingleEdgeMultigraph_loopCount_eq_zero {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') :
    mckayWormaldMultigraphLoopCount (mckayWormaldSingleEdgeMultigraph x x') = 0 := by
  unfold mckayWormaldMultigraphLoopCount
  apply Finset.sum_eq_zero
  intro v hv
  have hzero :
      ¬ ((v = x ∧ v = x') ∨ (v = x' ∧ v = x)) := by
    intro h
    rcases h with h | h
    · exact hne (h.1.symm.trans h.2)
    · exact hne (h.2.symm.trans h.1)
  simp [mckayWormaldSingleEdgeMultigraph, hzero]

theorem mckayWormaldSingleEdgeMultigraph_edgeCount_eq_one {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') :
    mckayWormaldMultigraphEdgeCount (mckayWormaldSingleEdgeMultigraph x x') = 1 := by
  have hordered : ∀ (a b : Fin n), a < b →
      mckayWormaldMultigraphEdgeCount (mckayWormaldSingleEdgeMultigraph a b) = 1 := by
    intro a b hab
    unfold mckayWormaldMultigraphEdgeCount
    have hloop :
        ∑ v : Fin n,
            (mckayWormaldSingleEdgeMultigraph a b).multiplicity v v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hzero :
          ¬ ((v = a ∧ v = b) ∨ (v = b ∧ v = a)) := by
        intro h
        rcases h with h | h
        · exact (ne_of_lt hab) (h.1.symm.trans h.2)
        · exact (ne_of_lt hab) (h.2.symm.trans h.1)
      simp [mckayWormaldSingleEdgeMultigraph, hzero]
    rw [hloop]
    have hsum :
        (∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
          (mckayWormaldSingleEdgeMultigraph a b).multiplicity u v) = 1 := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [mckayWormaldSingleEdgeMultigraph, (ne_of_lt hab)]
        · intro c hc hcb
          simp [mckayWormaldSingleEdgeMultigraph, hcb, (ne_of_lt hab)]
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
          simp [mckayWormaldSingleEdgeMultigraph, Ne.symm (ne_of_lt hab), hva]
        · rw [Finset.sum_eq_zero]
          intro v hv
          simp [mckayWormaldSingleEdgeMultigraph, hca, hcb]
      · intro hnot
        exact (hnot (Finset.mem_univ a)).elim
    simpa using hsum
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered x x' h
  · have hswap_count :
        mckayWormaldMultigraphEdgeCount (mckayWormaldSingleEdgeMultigraph x x') =
          mckayWormaldMultigraphEdgeCount (mckayWormaldSingleEdgeMultigraph x' x) := by
      simp [mckayWormaldMultigraphEdgeCount, mckayWormaldSingleEdgeMultigraph,
        or_comm, and_comm]
    rw [hswap_count]
    exact hordered x' x h

theorem mckayWormaldSingleEdgeMultigraph_degree_eq {n : ℕ}
    (x x' : Fin n) (hne : x ≠ x') (v : Fin n) :
    mckayWormaldMultigraphDegree (mckayWormaldSingleEdgeMultigraph x x') v =
      (if v = x then 1 else if v = x' then 1 else 0) := by
  unfold mckayWormaldMultigraphDegree
  by_cases hvx : v = x
  · subst v
    have hloop :
        (mckayWormaldSingleEdgeMultigraph x x').multiplicity x x = 0 := by
      simp [mckayWormaldSingleEdgeMultigraph, hne]
    have hsum :
        ∑ u ∈ (Finset.univ.erase x),
          (mckayWormaldSingleEdgeMultigraph x x').multiplicity x u = 1 := by
      rw [Finset.sum_eq_single x']
      · simp [mckayWormaldSingleEdgeMultigraph, hne]
      · intro u hu hux'
        simp [mckayWormaldSingleEdgeMultigraph, hux', hne]
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)).elim
    simp [hloop, hsum]
  · by_cases hvx' : v = x'
    · subst v
      have hloop :
          (mckayWormaldSingleEdgeMultigraph x x').multiplicity x' x' = 0 := by
        simp [mckayWormaldSingleEdgeMultigraph, Ne.symm hne]
      have hsum :
          ∑ u ∈ (Finset.univ.erase x'),
            (mckayWormaldSingleEdgeMultigraph x x').multiplicity x' u = 1 := by
        rw [Finset.sum_eq_single x]
        · simp [mckayWormaldSingleEdgeMultigraph, hne]
        · intro u hu hux
          simp [mckayWormaldSingleEdgeMultigraph, hux, Ne.symm hne]
        · intro hnot
          exact (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
      simp [hloop, hsum]
    · have hloop :
          (mckayWormaldSingleEdgeMultigraph x x').multiplicity v v = 0 := by
        simp [mckayWormaldSingleEdgeMultigraph, hvx, hvx']
      have hsum :
          ∑ u ∈ (Finset.univ.erase v),
            (mckayWormaldSingleEdgeMultigraph x x').multiplicity v u = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        simp [mckayWormaldSingleEdgeMultigraph, hvx, hvx']
      simp [hloop, hsum, hvx, hvx']

theorem mckayWormaldSingleEdgeMultigraph_supportedBy_loopedSimpleGraphSupport {n : ℕ}
    (G : SimpleGraph (Fin n)) (x x' : Fin n) (hG : G.Adj x x') :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldSingleEdgeMultigraph x x')
      (mckayWormaldLoopedSimpleGraphSupport G) := by
  intro u v h
  have hE : (u = x ∧ v = x') ∨ (u = x' ∧ v = x) := by
    by_contra hE
    apply h
    simp [mckayWormaldSingleEdgeMultigraph, hE]
  rcases hE with hE | hE
  · have hAdj : G.Adj x x' := hG
    exact Or.inr (by simpa [hE.1, hE.2] using hAdj)
  · have hAdj : G.Adj x' x := (G.adj_comm x x').mp hG
    exact Or.inr (by simpa [hE.1, hE.2] using hAdj)

/-- For distinct `x, x'` joined neither in `D` nor in `T`, with `D, T` disjoint, adding the
one-edge multigraph on `xx'` to the profile `(D, T)` gives the required cell multiplicities of
the profile `(D, T ⊔ xx')`. -/
theorem mckayWormaldFixedProfile_add_singleEdge_required_eq {n : ℕ}
    (D T : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') (hTx : ¬ T.Adj x x')
    (hDT : Disjoint D T) (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity
        (mckayWormaldMultigraphAdd
          (mckayWormaldFixedProfileMultigraph D T)
          (mckayWormaldSingleEdgeMultigraph x x')) u v =
      mckayWormaldRequiredCellMultiplicity
        (mckayWormaldFixedProfileMultigraph
          D (T ⊔ SimpleGraph.edge x x')) u v := by
  classical
  by_cases huv : u = v
  · subst v
    have hDloop : ¬ D.Adj u u := D.loopless.irrefl u
    have hTloop : ¬ T.Adj u u := T.loopless.irrefl u
    have hEzero :
        ¬ ((u = x ∧ u = x') ∨ (u = x' ∧ u = x)) := by
      intro h
      rcases h with h | h
      · exact hne (h.1.symm.trans h.2)
      · exact hne (h.2.symm.trans h.1)
    simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      mckayWormaldFixedProfileMultigraph, mckayWormaldSingleEdgeMultigraph,
      hEzero, SimpleGraph.irrefl]
  · have hDsymm : ∀ {a b : Fin n}, D.Adj a b → D.Adj b a :=
      fun {a b} h => (D.adj_comm a b).mp h
    have hTsymm : ∀ {a b : Fin n}, T.Adj a b → T.Adj b a :=
      fun {a b} h => (T.adj_comm a b).mp h
    by_cases hDuv : D.Adj u v
    · have hDTuv : ¬ T.Adj u v := by
        intro hTuv
        have hdisjointEdge : Disjoint D.edgeSet T.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr hDT
        exact (Set.disjoint_left.mp hdisjointEdge
          ((SimpleGraph.mem_edgeSet D).mpr hDuv))
          ((SimpleGraph.mem_edgeSet T).mpr hTuv)
      have hEuv : ¬ ((u = x ∧ v = x') ∨ (u = x' ∧ v = x)) := by
        intro hE
        have hEx : (SimpleGraph.edge x x').Adj u v :=
          (mckayWormaldSingleEdgeMultigraph_adj_iff x x' hne u v).mpr hE
        rw [SimpleGraph.edge_adj] at hEx
        rcases hEx.1 with hdir | hdir
        · have hDxx' : D.Adj x x' := by simpa [hdir.1, hdir.2] using hDuv
          exact hDx hDxx'
        · have hDx'x : D.Adj x' x := by simpa [hdir.1, hdir.2] using hDuv
          exact hDx ((D.adj_comm x x').mpr hDx'x)
      simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        mckayWormaldFixedProfileMultigraph, mckayWormaldSingleEdgeMultigraph,
        hDuv, hEuv, huv]
    · by_cases hTuv : T.Adj u v
      · have hEuv : ¬ ((u = x ∧ v = x') ∨ (u = x' ∧ v = x)) := by
          intro hE
          have hEx : (SimpleGraph.edge x x').Adj u v :=
            (mckayWormaldSingleEdgeMultigraph_adj_iff x x' hne u v).mpr hE
          rw [SimpleGraph.edge_adj] at hEx
          rcases hEx.1 with hdir | hdir
          · have hTxx' : T.Adj x x' := by simpa [hdir.1, hdir.2] using hTuv
            exact hTx hTxx'
          · have hTx'x : T.Adj x' x := by simpa [hdir.1, hdir.2] using hTuv
            exact hTx ((T.adj_comm x x').mpr hTx'x)
        simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldFixedProfileMultigraph, mckayWormaldSingleEdgeMultigraph,
          hDuv, hTuv, hEuv, huv]
      · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
          mckayWormaldFixedProfileMultigraph, mckayWormaldSingleEdgeMultigraph,
          hDuv, hTuv, SimpleGraph.sup_adj,
          mckayWormaldSingleEdgeMultigraph_adj_iff x x' hne, huv]

/-- The graph class of the profile `(D, T)` plus the edge `xx'` is equivalent to the fixed
`(D, T ⊔ xx')` fiber of a class with no loops, no triple links and `|E(D)|` double links. -/
noncomputable def mckayWormaldGraphClass_add_singleEdge_fixedProfileEquiv {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D T : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') (hTx : ¬ T.Adj x x')
    (hDT : Disjoint D T) :
    mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldMultigraphAdd
          (mckayWormaldFixedProfileMultigraph D T)
          (mckayWormaldSingleEdgeMultigraph x x')) (fun _ : Fin n => d) ≃
      mckayWormaldDoubleLinkSingleLinkFiber i D
        (T ⊔ SimpleGraph.edge x x') := by
  classical
  have hreq : ∀ u v : Fin n,
      mckayWormaldRequiredCellMultiplicity
          (mckayWormaldMultigraphAdd
            (mckayWormaldFixedProfileMultigraph D T)
            (mckayWormaldSingleEdgeMultigraph x x')) u v =
        mckayWormaldRequiredCellMultiplicity
          (mckayWormaldFixedProfileMultigraph
            D (T ⊔ SimpleGraph.edge x x')) u v := by
    intro u v
    exact mckayWormaldFixedProfile_add_singleEdge_required_eq
      D T x x' hne hDx hTx hDT u v
  let eProfile :
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
          (mckayWormaldMultigraphAdd
            (mckayWormaldFixedProfileMultigraph D T)
            (mckayWormaldSingleEdgeMultigraph x x')) (fun _ : Fin n => d) ≃
        mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
          (mckayWormaldFixedProfileMultigraph
            D (T ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) :=
    { toFun := fun z =>
        ⟨z.1, by
          constructor
          · intro u v huv
            exact (z.2.1 u v huv).trans (hreq u v)
          · intro u v huv
            exact huv.elim (by trivial)⟩
      invFun := fun z =>
        ⟨z.1, by
          constructor
          · intro u v huv
            exact (z.2.1 u v huv).trans (hreq u v).symm
          · intro u v huv
            exact huv.elim (by trivial)⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  exact eProfile.trans
    (mckayWormaldGraphClass_fixedProfileEquiv i D
      (T ⊔ SimpleGraph.edge x x') hiell hidouble hit
      (mckayWormaldCleanResidualGraph_disjoint_edge D T x x' hDT hDx))

end
end
end Games.FeigeKilian
