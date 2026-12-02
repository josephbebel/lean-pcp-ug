import Games.FeigeKilian.McKayWormald.P1Shared.Carrier
import Games.FeigeKilian.McKayWormald.P1Shared.Support
import Games.FeigeKilian.McKayWormald.SupportEdges.ThreeCarrier

/-!
# McKay--Wormald: shared `P₁` witnesses in the three-edge carrier

The source-link conditions of the two shared `P₁` intersections determine three residual support
edges.  This file shows that, for each selected pair satisfying one of the two shared
intersections, the fibre's residual graph `S` belongs to the prescribed three-edge carrier
`mckayWormaldCleanResidualGraphWithThreeSupportEdges` attached to that pair.  Both selected
endpoints stay fixed.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The clean residual graphs of `D` containing the three support edges `x-x'`, `x-v` and `x'-u` of
the selected pair `(a, b)`, where `x`, `v` are the cells of `b`, `a` and `x'`, `u` the cells of
their mates. -/
noncomputable def mckayWormaldDSwitchingForwardP1_sharedThreeSupportCarrier
    {n d : ℕ}
    {i : mckayWormaldClassIndex n d} {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (a : mckayWormaldDoubleLinkEndpoint p.1.1.1.1)
    (b : mckayWormaldSingleLinkEndpoint p.1.1.1.1) :=
  mckayWormaldCleanResidualGraphWithThreeSupportEdges (d := d) D
    (b.1.1, (p.1.1.1.1.1 b.1).1)
    (b.1.1, a.1.1)
    ((p.1.1.1.1.1 b.1).1, (p.1.1.1.1.1 a.1).1)

set_option linter.constructorNameAsVariable false in
/-- If the selected pair `(a, b)` satisfies `p₁p₂` and `p₅p₆`, then the fibre's residual graph `S`
is an element of the three-edge carrier of `(a, b)`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_mem_sharedThreeSupportCarrier
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (a : mckayWormaldDoubleLinkEndpoint p.1.1.1.1)
    (b : mckayWormaldSingleLinkEndpoint p.1.1.1.1)
    (hab :
      mckayWormaldDSwitchingForwardP1_p1p2Carrier p.1.1.1.1 (a, b) ∧
        mckayWormaldDSwitchingForwardP1_p5p6Carrier p.1.1.1.1 (a, b)) :
    ∃ x : mckayWormaldDSwitchingForwardP1_sharedThreeSupportCarrier p a b,
      x.1.1 = S := by
  let q := p.1.1.1.1
  have h1 : pairingCellMultiplicity q b.1.1 a.1.1 = 1 := by
    simpa [q, mckayWormaldDSwitchingForwardP1_p1p2Carrier] using hab.1
  have h2 : pairingCellMultiplicity q (q.1 b.1).1 (q.1 a.1).1 = 1 := by
    simpa [q, mckayWormaldDSwitchingForwardP1_p5p6Carrier] using hab.2
  have hshared := mckayWormaldDSwitchingForwardP1_sharedResidualGraph_le
    hiell p a b h1 h2
  let R : mckayWormaldCleanResidualGraph (d := d) D :=
    ⟨S,
      mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p,
      fun v => mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
        i D S hiell hit p v⟩
  have hcross1 : b.1.1 ≠ a.1.1 := by
    intro heq
    have hloop : mckayWormaldLoopPairCount q = 0 := by
      have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
      simpa [q] using h.trans hiell
    have hz := mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop b.1.1
    have hone := h1
    rw [← heq] at hone
    exact Nat.zero_ne_one (hz.symm.trans hone)
  have hcross2 : (q.1 b.1).1 ≠ (q.1 a.1).1 := by
    intro heq
    have hloop : mckayWormaldLoopPairCount q = 0 := by
      have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
      simpa [q] using h.trans hiell
    have hz := mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop (q.1 b.1).1
    have hone := h2
    rw [← heq] at hone
    exact Nat.zero_ne_one (hz.symm.trans hone)
  refine ⟨⟨R, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · apply Or.inr
      change S.Adj b.1.1 (q.1 b.1).1
      apply hshared
      simp only [mckayWormaldDSwitchingForwardP1_sharedResidualGraph,
        SimpleGraph.sup_adj]
      exact Or.inr ((SimpleGraph.edge_adj b.1.1 (q.1 b.1).1 b.1.1 (q.1 b.1).1).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, b.2.1⟩)
    · apply Or.inr
      change S.Adj b.1.1 a.1.1
      apply hshared
      simp only [mckayWormaldDSwitchingForwardP1_sharedResidualGraph,
        SimpleGraph.sup_adj]
      exact Or.inl (Or.inl ((SimpleGraph.edge_adj b.1.1 a.1.1 b.1.1 a.1.1).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, hcross1⟩))
    · apply Or.inr
      change S.Adj (q.1 b.1).1 (q.1 a.1).1
      apply hshared
      simp only [mckayWormaldDSwitchingForwardP1_sharedResidualGraph,
        SimpleGraph.sup_adj]
      exact Or.inl (Or.inr ((SimpleGraph.edge_adj
        (q.1 b.1).1 (q.1 a.1).1 (q.1 b.1).1 (q.1 a.1).1).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, hcross2⟩))
  · rfl

set_option linter.constructorNameAsVariable false in
/-- If the selected pair `(a, b)` satisfies `p₂p₄` and `p₆p₈`, then the fibre's residual graph `S`
is an element of the three-edge carrier of `(a, b)`. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8_mem_sharedThreeSupportCarrier
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (a : mckayWormaldDoubleLinkEndpoint p.1.1.1.1)
    (b : mckayWormaldSingleLinkEndpoint p.1.1.1.1)
    (hab :
      mckayWormaldDSwitchingForwardP1_p2p4Carrier p.1.1.1.1 (a, b) ∧
        mckayWormaldDSwitchingForwardP1_p6p8Carrier p.1.1.1.1 (a, b)) :
    ∃ x : mckayWormaldDSwitchingForwardP1_sharedThreeSupportCarrier p a b,
      x.1.1 = S := by
  let q := p.1.1.1.1
  have h1 : pairingCellMultiplicity q b.1.1 a.1.1 = 1 := by
    have h24' : pairingCellMultiplicity q a.1.1 b.1.1 = 1 := by
      simpa [q, mckayWormaldDSwitchingForwardP1_p2p4Carrier] using hab.1
    rw [mckayWormald_pairingCellMultiplicity_comm]
    exact h24'
  have h2 : pairingCellMultiplicity q (q.1 b.1).1 (q.1 a.1).1 = 1 := by
    have h68' : pairingCellMultiplicity q (q.1 a.1).1 (q.1 b.1).1 = 1 := by
      simpa [q, mckayWormaldDSwitchingForwardP1_p6p8Carrier] using hab.2
    rw [mckayWormald_pairingCellMultiplicity_comm]
    exact h68'
  have hshared := mckayWormaldDSwitchingForwardP1_sharedResidualGraph_le
    hiell p a b h1 h2
  let R : mckayWormaldCleanResidualGraph (d := d) D :=
    ⟨S,
      mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p,
      fun v => mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
        i D S hiell hit p v⟩
  have hcross1 : b.1.1 ≠ a.1.1 := by
    intro heq
    have hloop : mckayWormaldLoopPairCount q = 0 := by
      have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
      simpa [q] using h.trans hiell
    have hz := mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop b.1.1
    have hone := h1
    rw [← heq] at hone
    exact Nat.zero_ne_one (hz.symm.trans hone)
  have hcross2 : (q.1 b.1).1 ≠ (q.1 a.1).1 := by
    intro heq
    have hloop : mckayWormaldLoopPairCount q = 0 := by
      have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
      simpa [q] using h.trans hiell
    have hz := mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop (q.1 b.1).1
    have hone := h2
    rw [← heq] at hone
    exact Nat.zero_ne_one (hz.symm.trans hone)
  refine ⟨⟨R, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · apply Or.inr
      change S.Adj b.1.1 (q.1 b.1).1
      apply hshared
      simp only [mckayWormaldDSwitchingForwardP1_sharedResidualGraph,
        SimpleGraph.sup_adj]
      exact Or.inr ((SimpleGraph.edge_adj b.1.1 (q.1 b.1).1 b.1.1 (q.1 b.1).1).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, b.2.1⟩)
    · apply Or.inr
      change S.Adj b.1.1 a.1.1
      apply hshared
      simp only [mckayWormaldDSwitchingForwardP1_sharedResidualGraph,
        SimpleGraph.sup_adj]
      exact Or.inl (Or.inl ((SimpleGraph.edge_adj b.1.1 a.1.1 b.1.1 a.1.1).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, hcross1⟩))
    · apply Or.inr
      change S.Adj (q.1 b.1).1 (q.1 a.1).1
      apply hshared
      simp only [mckayWormaldDSwitchingForwardP1_sharedResidualGraph,
        SimpleGraph.sup_adj]
      exact Or.inl (Or.inr ((SimpleGraph.edge_adj
        (q.1 b.1).1 (q.1 a.1).1 (q.1 b.1).1 (q.1 a.1).1).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, hcross2⟩))
  · rfl

end
end
end Games.FeigeKilian
