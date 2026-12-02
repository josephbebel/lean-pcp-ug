import Games.FeigeKilian.McKayWormald.P1.PairwiseFiber

/-!
# McKay--Wormald: three-edge support for the shared `P₁` intersections

The two shared intersections in the `P₁` inclusion--exclusion of Lemma 4.4 of McKay--Wormald
involve the selected single link and two cross-links.  For a pairing in the fibre `(D, S)` of a
class with no loops, all three are edges of the residual graph `S`.  This containment is what
allows the prescribed-graph form of Lemma 3.4 to be applied to these intersections.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The graph with the three edges `x-v`, `x'-u` and `x-x'`, where `x` and `v` are the cells of the
selected single-link and double-link endpoints and `x'`, `u` the cells of their mates. -/
noncomputable def mckayWormaldDSwitchingForwardP1_sharedResidualGraph
    {n d : ℕ}
    {i : mckayWormaldClassIndex n d} {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (a : mckayWormaldDoubleLinkEndpoint p.1.1.1.1)
    (b : mckayWormaldSingleLinkEndpoint p.1.1.1.1) : SimpleGraph (Fin n) :=
  SimpleGraph.edge b.1.1 a.1.1 ⊔
    SimpleGraph.edge (p.1.1.1.1.1 b.1).1 (p.1.1.1.1.1 a.1).1 ⊔
    SimpleGraph.edge b.1.1 (p.1.1.1.1.1 b.1).1

/-- In a loop-free class, if the cross-links `x-v` and `x'-u` both have cell multiplicity one, then
all three edges of `mckayWormaldDSwitchingForwardP1_sharedResidualGraph` lie in `S`. -/
theorem mckayWormaldDSwitchingForwardP1_sharedResidualGraph_le
    {n d : ℕ}
    {i : mckayWormaldClassIndex n d} {D S : SimpleGraph (Fin n)}
    (hiell : (i.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (a : mckayWormaldDoubleLinkEndpoint p.1.1.1.1)
    (b : mckayWormaldSingleLinkEndpoint p.1.1.1.1)
    (h1 : pairingCellMultiplicity p.1.1.1.1 b.1.1 a.1.1 = 1)
    (h2 : pairingCellMultiplicity p.1.1.1.1
      (p.1.1.1.1.1 b.1).1 (p.1.1.1.1.1 a.1).1 = 1) :
    mckayWormaldDSwitchingForwardP1_sharedResidualGraph p a b ≤ S := by
  have hloop : mckayWormaldLoopPairCount p.1.1.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
    simpa using h.trans hiell
  have hS : mckayWormaldSingleLinkGraph p.1.1.1.1 = S := p.2
  have h1ne : b.1.1 ≠ a.1.1 := by
    intro heq
    have hz := mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop b.1.1
    have hone := h1
    rw [← heq] at hone
    exact Nat.zero_ne_one (hz.symm.trans hone)
  have h2ne :
      (p.1.1.1.1.1 b.1).1 ≠ (p.1.1.1.1.1 a.1).1 := by
    intro heq
    have hz := mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop (p.1.1.1.1.1 b.1).1
    have hone := h2
    rw [← heq] at hone
    exact Nat.zero_ne_one (hz.symm.trans hone)
  have hsingle : b.1.1 ≠ (p.1.1.1.1.1 b.1).1 := b.2.1
  have hS1 : (mckayWormaldSingleLinkGraph p.1.1.1.1).Adj b.1.1 a.1.1 :=
    (mckayWormaldSingleLinkGraph_adj_iff _ _ _).2 ⟨h1ne, h1⟩
  have hS2 : (mckayWormaldSingleLinkGraph p.1.1.1.1).Adj
      (p.1.1.1.1.1 b.1).1 (p.1.1.1.1.1 a.1).1 :=
    (mckayWormaldSingleLinkGraph_adj_iff _ _ _).2 ⟨h2ne, h2⟩
  have hS3 : (mckayWormaldSingleLinkGraph p.1.1.1.1).Adj
      b.1.1 (p.1.1.1.1.1 b.1).1 :=
    (mckayWormaldSingleLinkGraph_adj_iff _ _ _).2 ⟨hsingle, b.2.2⟩
  have hT1 : S.Adj b.1.1 a.1.1 := by
    exact (congrArg (fun G : SimpleGraph (Fin n) => G.Adj b.1.1 a.1.1) hS).mp hS1
  have hT2 : S.Adj (p.1.1.1.1.1 b.1).1 (p.1.1.1.1.1 a.1).1 := by
    exact (congrArg (fun G : SimpleGraph (Fin n) =>
      G.Adj (p.1.1.1.1.1 b.1).1 (p.1.1.1.1.1 a.1).1) hS).mp hS2
  have hT3 : S.Adj b.1.1 (p.1.1.1.1.1 b.1).1 := by
    exact (congrArg (fun G : SimpleGraph (Fin n) =>
      G.Adj b.1.1 (p.1.1.1.1.1 b.1).1) hS).mp hS3
  have hRle :
      SimpleGraph.edge b.1.1 a.1.1 ⊔
          SimpleGraph.edge (p.1.1.1.1.1 b.1).1 (p.1.1.1.1.1 a.1).1 ⊔
          SimpleGraph.edge b.1.1 (p.1.1.1.1.1 b.1).1 ≤ S :=
    sup_le (sup_le
      ((SimpleGraph.edge_le_iff S).2 (Or.inr hT1))
      ((SimpleGraph.edge_le_iff S).2 (Or.inr hT2)))
      ((SimpleGraph.edge_le_iff S).2 (Or.inr hT3))
  simpa [mckayWormaldDSwitchingForwardP1_sharedResidualGraph] using hRle

/-- Every initial choice in `p₁p₂ ∩ p₅p₆` has its three-edge support graph contained in `S`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_sharedResidualGraph_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1)
    (h12 : mckayWormaldDSwitchingForwardP1_p1p2 p.1.1.1.1 z)
    (h56 : mckayWormaldDSwitchingForwardP1_p5p6 p.1.1.1.1 z) :
    mckayWormaldDSwitchingForwardP1_sharedResidualGraph p z.1 z.2.1 ≤ S := by
  apply mckayWormaldDSwitchingForwardP1_sharedResidualGraph_le hiell p z.1 z.2.1
  · simpa [mckayWormaldDSwitchingForwardP1_p1p2,
      mckayWormaldDSwitchingForwardP1_p1p2Carrier] using h12
  · simpa [mckayWormaldDSwitchingForwardP1_p5p6,
      mckayWormaldDSwitchingForwardP1_p5p6Carrier] using h56

/-- Every initial choice in `p₂p₄ ∩ p₆p₈` has its three-edge support graph (built from the second
selected single-link endpoint) contained in `S`. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8_sharedResidualGraph_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1)
    (h24 : mckayWormaldDSwitchingForwardP1_p2p4 p.1.1.1.1 z)
    (h68 : mckayWormaldDSwitchingForwardP1_p6p8 p.1.1.1.1 z) :
    mckayWormaldDSwitchingForwardP1_sharedResidualGraph p z.1 z.2.2 ≤ S := by
  apply mckayWormaldDSwitchingForwardP1_sharedResidualGraph_le hiell p z.1 z.2.2
  · have h24' : pairingCellMultiplicity p.1.1.1.1 z.1.1.1 z.2.2.1.1 = 1 := by
      simpa [mckayWormaldDSwitchingForwardP1_p2p4,
        mckayWormaldDSwitchingForwardP1_p2p4Carrier] using h24
    rw [mckayWormald_pairingCellMultiplicity_comm]
    exact h24'
  · have h68' : pairingCellMultiplicity p.1.1.1.1
        (p.1.1.1.1.1 z.1.1).1 (p.1.1.1.1.1 z.2.2.1).1 = 1 := by
      simpa [mckayWormaldDSwitchingForwardP1_p6p8,
        mckayWormaldDSwitchingForwardP1_p6p8Carrier] using h68
    rw [mckayWormald_pairingCellMultiplicity_comm]
    exact h68'

end
end
end Games.FeigeKilian
