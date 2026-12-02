import Games.FeigeKilian.McKayWormald.P1.PairwiseFiber
import Games.FeigeKilian.McKayWormald.P1Shared.Carrier

/-!
# McKay--Wormald: class aggregate for the two shared `P₁` intersections

The shared intersections `p₁p₂ ∩ p₅p₆` and `p₂p₄ ∩ p₆p₈` are the two terms of the pairwise
`P₁` correction in Lemma 4.4 of McKay--Wormald whose fixed-`D` value is computed exactly in
`Games.FeigeKilian.McKayWormald.P1Shared.FixedDAggregate`.  This file sums them over a
configuration class and reindexes that sum by the double-link graph `D` and the residual graph
`S`; no estimate is made.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The number of initial choices in `p₁p₂ ∩ p₅p₆` plus the number in `p₂p₄ ∩ p₆p₈`, for one
pairing. -/
noncomputable def mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (p : mckayWormaldConfigurationClass i) : ℕ :=
    (Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z})

/-- The sum of `mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight` over the
configuration class `i`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight p

/-- The sum of `mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight` over the
pairings of the class `i` with double-link graph `D` and residual graph `S`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight p.1.1

/-- On each fibre `(i, D, S)`, the shared-intersection aggregate is the sum of the two shared
pair-carrier aggregates. -/
theorem mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate_eq_sharedPairCarrierAggregates
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
        i D S =
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
        i D S +
    mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
        i D S := by
  change
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      (Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p) +
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p))) =
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
        i D S +
      mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
        i D S
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        (Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p) +
          Fintype.card
            (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p))) =
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p)) +
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card
              (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p) := by
      rw [Finset.sum_add_distrib]
    _ = mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedIntersectionAggregate
          i D S +
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedIntersectionAggregate
          i D S := by
      rfl
    _ = mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S +
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
          i D S := by
      rw [mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiber_eq_sharedPairCarrierSum,
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiber_eq_sharedPairCarrierSum]

/-- The class aggregate of the two shared intersections is the double sum over `D` and `S` of
the fixed-`(D,S)` aggregates. -/
theorem mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate_eq_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
            i D S := by
  let w : mckayWormaldConfigurationClass i → ℕ :=
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight
  have hreindex :
      (∑ q : mckayWormaldConfigurationClass i, w q) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S, w p.1.1 := by
    let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
      fun q => mckayWormaldDoubleLinkGraph q.1.1
    let eD : mckayWormaldConfigurationClass i ≃
        Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
      (Equiv.sigmaFiberEquiv fD).symm
    let wD : (Σ D : SimpleGraph (Fin n),
        mckayWormaldDoubleLinkFiber i D) → ℕ :=
      fun z => w z.2.1
    have hD :
        (∑ q : mckayWormaldConfigurationClass i, w q) =
          ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D),
            wD z := by
      exact Fintype.sum_equiv eD w wD (by intro q; rfl)
    have hSone (D : SimpleGraph (Fin n)) :
        (∑ p : mckayWormaldDoubleLinkFiber i D, w p.1) =
          ∑ S : SimpleGraph (Fin n),
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S, w p.1.1 := by
      let fS : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
        fun p => mckayWormaldSingleLinkGraph p.1.1.1
      let eS : mckayWormaldDoubleLinkFiber i D ≃
          Σ S : SimpleGraph (Fin n),
            mckayWormaldDoubleLinkSingleLinkFiber i D S :=
        (Equiv.sigmaFiberEquiv fS).symm
      let wS : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
        fun z => w z.2.1.1
      have hS :
          (∑ p : mckayWormaldDoubleLinkFiber i D, w p.1) =
            ∑ z : (Σ S : SimpleGraph (Fin n),
              mckayWormaldDoubleLinkSingleLinkFiber i D S), wS z := by
        exact Fintype.sum_equiv eS (fun p => w p.1) wS (by intro p; rfl)
      calc
        (∑ p : mckayWormaldDoubleLinkFiber i D, w p.1) =
            ∑ z : (Σ S : SimpleGraph (Fin n),
              mckayWormaldDoubleLinkSingleLinkFiber i D S), wS z := hS
        _ = ∑ S : SimpleGraph (Fin n),
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              w p.1.1 := by
          rw [Fintype.sum_sigma]
    calc
      (∑ q : mckayWormaldConfigurationClass i, w q) =
          ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D),
            wD z := hD
      _ = ∑ D : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkFiber i D, w p.1 := by
        rw [Fintype.sum_sigma]
      _ = ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S, w p.1.1 := by
        apply Finset.sum_congr rfl
        intro D hD'
        exact hSone D
  simpa only [
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate,
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate,
    w] using hreindex

end
end
end Games.FeigeKilian
