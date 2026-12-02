import Games.FeigeKilian.McKayWormald.P1.ActualUnion

/-!
# McKay--Wormald: the `P₁` pairwise intersections over `(D, S)` fibres

The six pairwise intersections of the four `P₁` source events, summed over a configuration class,
form `mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate` (in
`Games.FeigeKilian.McKayWormald.P1.ActualUnion`). This file splits that class sum first by the
double-link graph `D(P)` and then by the single-link graph `S(P)`. The identity is exact; no
intersection is estimated here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The sum over the pairings of the `(D, S)` fibre of the numbers of initial choices in each of the
six pairwise intersections of the events `p1p2`, `p2p4`, `p5p6`, `p6p8`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_pairwiseIntersectionFixedDResidualFiberAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    (Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p2p4 p.1.1.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 p.1.1.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 p.1.1.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
          mckayWormaldDSwitchingForwardP1_p5p6 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1.1.1 z})

/-- The pairwise-intersection class aggregate is the sum over `D` and `S` of the fibre
aggregates. -/
theorem mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate_eq_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate i =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          mckayWormaldDSwitchingForwardP1_pairwiseIntersectionFixedDResidualFiberAggregate
            i D S := by
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    (Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p2p4 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 q.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 q.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 q.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 q.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice q.1.1 //
          mckayWormaldDSwitchingForwardP1_p5p6 q.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 q.1.1 z})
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
  simpa only [mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate,
    mckayWormaldDSwitchingForwardP1_pairwiseIntersectionFixedDResidualFiberAggregate, w] using
    hreindex

end
end
end Games.FeigeKilian
