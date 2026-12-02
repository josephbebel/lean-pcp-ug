import Games.FeigeKilian.McKayWormald.P1.CrossCell
import Games.FeigeKilian.McKayWormald.P1Shared.ClassAggregate

/-!
# McKay--Wormald: the `P₁` pairwise intersections as shared part plus cell counts

In Lemma 4.4 of McKay--Wormald, the four `P₁` source events of the forward d-switching have six
pairwise intersections. Two of them (`p1p2 ∩ p5p6` and `p2p4 ∩ p6p8`) form the shared part; each
of the other four has exactly twice as many elements as a set of cell configurations determined
by the double-link graph `D` and the single-link graph `S`. For classes with no loops and no
triple links, this file writes the pairwise-intersection aggregate, both for a fixed `(D, S)`
fibre and summed over the class, as the shared aggregate plus
`4 |cells(p1p2 ∩ p2p4)| + 4 |cells(p1p2 ∩ p6p8)|` for each element of the fibre.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

set_option linter.constructorNameAsVariable false in
/-- For a class with no loops and no triple links and a fixed `(D, S)`, the six-term pairwise
intersection aggregate equals the shared aggregate plus, for each element of the
double-link/single-link fibre, `4` times each of the two cell counts. -/
theorem mckayWormaldDSwitchingForwardP1_pairwiseIntersectionFixedDResidualFiberAggregate_eq_shared_add_cellAggregates
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardP1_pairwiseIntersectionFixedDResidualFiberAggregate i D S =
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate i D S +
        ∑ _ : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          (4 * Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) +
            4 * Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S)) := by
  change
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      (Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p2p4PairCarrier p.1.1.1.1) +
        Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p) +
        Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier p.1.1.1.1) +
        Fintype.card (mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier p.1.1.1.1) +
        Fintype.card (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p) +
        Fintype.card (mckayWormaldDSwitchingForwardP1_p5p6_p6p8PairCarrier p.1.1.1.1))) =
      (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        (Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p) +
          Fintype.card (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p))) +
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          (4 * Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) +
            4 * Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S))
  rw [← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro p
  rw [mckayWormaldDSwitchingForwardP1_p1p2_p2p4PairCarrier_card_eq_two_mul_cellCarrier_card
        i D S hiell hit p,
      mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier_card_eq_two_mul_cellCarrier_card
        i D S hiell hit p,
      mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier_card_eq_two_mul_cellCarrier_card
        i D S hiell hit p,
      mckayWormaldDSwitchingForwardP1_p5p6_p6p8PairCarrier_card_eq_two_mul_cellCarrier_card
        i D S hiell hit p]
  omega

set_option linter.constructorNameAsVariable false in
/-- The class-level pairwise intersection aggregate, for a class with no loops and no triple
links, is the sum over `(D, S)` of the shared aggregate plus, for each element of the fibre,
`4 |cells(p1p2 ∩ p2p4)| + 4 |cells(p1p2 ∩ p6p8)|`. -/
theorem mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate_eq_shared_add_cellAggregates
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate i =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
              i D S +
            ∑ _ : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              (4 * Fintype.card
                  (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) +
                4 * Fintype.card
                  (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S))) := by
  calc
    mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate i =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            mckayWormaldDSwitchingForwardP1_pairwiseIntersectionFixedDResidualFiberAggregate
              i D S :=
      mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate_eq_fixedDResidualFiberSum
        i
    _ = ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
                i D S +
              ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
                (4 * Fintype.card
                    (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) +
                  4 * Fintype.card
                    (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S))) := by
      apply Finset.sum_congr rfl
      intro D hD
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingForwardP1_pairwiseIntersectionFixedDResidualFiberAggregate_eq_shared_add_cellAggregates
          i D S hiell hit

end
end
end Games.FeigeKilian
