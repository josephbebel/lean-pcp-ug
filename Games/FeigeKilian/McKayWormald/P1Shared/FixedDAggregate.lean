import Games.FeigeKilian.McKayWormald.P1Shared.CellReindex
import Games.FeigeKilian.McKayWormald.FixedD.Completion

/-!
# McKay--Wormald: the fixed-`D` aggregate of the shared `P₁` intersection

In a class with no loops, no triple links and `|E(D)|` double links, each clean residual graph `S`
of `D` is realised by exactly `(d!)ⁿ / 2^|E(D)|` pairings of the class
(`mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow`), and each such
pairing has `nd - 4|E(D)|` single-link endpoints.  Combined with the cell reindex of
`P1Shared.CellReindex`, this expresses the fixed-`D` aggregate of `p₁p₂ ∩ p₅p₆`, scaled by
`2^|E(D)|`, as an explicit multiple of the total number of cell quadruples.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The fixed-`D` identity for `p₁p₂ ∩ p₅p₆`: for a class with no loops, no triple links and
`|E(D)|` double links, the pair-carrier aggregate summed over the clean residual graphs `S` of
`D`, times `2 ^ |E(D)|`, equals `2 (nd - 4|E(D)|) (d!)ⁿ` times the sum over the same `S` of the
number of cell quadruples `mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate_mul_colorFactor_eq_cellCarrierSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0)
    (hidouble : (i.2.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2 : ℕ) = 0) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
        i D S.1) * 2 ^ D.edgeFinset.card =
      2 * (n * d - 4 * i.2.1.1) * (Nat.factorial d) ^ n *
        (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) := by
  let colorFactor := 2 ^ D.edgeFinset.card
  let endpointFactor := n * d - 4 * i.2.1.1
  have hterm (S : mckayWormaldCleanResidualGraph (d := d) D) :
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1 =
        (2 * Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) *
          endpointFactor *
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) := by
    unfold mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
    calc
      (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p) *
            Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)) =
          ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            (2 * Fintype.card
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) *
              endpointFactor := by
        apply Fintype.sum_congr
        intro p
        rw [mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier_card_eq_two_mul_cellCarrier_card
              i D S.1 hiell hit p,
          mckayWormaldDSwitchingForwardP1_singleLinkEndpoint_card_eq_fixed hiell hit p]
      _ = (2 * Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) *
          endpointFactor *
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hcompletion (S : mckayWormaldCleanResidualGraph (d := d) D) :
      Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) * colorFactor =
        (Nat.factorial d) ^ n := by
    exact mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
      i D S.1 hiell hidouble hit S.2.1 S.2.2
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1) * colorFactor =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 * colorFactor := by
      rw [Finset.sum_mul]
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ((2 * Fintype.card
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) *
            endpointFactor *
              Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1)) *
            colorFactor := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hterm S]
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (2 * Fintype.card
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) *
            endpointFactor *
              (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) *
                colorFactor) := by
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (2 * Fintype.card
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) *
            endpointFactor * (Nat.factorial d) ^ n := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hcompletion S]
    _ = 2 * endpointFactor * (Nat.factorial d) ^ n *
          (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            Fintype.card
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      ring

end
end
end Games.FeigeKilian
