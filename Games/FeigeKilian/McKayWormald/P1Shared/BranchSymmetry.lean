import Games.FeigeKilian.McKayWormald.P1Shared.FixedDAggregate

/-!
# McKay--Wormald: symmetry of the two shared `P₁` intersections

In the proof of Lemma 4.4 of McKay--Wormald, the shared intersection `p₂p₄ ∩ p₆p₈` is the
image of `p₁p₂ ∩ p₅p₆` under replacing both selected endpoints by their mates.  This file proves
the corresponding equivalence of selected-pair carriers for each pairing, deduces that the two
fixed-`(D,S)` aggregates are equal, and so transfers the fixed-`D` cell-carrier identity for
`p₁p₂ ∩ p₅p₆` to `p₂p₄ ∩ p₆p₈`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Replacing the selected double-link endpoint and the selected single-link endpoint by their
mates in the pairing is an equivalence from the `p₂p₄ ∩ p₆p₈` selected-pair carrier to the
`p₁p₂ ∩ p₅p₆` selected-pair carrier. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier_equiv_p1p2_p5p6
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p ≃
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p := by
  let q := p.1.1.1.1
  let eD := mckayWormaldDoubleLinkEndpoint_mateEquiv q
  let eS := mckayWormaldSingleLinkEndpoint_mateEquiv q
  have hD (a : mckayWormaldDoubleLinkEndpoint q) :
      (eD a).1 = q.1 a.1 := by
    rfl
  have hS (b : mckayWormaldSingleLinkEndpoint q) :
      (eS b).1 = q.1 b.1 := by
    rfl
  have hDi (a : mckayWormaldDoubleLinkEndpoint q) :
      (eD.invFun a).1 = q.1 a.1 := by
    rfl
  have hSi (b : mckayWormaldSingleLinkEndpoint q) :
      (eS.invFun b).1 = q.1 b.1 := by
    rfl
  have hmateD (a : mckayWormaldDoubleLinkEndpoint q) :
      q.1 (q.1 a.1) = a.1 := by
    exact q.property.1 a.1
  have hmateS (b : mckayWormaldSingleLinkEndpoint q) :
      q.1 (q.1 b.1) = b.1 := by
    exact q.property.1 b.1
  let e :
      mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p ≃
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p :=
    { toFun := fun ab =>
        ⟨(eD ab.1.1, eS ab.1.2), by
          constructor
          · simp only [mckayWormaldDSwitchingForwardP1_p1p2Carrier]
            rw [hD, hS, mckayWormald_pairingCellMultiplicity_comm]
            exact ab.2.2
          · simp only [mckayWormaldDSwitchingForwardP1_p5p6Carrier]
            rw [hD, hS, hmateS, hmateD,
              mckayWormald_pairingCellMultiplicity_comm]
            exact ab.2.1⟩
      invFun := fun ab =>
        ⟨(eD.invFun ab.1.1, eS.invFun ab.1.2), by
          constructor
          · simp only [mckayWormaldDSwitchingForwardP1_p2p4Carrier]
            rw [hDi, hSi, mckayWormald_pairingCellMultiplicity_comm]
            exact ab.2.2
          · simp only [mckayWormaldDSwitchingForwardP1_p6p8Carrier]
            rw [hDi, hSi, hmateD, hmateS,
              mckayWormald_pairingCellMultiplicity_comm]
            exact ab.2.1⟩
      left_inv := by
        intro ab
        apply Subtype.ext
        apply Prod.ext
        · exact eD.left_inv ab.1.1
        · exact eS.left_inv ab.1.2
      right_inv := by
        intro ab
        apply Subtype.ext
        apply Prod.ext
        · exact eD.right_inv ab.1.1
        · exact eS.right_inv ab.1.2 }
  exact e

theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier_card_eq_p1p2_p5p6
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p) =
      Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p) := by
  exact Fintype.card_congr
    (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier_equiv_p1p2_p5p6
      i D S p)

set_option linter.constructorNameAsVariable false in
/-- For every fixed `(D, S)` fibre, the `p₂p₄ ∩ p₆p₈` pair-carrier aggregate equals the
`p₁p₂ ∩ p₅p₆` one. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate_eq_p1p2_p5p6
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
        i D S =
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
        i D S := by
  unfold mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
  apply Finset.sum_congr rfl
  intro p hp
  rw [mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier_card_eq_p1p2_p5p6
    i D S p]

/-- The fixed-`D` cell-carrier identity for `p₂p₄ ∩ p₆p₈`: for a class with no loops, no
triple links and `|E(D)|` double links, the pair-carrier aggregate summed over the clean residual
graphs `S` of `D`, times `2 ^ |E(D)|`, equals `2 (nd - 4|E(D)|) (d!)ⁿ` times the number of
`p₁p₂ ∩ p₅p₆` cell quadruples summed over the same `S`. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate_mul_colorFactor_eq_cellCarrierSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
        i D S.1) * 2 ^ D.edgeFinset.card =
      2 * (n * d - 4 * i.2.1.1) * (Nat.factorial d) ^ n *
        (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) := by
  have hsum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1 := by
    apply Finset.sum_congr rfl
    intro S hS
    exact mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate_eq_p1p2_p5p6
      i D S.1
  rw [hsum]
  exact mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate_mul_colorFactor_eq_cellCarrierSum
    i D hiell hidouble hit

end
end
end Games.FeigeKilian
