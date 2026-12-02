import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P4P8RelativeError

/-!
# McKay--Wormald: `P₄/P₈` prescribed-carrier probability

Once the six-edge carrier is fixed, the endpoint probability estimate does not depend on which
case of the switching produced it. This file transports it to the `P₄/P₈` carrier through the
exact `P₁/P₅`--`P₄/P₈` endpoint-pair swap, without identifying the raw `Y₂` intersections.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The prescribed-graph probability estimate for the `P₄/P₈` non-diagonal carrier `C`: under
the mass and smallness conditions, the fraction of clean residual graphs containing `C` equals the
graph-class main term times `1 + r` (or is `0`, when no clean residual graph contains `C`), with
`|r| ≤ 40 · (loop upper collision scale of D ⊔ C) · |E(C)| / M`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hmass :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2)
    (hproduct :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2)
    (hsmall :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
      2 * ((∑ _v : Fin n, d) / 2))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
            (fun _ : Fin n => d) * (1 + r)
        else 0) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  let e' := mckayWormaldDSwitchingReverseY3SwapEndpointCells e
  have hcar :
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e' =
        mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e := by
    simpa [e'] using
      mckayWormaldDSwitchingReverseY2Y3P1P5_carrier_swap_eq_P4P8 D z e
  have hmass' :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e'))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e').edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2 := by
    rw [hcar]
    exact hmass
  have hproduct' :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e'))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e').edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2 := by
    rw [hcar]
    exact hproduct
  have hsmall' :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e'))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e').edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
    rw [hcar]
    exact hsmall
  have h :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
      D z e' hmass' hproduct' hsmall' hport hg
  rcases h with ⟨r, hratio, hbound⟩
  refine ⟨r, ?_, ?_⟩
  · simpa [hcar] using hratio
  · rw [hcar] at hbound
    exact hbound

end
end
end Games.FeigeKilian
