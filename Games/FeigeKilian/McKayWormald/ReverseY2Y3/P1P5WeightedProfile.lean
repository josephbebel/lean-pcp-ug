import Games.FeigeKilian.McKayWormald.ReverseY2Y3.ProfileCases

/-!
# McKay--Wormald: real-weighted `P₁/P₅` cell partition

The fixed-cell `P₁/P₅` identity is stated with a natural-number port weight. The collision
remainder carries a real weight, namely the prescribed-graph main term multiplied by its local
error budget. This file lifts the identity to sums with an arbitrary real weight: the residual
graph, source pair and endpoint pair remain summed at their original levels, and the exact
cell partition is kept.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The natural-valued `P₁/P₅` cell partition of the fixed-cell identity. It is `0` in the
degenerate cases (`z₁ = z₂`, `a₁ = a₂`, or a source vertex equal to one of its endpoints);
otherwise it is the weighted number of clean residual graphs containing the both-diagonal,
first-diagonal, second-diagonal or non-diagonal residual carrier, according to which endpoint
cells coincide. A diagonal cell contributes only when its coinciding source-to-endpoint links lie
in `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5UnconditionalCellPartition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  if z.1.1 = z.2.1 then 0 else
    if e.1.1 = e.1.2 then 0 else
      if z.1.1 = e.1.1 then 0 else
        if z.1.1 = e.2.1 then 0 else
          if z.2.1 = e.1.2 then 0 else
            if z.2.1 = e.2.2 then 0 else
              if e.2.1 = e.1.1 then
                if e.2.2 = e.1.2 then
                  if D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 then
                    4 * Fintype.card
                      (mckayWormaldCleanResidualGraphWithPrescribedGraph
                        (d := d) D
                        (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier
                          D z e))
                  else 0
                else
                  if D.Adj z.1.1 e.1.1 then
                    2 ^ mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e *
                      Fintype.card
                        (mckayWormaldCleanResidualGraphWithPrescribedGraph
                          (d := d) D
                          (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier
                            D z e))
                  else 0
              else
                if e.2.2 = e.1.2 then
                  if D.Adj z.2.1 e.1.2 then
                    2 ^ mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e *
                      Fintype.card
                        (mckayWormaldCleanResidualGraphWithPrescribedGraph
                          (d := d) D
                          (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier
                            D z e))
                  else 0
                else
                  2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                    Fintype.card
                      (mckayWormaldCleanResidualGraphWithPrescribedGraph
                        (d := d) D
                        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                          D z e))

/-- The fixed-cell `P₁/P₅` identity multiplied by an arbitrary real scalar `w`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_mul_real_eq_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℝ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
        w * (mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 : ℝ) *
          (mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 : ℝ)
      else 0) =
      w * (mckayWormaldDSwitchingReverseY2Y3P1P5UnconditionalCellPartition D z e : ℝ) := by
  have hnat :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_eq_unconditional_cell_partition
      D z e 1
  have hnat' :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
      mckayWormaldDSwitchingReverseY2Y3P1P5UnconditionalCellPartition D z e := by
    simpa [mckayWormaldDSwitchingReverseY2Y3P1P5UnconditionalCellPartition] using hnat
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * (mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 : ℝ) *
            (mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 : ℝ)
        else 0) =
        w * (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
            ((mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 : ℕ) : ℝ)
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hsupport :
          mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e
      · simp only [hsupport, ↓reduceIte, Nat.cast_mul]
        ring
      · simp [hsupport]
    _ = w *
        (((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
          else 0 : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      simp
    _ = w * (mckayWormaldDSwitchingReverseY2Y3P1P5UnconditionalCellPartition D z e : ℝ) := by
      rw [hnat']

/-- The real-weighted fixed-`D` `P₁/P₅` profile aggregate, summed over clean residual graphs,
equals the `w`-weighted sum of the cell partition over source choices and endpoint pairs. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_profile_aggregate_mul_real_eq_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
            w e * (mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 : ℝ) *
              (mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 : ℝ)
          else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          w e *
            (mckayWormaldDSwitchingReverseY2Y3P1P5UnconditionalCellPartition D z e : ℝ) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  exact mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_mul_real_eq_partition D z e (w e)

/-- Under the six-cell distinctness guard, the real-weighted partition reduces to its
non-diagonal case. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sixCell_aggregate_mul_real_eq_carrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (w : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
              w z e *
                  (mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 : ℝ) *
                (mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.2.1 e.1.2 e.2.2 : ℝ)
            else 0
          else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            w z e *
                ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
              (Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                    D z e)) : ℝ)
          else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
  · simp only [ite_eq_left hcells]
    rw [mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_mul_real_eq_partition
      D z e (w z e)]
    have h14 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 4)
    have h03 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (0 : Fin 6) ≠ 3)
    have h10 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 0)
    have h12 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 2)
    have h43 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (4 : Fin 6) ≠ 3)
    have h45 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (4 : Fin 6) ≠ 5)
    have h02 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (0 : Fin 6) ≠ 2)
    have h35 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (3 : Fin 6) ≠ 5)
    have houter :
        z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
          z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
          z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
          e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 := by
      simpa [mckayWormaldDSwitchingReverseY3CellSixCellsDistinct] using
        ⟨h14, h03, h10, h12, h43, h45, h02, h35⟩
    rcases houter with ⟨hsource, hend, hza, hzc, hwb, hwd, hcross, hcross'⟩
    have hdiag1 : e.2.1 ≠ e.1.1 := Ne.symm hcross
    have hdiag2 : e.2.2 ≠ e.1.2 := Ne.symm hcross'
    simp [mckayWormaldDSwitchingReverseY2Y3P1P5UnconditionalCellPartition, hsource,
      hend, hza, hzc, hwb, hwd, hdiag1, hdiag2]
    ring
  · simp [hcells]

/-- The weighted six-cell profile aggregate with the prescribed-graph ratio written as the
graph-class main term times `1 + r z e`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sixCell_aggregate_mul_real_eq_ratio
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (w : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r z e)
        else 0)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
              w z e *
                  (mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 : ℝ) *
                (mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.2.1 e.1.2 e.2.2 : ℝ)
            else 0
          else 0) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            w z e *
                ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                        D z e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0 := by
  rw [mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sixCell_aggregate_mul_real_eq_carrier
    D w]
  have hclean :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
  · simp only [hcells, ↓reduceIte]
    by_cases hpositive :
        0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
    · rw [mul_div_assoc, hr z e]
    · have hzero :
          Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) = 0 :=
        Nat.eq_zero_of_not_pos hpositive
      simp [hzero]
  · simp [hcells]

end
end
end Games.FeigeKilian
