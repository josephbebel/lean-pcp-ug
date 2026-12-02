import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P4P8MainTermSymmetry

/-!
# McKay--Wormald: the fixed-`D` `P₄/P₈` factorial aggregate

This file bounds the fixed-`D` `P₄/P₈` port-assignment count by the factorial factor
`(d-2)!² · d!^(n-2)` times the six-cell prescribed-carrier aggregate. The natural-valued
reindexing is obtained from the real-weighted carrier identity, so the carrier count and the sum
over residual graphs remain explicit.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Natural-valued form of the real-weighted `P₄/P₈` carrier reindexing: under the six-cell
guard, the `w`-weighted profile aggregate over clean residual graphs equals the `w`-weighted sum
of `2 ^ (source double-link count)` times the number of clean residual graphs containing the
`P₄/P₈` non-diagonal carrier. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_profile_sixCell_aggregate_eq_prescribedGraph_card_sum
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (w : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
              w z e *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.2.1 e.1.2 e.2.2
            else 0
          else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            w z e *
                2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                    D z e))
          else 0 := by
  have h :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_profile_sixCell_aggregate_mul_real_eq_carrier
      D (fun z e => (w z e : ℝ))
  exact_mod_cast h

/-- The fixed-`D` `P₄/P₈` port-assignment count (initial choices satisfying `Y₂` and the raw
`Y₃(P₄P₈)` condition, summed over clean residual graphs and port assignments) is at most
`(d-2)!² · d!^(n-2)` times the six-cell prescribed-carrier aggregate. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_total_portAssignment_card_le_sixCellPrescribedCarrierAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw
            (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
            else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  have hpoint : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
      (∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
        K *
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if
                mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                    D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
    intro S
    calc
      (∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw
                (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if
                mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                    D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                K *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
        simpa [K] using
          (mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_sixCellProfileAggregate
            D S.1 S.2.2 S.2.1)
      _ = K *
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if
                mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                    D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hcell :
            mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
              D S.1 z e ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e
        · simp [hcell, Nat.mul_assoc]
        · simp [hcell]
  have hprofileSum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                  D S.1 z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1 z.2.1 e then
              mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.2.1 e.1.2 e.2.2
            else 0) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                    D S.1 z e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.2.1 e.1.2 e.2.2
                else 0
            else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hguard :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1 z.2.1 e
    · rw [ite_eq_left hguard]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hsupport :
          mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
            D S.1 z e
      · simp [hguard, hsupport]
      · simp [hguard, hsupport]
    · rw [ite_eq_right hguard]
      apply Finset.sum_eq_zero
      intro S hS
      simp [hguard]
  have hbound :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
        K *
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1 z.2.1 e then
                ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                  if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                      D S.1 z e then
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1 e.1.1 e.2.1 *
                      mckayWormaldDSIncidenceTwoEndpointProfile
                        D S.1 z.2.1 e.1.2 e.2.2
                  else 0
              else 0 := by
    calc
      _ ≤ ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          K *
            ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
              ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
                if
                  mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                      D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.2.1 e.1.2 e.2.2
                else 0 := by
        apply Finset.sum_le_sum
        intro S hS
        exact hpoint S
      _ = K *
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
              ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
                if
                  mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                      D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.2.1 e.1.2 e.2.2
                else 0 := by
        rw [Finset.mul_sum]
      _ = K *
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1 z.2.1 e then
                ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                  if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                      D S.1 z e then
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1 e.1.1 e.2.1 *
                      mckayWormaldDSIncidenceTwoEndpointProfile
                        D S.1 z.2.1 e.1.2 e.2.2
                  else 0
              else 0 := by
        rw [hprofileSum]
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_profile_sixCell_aggregate_eq_prescribedGraph_card_sum
      (d := d) D (fun _ _ => 1)
  have hcarrier' :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                  D S.1 z e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0
            else 0) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
            else 0 := by
    simpa [Nat.one_mul] using hcarrier
  have hguardShape :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
                mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                    D S.1 z e ∧
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                    z.1.1 z.2.1 e then
              mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.2.1 e.1.2 e.2.2
            else 0) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                  D S.1 z e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0
            else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases hsupport :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
          D S.1 z e <;>
      by_cases hguard :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1 z.2.1 e <;>
      simp [hsupport, hguard]
  calc
    _ ≤ K *
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1 z.2.1 e then
                ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                  if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                      D S.1 z e then
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1 e.1.1 e.2.1 *
                      mckayWormaldDSIncidenceTwoEndpointProfile
                        D S.1 z.2.1 e.1.2 e.2.2
                  else 0
              else 0 := hbound
    _ = K *
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
              ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
                if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                    z.1.1 z.2.1 e then
                  if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                      D S.1 z e then
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1 e.1.1 e.2.1 *
                      mckayWormaldDSIncidenceTwoEndpointProfile
                        D S.1 z.2.1 e.1.2 e.2.2
                  else 0
                else 0 := by
        exact congrArg (fun x => K * x) (hprofileSum.symm.trans hguardShape)
    _ = _ := by
        rw [hcarrier']

end
end
end Games.FeigeKilian
