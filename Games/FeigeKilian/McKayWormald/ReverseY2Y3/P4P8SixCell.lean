import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P4P8WeightedProfile

/-!
# McKay--Wormald: the six-cell `P₄/P₈` endpoint fibers

For a fixed double-link graph `D` and clean residual graph `S`, the `P₄/P₈` port-assignment count
is first restricted by the clean six-cell guard and only then reindexed to products of endpoint
profiles, each term carrying the factorial factor `(d-2)!² · d!^(n-2)`. Restricting first keeps
visible the two cross-cell exclusions that the non-diagonal carrier requires.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The `P₄/P₈` port-assignment count is at most the endpoint-fiber sum restricted by the full
six-cell clean-overlap guard, each admissible endpoint tuple contributing
`(d-2)!² · d!^(n-2)`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_sixCellEndpointFiberSum
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if
            mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
              x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
          then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
          else 0 := by
  have hexact :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_eq_endpointFiberSum
      (d := d) D S hdisjoint
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := hexact
    _ ≤ ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      apply Finset.sum_le_sum
      intro x hx
      let E := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
          ¬ mckayWormaldDSwitchingReverseY1
            (mckayWormaldDSPortAssignmentPairing D S A) z}
      let F := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
      have hEF : Fintype.card E ≤ Fintype.card F := by
        let f : E → F := fun A => ⟨A.1, A.2.1⟩
        exact Fintype.card_le_of_injective f (by
          intro A B hAB
          apply Subtype.ext
          exact congrArg (fun C : F => C.1) hAB)
      by_cases hs : mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x
      · have hcell : z.1.1 ≠ z.2.1 := by
          intro hcell
          rcases hs.1 with hD | hS
          · rw [← hcell] at hD
            exact D.irrefl hD
          · rw [← hcell] at hS
            exact S.irrefl hS
        by_cases hfirst : x.1.1 = x.1.2
        · have hzero :=
            mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_firstPair_collision
              D S z x hfirst
          have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
              D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
            simp [hfirst]
          rw [ite_eq_left hs, ite_eq_right htarget]
          simpa [F, hzero] using hEF
        · by_cases hsecond : x.2.1 = x.2.2
          · have hzero :=
              mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_secondPair_collision
                D S z x hsecond
            have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
                D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                    (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
              simp [hsecond]
            rw [ite_eq_left hs, ite_eq_right htarget]
            simpa [F, hzero] using hEF
          · by_cases hE : Fintype.card E = 0
            · rw [ite_eq_left hs]
              change Fintype.card E ≤ _
              by_cases htarget :
                  mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                      (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
              · rw [ite_eq_left htarget]
                simp [hE]
              · rw [ite_eq_right htarget]
                simp [hE]
            · have hEpos : 0 < Fintype.card E := Nat.pos_of_ne_zero hE
              obtain ⟨A⟩ := Fintype.card_pos_iff.mp hEpos
              have hcellbad :
                  ¬ mckayWormaldDSwitchingReverseCellBadChoice
                    (mckayWormaldDSPortAssignmentPairing D S A.1) z := by
                intro hbad
                exact A.2.2 (Or.inr hbad)
              have hcellsA :=
                mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice
                  (mckayWormaldDSPortAssignmentPairing D S A.1) z hcellbad
              have hcellsA' :
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                    (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z
                      (mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A.1 z)) := by
                simpa [mckayWormaldDSwitchingReverseY3CellSixCellsDistinct,
                  mckayWormaldDSwitchingSixCellsDistinct,
                  mckayWormaldDSwitchingCellMap,
                  mckayWormaldDSwitchingReverseLabelOfInitialChoice,
                  mckayWormaldDSPortAssignmentPairing,
                  mckayWormaldDSPortAssignmentMate,
                  mckayWormaldDSwitchingReverseY3PortEndpointCellTuple,
                  mckayWormaldDSwitchingReverseY3PortEndpointTuple] using hcellsA
              have hcells :
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                    (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x) := by
                rw [← A.2.1]
                exact hcellsA'
              have htarget :
                  mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                      (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x) :=
                ⟨hs, hfirst, hsecond, hcells⟩
              rw [ite_eq_left hs, ite_eq_left htarget]
              change Fintype.card E ≤ K
              calc
                Fintype.card E ≤ Fintype.card F := hEF
                _ = K := by
                  have hfactorial :=
                    mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_factorial
                      D S z x hprofile hcell hfirst hsecond
                  simpa [F, K] using hfactorial
      · have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
            D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
          intro h
          exact hs h.1
        rw [ite_eq_right hs, ite_eq_right htarget]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0 := by
      rfl
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
            else 0 := by
      simp [K]

/-- The bound of `mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_sixCellEndpointFiberSum`
reindexed by endpoint cells: the `P₄/P₈` port-assignment count is at most the sum over supported
six-cell-distinct endpoint pairs of `(d-2)!² · d!^(n-2)` times the two endpoint profiles. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_sixCellProfileAggregate
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if
            mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
          then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0 := by
      simpa [K] using
        (mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_sixCellEndpointFiberSum
          D S hprofile hdisjoint)
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
            then
              K *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      have hprofile' :=
        mckayWormaldDSwitchingReverseY2Y3P4P8EndpointCellWeightedNoncollision_eq_profile
          D S hdisjoint z
            (fun e =>
              if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
              then K else 0)
      calc
        (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0) =
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 then
              if
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
              then K else 0
            else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hP :
                  mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
              · by_cases hQ :
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                      (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
                · simp [hP, hQ]
                · simp [hP, hQ]
              · have hPQ :
                    ¬ (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                      x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                        (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
                  intro h
                  exact hP ⟨h.1, h.2.1, h.2.2.1⟩
                simp [hP, hPQ]
        _ = ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
              (if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
                then K else 0) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
              simpa using hprofile'
        _ = ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
            then
              K *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
              apply Finset.sum_congr rfl
              intro e he
              by_cases hcell :
                  mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e
              · by_cases hQ :
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
                · simp [hcell, hQ]
                · simp [hcell, hQ]
              · simp [hcell]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
            then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      rfl

end
end
end Games.FeigeKilian
