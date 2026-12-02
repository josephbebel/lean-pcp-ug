import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P4P8PortAggregate

/-!
# McKay--Wormald: the `P₄/P₈` relative errors

The `P₄/P₈` prescribed carrier is disjoint from the fixed double-link graph `D`, so its clean
residual-graph ratios can be aggregated with their signed relative errors kept. The main result
bounds the fixed-`D` `P₄/P₈` port-assignment count by the factorial factor times the `P₄/P₈`
main-term aggregate, up to a relative error at most the uniform bound `B`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The `P₄/P₈` non-diagonal carrier is edge-disjoint from `D`; this follows from the `P₁/P₅`
case through the endpoint-pair swap. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_disjoint
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Disjoint D
      (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e) := by
  rw [← mckayWormaldDSwitchingReverseY2Y3P1P5_carrier_swap_eq_P4P8 D z e]
  exact mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint
    D z (mckayWormaldDSwitchingReverseY3SwapEndpointCells e)

/-- Fixed-`D` `P₄/P₈` aggregation with relative errors. If each prescribed-carrier probability
equals the graph-class main term times `1 + r z e` with `|r z e| ≤ B`, then the port-assignment
count divided by the number of clean residual graphs is at most
`(d-2)!² · d!^(n-2)` times the `P₄/P₈` main-term aggregate times `1 + R`, for some `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalFixedD_sixCellMainTerm_of_relativeError
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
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
              (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (B : ℝ)
    (hrBound : ∀ z e, |r z e| ≤ B)
    (hB : 0 ≤ B) :
    let A : ℕ :=
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ P : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S.1 P) z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw
                (mckayWormaldDSPortAssignmentPairing D S.1 P) z}
    let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
    ∃ R : ℝ,
      ((A : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (K : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) ∧
      |R| ≤ B := by
  dsimp only
  let A : ℕ :=
    ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ P : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 P) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S.1 P) z}
  let C : ℕ :=
    ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            z.1.1 z.2.1 e then
          2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
        else 0
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let valid :
      (mckayWormaldDSwitchingReverseInitialChoice n d ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → Prop := fun x =>
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
        x.1.1.1 x.1.2.1 x.2 ∧
      0 < Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
            D x.1 x.2))
  let a :
      (mckayWormaldDSwitchingReverseInitialChoice n d ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x =>
    if valid x then
      ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
          D x.1 x.2 : ℕ) : ℝ) *
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
              D x.1 x.2))
          (fun _ : Fin n => d)
    else 0
  let r' :
      (mckayWormaldDSwitchingReverseInitialChoice n d ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x => r x.1 x.2
  have ha : ∀ x ∈ Finset.univ.filter valid, 0 ≤ a x := by
    intro x hx
    have hxvalid : valid x := (Finset.mem_filter.mp hx).2
    have hmain :
        0 ≤ mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
              D x.1 x.2))
          (fun _ : Fin n => d) := by
      exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
        D
        (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
          D x.1 x.2)
        (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_disjoint
          D x.1 x.2)
    dsimp [a]
    rw [ite_eq_left hxvalid]
    exact mul_nonneg (by positivity) hmain
  have hr' : ∀ x ∈ Finset.univ.filter valid, |r' x| ≤ B := by
    intro x hx
    simpa [r'] using hrBound x.1 x.2
  obtain ⟨R, hRsum, hRbound⟩ :=
    mckayWormald_finite_weighted_relativeError_exists
      (s := Finset.univ.filter valid) (a := a) (r := r') (B := B) ha hr' hB
  have hratio_insert :
      (((C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              ((Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                    D z e)) : ℝ) /
                (Fintype.card
                  (mckayWormaldCleanResidualGraph (d := d) D) : ℝ))
          else 0 := by
    have hclean :
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcard)
    dsimp [C]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_zero]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · simp [h]
      field_simp [hclean]
    · simp [h]
  have hsum_insert :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                    D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                        D z e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0) =
      ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases hcell :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · by_cases hclean :
          0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                D z e))
      · simp [valid, a, r', hcell, hclean, mul_assoc]
      · simp [hcell, hclean]
    · simp [hcell]
  have hsum_main :
      (∑ x ∈ Finset.univ.filter valid, a x) =
        mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
          (d := d) D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    unfold
      mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
      mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermSummand
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases hcell :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · by_cases hclean :
          0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                D z e))
      · simp [valid, a, hcell, hclean]
      · simp [a, hcell, hclean]
    · simp [a, hcell]
  have hprob :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              ((Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                    D z e)) : ℝ) /
                (Fintype.card
                  (mckayWormaldCleanResidualGraph (d := d) D) : ℝ))
          else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                    D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                        D z e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0 := by
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases h :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · simp [h, hr z e]
    · simp [h]
  have hratio :
      ((C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
          (d := d) D * (1 + R) := by
    rw [hratio_insert, hprob]
    calc
      _ = ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := hsum_insert
      _ = (∑ x ∈ Finset.univ.filter valid, a x) * (1 + R) := hRsum
      _ = _ := by rw [hsum_main]
  have hcond :
      ((A : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≤
      (((K * C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
    apply div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast
      (by
        simpa [A, C, K] using
          (mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_total_portAssignment_card_le_sixCellPrescribedCarrierAggregate
            (d := d) D))
  refine ⟨R, ?_, hRbound⟩
  calc
    ((A : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≤
        (((K * C : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := hcond
    _ = (K : ℝ) *
          (((C : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
      rw [Nat.cast_mul]
      ring
    _ = (K : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) := by
      rw [hratio]
      ring

end
end
end Games.FeigeKilian
