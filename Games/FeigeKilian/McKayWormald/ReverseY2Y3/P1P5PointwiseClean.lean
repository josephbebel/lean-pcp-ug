import Games.FeigeKilian.McKayWormald.ReverseY2Y3.ProfileCases
import Games.FeigeKilian.McKayWormald.Lemma34.WeightedAggregate

/-!
# McKay--Wormald: pointwise-error aggregation for the non-diagonal `P₁P₅` cell

The six-cell average of the prescribed-carrier probabilities is compared with the non-diagonal
main-term aggregate when each probability carries its own relative error `r z e`, bounded by a
pointwise budget `b z e`. The collision scale of each prescribed residual carrier stays inside
the finite average. This is the weighted counterpart of the uniform-error estimates in
`Games.FeigeKilian.McKayWormald.ReverseY2Y3.P1P5UniformClean`, where `|r z e| ≤ B` for one
constant `B`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Six-cell `P₁P₅` aggregation with pointwise relative errors. If each prescribed-carrier
probability equals the graph-class main term times `1 + r z e` with `|r z e| ≤ b z e`, then the
weighted six-cell count `C`, divided by the number of clean residual graphs, equals the
non-diagonal main-term aggregate times `1 + R` for some `R` with `R = 0` when the aggregate
vanishes and `|R| · aggregate ≤ E`, where `E` is the main-term-weighted sum of the budgets. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalFixedD_sixCellMainTerm_of_pointwiseRelativeError
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (b : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hb : ∀ z e, 0 ≤ b z e)
    (hrBound : ∀ z e, |r z e| ≤ b z e) :
    let C : ℕ :=
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          else 0
    let E : ℝ :=
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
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
                    (fun _ : Fin n => d) * b z e
              else 0)
          else 0
    ∃ R : ℝ,
      ((C : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) ∧
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D = 0 → R = 0) ∧
      |R| * mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D ≤ E := by
  dsimp only
  let C : ℕ :=
    ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            z.1.1 z.2.1 e then
          2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
        else 0
  let E : ℝ :=
    ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            z.1.1 z.2.1 e then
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
                  (fun _ : Fin n => d) * b z e
            else 0)
        else 0
  let valid :
      (mckayWormaldDSwitchingReverseInitialChoice n d ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → Prop := fun x =>
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
        x.1.1.1 x.1.2.1 x.2 ∧
      0 < Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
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
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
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
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D x.1 x.2))
          (fun _ : Fin n => d) := by
      exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
        D
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
          D x.1 x.2)
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint
          D x.1 x.2)
    dsimp [a]
    rw [ite_eq_left hxvalid]
    exact mul_nonneg (by positivity) hmain
  have hb' : ∀ x ∈ Finset.univ.filter valid, 0 ≤ b x.1 x.2 := by
    intro x hx
    exact hb x.1 x.2
  have hr' : ∀ x ∈ Finset.univ.filter valid, |r' x| ≤ b x.1 x.2 := by
    intro x hx
    simpa [r'] using hrBound x.1 x.2
  obtain ⟨R, hRsum, hRzero, hRbound⟩ :=
    mckayWormald_finite_weighted_relativeError_exists_of_pointwise_bound
      (s := Finset.univ.filter valid) (a := a) (r := r')
      (b := fun x => b x.1 x.2) ha hb' hr'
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
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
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
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                    D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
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
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                D z e))
      · simp [valid, a, r', hcell, hclean, mul_assoc]
      · simp [hcell, hclean]
    · simp [hcell]
  have hsum_main :
      (∑ x ∈ Finset.univ.filter valid, a x) =
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    unfold
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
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
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                D z e))
      · simp [valid, a, hcell, hclean]
      · simp [a, hcell, hclean]
    · simp [a, hcell]
  have herror_insert :
      (∑ x ∈ Finset.univ.filter valid, a x * b x.1 x.2) = E := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    dsimp [E]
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
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                D z e))
      · simp [valid, a, hcell, hclean, mul_assoc]
      · simp [hcell, hclean]
    · simp [hcell]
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
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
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
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                    D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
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
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D * (1 + R) := by
    rw [hratio_insert, hprob]
    calc
      _ = ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := hsum_insert
      _ = (∑ x ∈ Finset.univ.filter valid, a x) * (1 + R) := hRsum
      _ = _ := by rw [hsum_main]
  have hRzero' :
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D = 0 → R = 0 := by
    intro hzero
    apply hRzero
    rw [hsum_main]
    exact hzero
  have hRerror :
      |R| * mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D ≤ E := by
    calc
      |R| * mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D = |R| * (∑ x ∈ Finset.univ.filter valid, a x) := by
            rw [hsum_main]
      _ ≤ ∑ x ∈ Finset.univ.filter valid, a x * b x.1 x.2 := hRbound
      _ = E := herror_insert
  exact ⟨R, hratio, hRzero', hRerror⟩

end
end
end Games.FeigeKilian
