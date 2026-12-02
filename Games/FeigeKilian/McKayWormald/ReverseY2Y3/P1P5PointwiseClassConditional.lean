import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P1P5PointwiseClassClean

/-!
# McKay--Wormald: the fixed-`D` additive `P₁P₅` bound

For a fixed double-edge graph `D`, the `P₁P₅` class-fiber count of the reverse `Y₂Y₃`
switching is bounded by the exact six-cell prescribed-carrier sum. A pointwise relative-error
hypothesis on the prescribed-graph probabilities then splits that sum into its main-term part,
which the source-moment bound `Q` controls, and a signed collision-scale error mass, which is
kept inside the sum (`mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The pointwise collision-scale error mass for a fixed `D` and an error budget `b`: the sum,
over initial choices `z` and six-cell-distinct pairs `e`, of `2 ^ (source double-link count)`
times the graph-class main term of the non-diagonal residual carrier times `b z e` (the term is
`0` when no clean residual graph contains that carrier). -/
def mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (b : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ) : ℝ :=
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
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
                (fun _ : Fin n => d) * b z e
          else 0)
      else 0

set_option linter.constructorNameAsVariable false in
/-- Fixed-`D` additive `P₁P₅` class-fiber bound. Let the class index `i` have no loops, no
triple edges and `|E(D)|` double edges, and let `D` have a clean residual graph. If every prescribed-carrier probability equals
the graph-class main term times `1 + r z e` with `|r z e| ≤ b z e`, and the non-diagonal
main-term aggregate is at most `Q`, then the class-fiber count times the color factor, divided
by the number of clean residual graphs, is at most the class factor times
`Q + mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass D b`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_fixedD_classFiber_additive_of_pointwiseError
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (Q : ℝ)
    (r b : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hb : ∀ z e, 0 ≤ b z e)
    (hrBound : ∀ z e, |r z e| ≤ b z e)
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
    (hsource :
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D ≤ Q) :
    ((mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
      mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor (n := n) (d := d) *
        (Q + mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass D b) := by
  let A : ℕ :=
    ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ P : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 P) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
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
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
        else 0
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  have hpoint :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalFixedD_sixCellMainTerm_of_pointwiseRelativeError
      D hcard r hr b hb hrBound
  dsimp only at hpoint
  rcases hpoint with ⟨R, hratio, _, hRerror⟩
  have hratio' :
      ((C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D * (1 + R) := by
    exact hratio
  have hRerror' :
      |R| * mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D ≤
        mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass D b := by
    simpa [mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass] using hRerror
  have hmain_nonneg :
      0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
        (d := d) D := by
    unfold mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
    apply Finset.sum_nonneg
    intro z hz
    apply Finset.sum_nonneg
    intro e he
    unfold mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
    by_cases hcell :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · simp only [hcell, ↓reduceIte]
      by_cases hpositive :
          0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                D z e))
      · simp only [hpositive, ↓reduceIte]
        exact mul_nonneg (by positivity)
          (mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
            D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e)
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint
              D z e))
      · simp [hpositive]
    · simp [hcell]
  have hA_le : A ≤ K * C := by
    simpa [A, C, K] using
      mckayWormaldDSwitchingReverseY2Y3P1P5_fixedD_total_portAssignment_card_le_sixCellPrescribedCarrierAggregate
        (d := d) D
  have hcleanreal :
      0 < (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
    exact_mod_cast hcard
  have hcond :
      ((mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
      (((K * C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
    rw [mckayWormaldDSwitchingReverseY2Y3P1P5_fixedD_classFiberCardMulColorFactor_eq_portAssignmentCard
      D hiell hidouble hit]
    apply div_le_div_of_nonneg_right _ (le_of_lt hcleanreal)
    exact_mod_cast hA_le
  have hmain_add_error :
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D * (1 + R) ≤
        Q + mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass D b := by
    calc
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) =
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D +
            mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
              (d := d) D * R := by ring
      _ ≤ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D + |R| *
              mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                (d := d) D := by
        have hmul := mul_le_mul_of_nonneg_left (le_abs_self R) hmain_nonneg
        calc
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                (d := d) D +
              mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                (d := d) D * R ≤
              mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                (d := d) D +
              mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                (d := d) D * |R| :=
            by
              simpa [add_comm] using
                (add_le_add_right hmul
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                    (d := d) D))
          _ = _ := by ring
      _ ≤ Q + mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass D b :=
        add_le_add hsource hRerror'
  calc
    ((mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (((K * C : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := hcond
    _ = (K : ℝ) *
        (((C : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
      rw [Nat.cast_mul]
      ring
    _ = (K : ℝ) *
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D * (1 + R)) := by rw [hratio']
    _ ≤ (K : ℝ) *
        (Q + mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass D b) := by
      exact mul_le_mul_of_nonneg_left hmain_add_error (by positivity)
    _ = mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor (n := n) (d := d) *
        (Q + mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass D b) := by
      simp [K, mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor]

end
end
end Games.FeigeKilian
