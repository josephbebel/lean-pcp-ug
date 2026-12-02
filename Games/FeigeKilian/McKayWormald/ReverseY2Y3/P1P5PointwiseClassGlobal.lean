import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P1P5PointwiseClassConditional

/-!
# McKay--Wormald: global-scale pointwise `P₁P₅` class bound

The global finite-scale hypotheses (on the edge count `M` and the maximum degrees) supply the
local side conditions of the pointwise probability estimate for every prescribed six-cell
carrier. With the relative-error budget
`mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget` this gives the fixed-`D`
additive bound `mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound` for every `D` in
the class. The budget is kept pointwise; no maximum over prescribed carriers is taken.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The relative-error budget for one six-cell prescribed carrier `C`:
`40 · (loop upper collision scale of D ⊔ C) · |E(C)| / M`, where `C` is the non-diagonal
residual carrier of `(z, e)`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget
    {n d M : ℕ} (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℝ :=
  40 * ((mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport
      (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
    (fun _ : Fin n => d) : ℝ) *
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ) /
    (M : ℝ)

set_option linter.constructorNameAsVariable false in
/-- Under the global scale hypotheses (`M = (∑ d)/2 > 0`, maximum degree at least `1`, and the
two inequalities `hH`, `hq` relating the double-profile edge count and the maximum degrees to
`M`), the fixed-`D` additive class-fiber bound holds for the class index `i` with error mass
given by `mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound_of_global_scales
    {n d M : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM_eq : M = (∑ _v : Fin n, d) / 2)
    (hMpos : 0 < M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hH :
      ∀ (D : SimpleGraph (Fin n)),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        256 * mckayWormaldMultigraphEdgeCount
            (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M)
    (hq :
      ∀ (D : SimpleGraph (Fin n)),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
        4096 *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
              (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
                mckayWormaldSupportDegreeMaximum
                  (mckayWormaldLoopedSimpleGraphSupport D))) ≤ 2 * M)
    (Q : SimpleGraph (Fin n) → ℝ)
    (hsource :
      ∀ (D : SimpleGraph (Fin n)),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D ≤ Q D) :
    mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound i Q
      (fun D =>
        mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass (n := n) (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget
            (n := n) (d := d) (M := M) D)) := by
  unfold mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound
  intro D hmatch hcard
  let b :
      mckayWormaldDSwitchingReverseInitialChoice n d →
        ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ :=
    fun z e =>
      mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget
        (M := M) D z e
  have hport :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        2 * ((∑ _v : Fin n, d) / 2) :=
    mckayWormaldCleanResidualGraph_port_card_eq_twice_half_sum_of_card_pos D hcard
  have hprob (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      ∃ r : ℝ,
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
                (fun _ : Fin n => d) * (1 + r)
          else 0) ∧
        |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔
                mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
            (fun _ : Fin n => d) : ℝ) *
          ((mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    have hside :=
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_sideConditions_of_global_scales
        (M := M) D z e hg (hH D hmatch) (hq D hmatch hcard)
    rcases hside with ⟨hmass, hproduct, hsmall⟩
    exact
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
        D z e (by simpa [hM_eq] using hmass) (by simpa [hM_eq] using hproduct)
          (by simpa [hM_eq] using hsmall) hport hg
  let r :
      mckayWormaldDSwitchingReverseInitialChoice n d →
        ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ :=
    fun z e => Classical.choose (hprob z e)
  have hr (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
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
        else 0) := by
    dsimp [r]
    exact (Classical.choose_spec (hprob z e)).1
  have hb (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) : 0 ≤ b z e := by
    dsimp [b, mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget]
    positivity
  have hrBound (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) : |r z e| ≤ b z e := by
    dsimp [r]
    have hbound := (Classical.choose_spec (hprob z e)).2
    simpa [b, mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget, hM_eq] using hbound
  have hfixed :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_fixedD_classFiber_additive_of_pointwiseError
      D hiell hmatch hit hcard (Q D) r b hb hrBound hr
        (hsource D hmatch hcard)
  simpa [b] using hfixed

end
end
end Games.FeigeKilian
