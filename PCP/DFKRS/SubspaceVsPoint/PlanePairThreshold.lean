import PCP.DFKRS.SubspaceVsPoint.Claims47To416
import PCP.RazSafra.HighDimensionReduction

/-!
# DFKRS's plane-pair threshold in all dimensions

This bridge isolates the higher-dimensional premise in Raz–Safra Theorem 9.
It gives the stronger common-encoding bound and the not-both-permissible
event used in DFKRS Lemma 4.6.
-/

namespace PCP.DFKRS.SubspaceVsPoint.Claims

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- The common-encoding estimate with explicit, field-independent constants. -/
theorem impermissibleAcceptProb_le_of_lemma46Threshold
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) {ρ : ℝ}
    (hT : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (hthr : rsLemma46Threshold (F := F) d r 65 4 ρ) (hρ : 0 ≤ ρ) :
    RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) T ρ ≤ 65 * ρ := by
  have hbase := RazSafra.rs97_theorem9_of_highDimPlanePairEstimate hHigh T hT hρ
  have hscale := RazSafra.rs97ErrorScalePlus_nonneg (F := F) d r 4
  change 65 * RazSafra.rs97ErrorScalePlus (F := F) d r 4 < ρ at hthr
  linarith

theorem razSafra_lemma46_pairError (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (d r : ℕ) (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) d r C c ρ →
        0 ≤ ρ →
        RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane ρ ≤ C * ρ :=
  ⟨65, 4, by norm_num, by norm_num, fun _ _ T _ hT hthr hρ =>
    impermissibleAcceptProb_le_of_lemma46Threshold hHigh T hT hthr hρ⟩

theorem razSafra_lemma46_notBothPlanewise (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (d r : ℕ) (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) d r C 4 ρ →
        0 ≤ ρ →
        rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane ρ ≤ C * ρ :=
  ⟨65, by norm_num, fun F _ _ _ _ r T ρ hT hthr hρ =>
    (rs97PlaneSetNotBothPlanewiseAcceptProb_le_impermissibleAcceptProb (r := r) T ρ).trans
      (impermissibleAcceptProb_le_of_lemma46Threshold hHigh T hT hthr hρ)⟩

end PCP.DFKRS.SubspaceVsPoint.Claims
