import UniqueGames.ConstantRegime.InfluenceList.Borell.RhoComparison

/-!
# Smoothing correlation choice for the product-replacement route

The finite `SmoothedProductReplacementParameters` package needs one specific
factorization `rho = rhoPrime * lam^2`.  The paper chooses this factorization
after the local error is fixed, so the rho-comparison allowance can be paid by
continuity of the balanced Borell benchmark.  This file formalizes that
parameter choice.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Analytic smoothed low-degree availability for every smoothing factorization
above the target correlation.

This is the natural paper-facing assumption after the correlation-choice
bookkeeping has been separated out: the analytic theorem may be applied at any
`rhoPrime ∈ (rho, 1)` with `rho = rhoPrime * lam^2`.
-/
def TwoFunctionSmoothedLowDegreeLinearReplacementAvailableForSmoothingQary
    (q : ℕ) [NeZero q] (rho : ℝ) : Prop :=
  ∀ {rhoPrime lam : ℝ},
    rho < rhoPrime →
    rhoPrime < 1 →
    0 < lam →
    lam < 1 →
    rho = rhoPrime * lam ^ (2 : ℕ) →
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q
        rhoPrime lam

/--
Build the smoothed product-replacement parameter package using the paper's
correlation choice.

The proof splits the local error into the four real losses in the route:
mean-continuity, analytic replacement, Fourier tail, and rho-comparison.  It
then chooses `rhoPrime, lam` from continuity of the balanced Borell benchmark
and asks the analytic theorem at that chosen smoothing factorization.
-/
theorem smoothedProductReplacementExists_of_smoothingAvailable
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q)
    (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableForSmoothingQary q rho) :
    SmoothedProductReplacementExistsQary q rho := by
  intro epsLocal hepsLocal
  let epsPart : ℝ := epsLocal / 4
  have hepsPart : 0 < epsPart := by
    unfold epsPart
    positivity
  rcases exists_smoothingFactor_near_target_with_borellGammaComparison
      q hq hrho0 hrho1 hepsPart with
    ⟨rhoPrime, lam, hrhoPrime_gt, hrhoPrime_lt,
      hlam_pos, hlam_lt, hrho_factor, hrho_compare⟩
  rcases exists_degree_for_crossFourierTail_le_div_q
      (q := q) (rho := rho) (eps := epsPart)
      (le_of_lt hrho0) hrho1 hepsPart with
    ⟨L, htail⟩
  have Hchosen :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableQary q
        rhoPrime lam :=
    H hrhoPrime_gt hrhoPrime_lt hlam_pos hlam_lt hrho_factor
  rcases Hchosen (L := L) (epsMean := epsPart) (epsSmooth := epsPart)
      hepsPart hepsPart with
    ⟨Λ, δ, hΛ, Hanalytic⟩
  refine ⟨?_⟩
  exact
    { rhoPrime := rhoPrime
      lam := lam
      L := L
      Λ := Λ
      δ := δ
      epsMean := epsPart
      epsSmooth := epsPart
      epsTail := epsPart
      epsRho := epsPart
      total_error := by
        unfold epsPart
        ring
      Lambda_nonneg := hΛ
      rho_factor := hrho_factor
      tail := htail
      rho_compare := hrho_compare
      analytic := Hanalytic }

/--
The smoothing-available analytic theorem implies the existential no-common
two-function theorem at the target correlation.
-/
theorem twoFunctionNoCommonExistence_of_smoothingAvailable
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q)
    (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableForSmoothingQary q rho) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q rho := by
  exact twoFunctionNoCommonExistence_of_smoothedProductReplacementExists
    (q := q) (rho := rho) (le_of_lt hrho0) (le_of_lt hrho1)
    (smoothedProductReplacementExists_of_smoothingAvailable
      (q := q) (rho := rho) hq hrho0 hrho1 H)

section
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Final folded-verifier closure from smoothing-available analytic replacement,
with the smoothing correlation chosen internally from the target local error.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_smoothingAvailable_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableForSmoothingQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 < θ ∧
            ∀ {N : ℕ},
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                (∃ F : G.FoldedProofFamily q,
                    1 - epsFinal ≤
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                  (∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                      ≤
                    1 - longCodeBorellPartitionMargin q
                      (longCodeRhoOfAlpha α) epsLocal / 4) := by
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have Hparams :
      SmoothedProductReplacementExistsQary q (longCodeRhoOfAlpha α) :=
    smoothedProductReplacementExists_of_smoothingAvailable
      (q := q) (rho := longCodeRhoOfAlpha α)
      hq hρ_strict.1 hρ_strict.2 H
  exact G.exists_degree_threshold_gapBounds_of_smoothedProductReplacement_actualBorellMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    Hparams hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

/--
Direct no-common folded-verifier closure from smoothing-available analytic
replacement, using the no-common list-size budget rather than the product-score
budget.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_smoothingAvailable_noCommon_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableForSmoothingQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ,
        0 < θ ∧
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ F : G.FoldedProofFamily q,
                  1 - epsFinal ≤
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                (∀ F : G.FoldedProofFamily q,
                  G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                    ≤
                  1 - longCodeBorellPartitionMargin q
                    (longCodeRhoOfAlpha α) epsLocal / 2) := by
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have Hnc :
      TwoFunctionNoCommonInfluenceInvarianceExistsQary q
        (longCodeRhoOfAlpha α) :=
    twoFunctionNoCommonExistence_of_smoothingAvailable
      (q := q) (rho := longCodeRhoOfAlpha α)
      hq hρ_strict.1 hρ_strict.2 H
  exact G.exists_degree_threshold_gapBounds_of_twoFunctionNoCommon_actualMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    Hnc hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

end

end

end UniqueGames.ConstantRegime
