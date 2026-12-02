import UniqueGames.ConstantRegime.InfluenceList.Borell.CompactCalculus

/-!
# Doob endpoint from a smoothed variance-profile estimate

Compact regularized-Borell calculus supplies the local Doob fiber replacement
used in the tail-profile argument. This module combines that replacement with
a dimension-free smoothed Doob variance-profile estimate to obtain the
paper-facing no-common endpoint. The variance-profile estimate remains an
explicit analytic input.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Compact regularized-Borell calculus supplies one uniform Doob fiber replacement
constant for each selected `rhoPrime, delta` pair.
-/
theorem exists_smoothedDoobFiberReplacementAvailableAtScalars
    {q : ℕ} [NeZero q] {rhoPrime delta : ℝ}
    (hrhoPrime : 0 < rhoPrime ∧ rhoPrime < 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < 1 / 2) :
    ∃ C : ℝ,
      0 < C ∧
        SmoothedDoobFiberReplacementAvailableAtScalars
          q rhoPrime delta C := by
  rcases exists_regularizedBorellCompactDerivativeControls
      (ρ := rhoPrime) (δ := delta)
      hrhoPrime.1 hrhoPrime.2 hdelta_pos hdelta_lt with
    ⟨C₃, c₀, hcompact⟩
  have hpointwise :
      RegularizedBorellUnitSquarePointwiseTaylorConcavityControls
        rhoPrime delta C₃ c₀ :=
    regularizedBorellCompactPointwiseCalculus
      hrhoPrime hdelta_pos hdelta_lt hcompact
  exact
    exists_smoothedDoobFiberReplacementAvailableAtScalars_of_unitSquarePointwiseTaylorControls
      (q := q) (rhoPrime := rhoPrime) (delta := delta)
      (C₃ := C₃) (c₀ := c₀)
      hrhoPrime.1 hrhoPrime.2 hdelta_pos hdelta_lt hpointwise

/--
For fixed selected scalars, the proved compact Borell replacement theorem plus
the remaining smoothed variance-profile estimate give the core Doob
availability.  The only unproved analytic field is `varianceAvailable`.
-/
theorem exists_smoothedDoobNoCommonCoreAvailableAtScalars_of_varianceProfile
    {q : ℕ} [NeZero q] {rhoPrime lam delta H varianceH : ℝ}
    (hrhoPrime : 0 < rhoPrime ∧ rhoPrime < 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < 1 / 2)
    (hvarianceH : 0 ≤ varianceH)
    (hH : (q : ℝ) * varianceH ≤ H)
    (varianceAvailable :
      SmoothedDoobUniformVarianceProfileBound q lam varianceH) :
    ∃ C : ℝ,
      0 < C ∧
        SmoothedDoobNoCommonCoreAvailableAtScalars
          q rhoPrime lam delta C H := by
  rcases exists_smoothedDoobFiberReplacementAvailableAtScalars
      (q := q) (rhoPrime := rhoPrime) (delta := delta)
      hrhoPrime hdelta_pos hdelta_lt with
    ⟨C, hC, fiberAvailable⟩
  refine ⟨C, hC, ?_⟩
  exact
    smoothedDoobNoCommonCoreAvailableAtScalars_of_fiberAndVarianceProfile
      (q := q) (rhoPrime := rhoPrime) (lam := lam)
      (delta := delta) (C := C) (H := H)
      (varianceH := varianceH)
      hvarianceH hH fiberAvailable varianceAvailable

/--
Paper-facing Doob no-common existence after all compact Borell and scalar
bookkeeping has been internalized.  What remains is precisely the
dimension-free smoothed variance-profile theorem for each selected smoothing
factor `lam`.
-/
theorem smoothedDoobNoCommonExists_of_varianceProfile
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (varianceProfile :
      ∀ {lam : ℝ},
        (0 ≤ lam ∧ lam ≤ 1) →
          ∃ H varianceH : ℝ,
            0 < H ∧
              0 ≤ varianceH ∧
              (q : ℝ) * varianceH ≤ H ∧
              SmoothedDoobUniformVarianceProfileBound q lam varianceH) :
    SmoothedDoobNoCommonExistsQary q rho := by
  refine
    smoothedDoobNoCommonExists_of_coreAvailableAtSelectedScalars
      (q := q) (rho := rho) hq hrho ?_
  intro rhoPrime lam delta hrhoPrime hlam hdelta_pos hdelta_lt
  rcases varianceProfile hlam with
    ⟨H, varianceH, hHpos, hvarianceH, hHbound, hvariance⟩
  rcases
    exists_smoothedDoobNoCommonCoreAvailableAtScalars_of_varianceProfile
      (q := q) (rhoPrime := rhoPrime) (lam := lam)
      (delta := delta) (H := H) (varianceH := varianceH)
      hrhoPrime hdelta_pos hdelta_lt hvarianceH hHbound hvariance with
    ⟨C, hC, hcore⟩
  exact ⟨C, H, hC, hHpos, hcore⟩

/--
The same endpoint in the standard two-function no-common form used by the
fiberwise/list-soundness layer.
-/
theorem twoFunctionNoCommonExistence_of_smoothedDoobVarianceProfile
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (varianceProfile :
      ∀ {lam : ℝ},
        (0 ≤ lam ∧ lam ≤ 1) →
          ∃ H varianceH : ℝ,
            0 < H ∧
              0 ≤ varianceH ∧
              (q : ℝ) * varianceH ≤ H ∧
              SmoothedDoobUniformVarianceProfileBound q lam varianceH) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q rho := by
  exact
    twoFunctionNoCommonExistence_of_smoothedDoobNoCommonExists
      (q := q) (rho := rho)
      (smoothedDoobNoCommonExists_of_varianceProfile
        (q := q) (rho := rho) hq hrho varianceProfile)

section
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Final folded-verifier gap from the Doob route after compact Borell calculus,
fiber replacement, scalar choices, and tail bookkeeping have all been
internalized.  The only remaining analytic input is the smoothed
variance-profile theorem.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_smoothedDoobVarianceProfile_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (varianceProfile :
      ∀ {lam : ℝ},
        (0 ≤ lam ∧ lam ≤ 1) →
          ∃ H varianceH : ℝ,
            0 < H ∧
              0 ≤ varianceH ∧
              (q : ℝ) * varianceH ≤ H ∧
              SmoothedDoobUniformVarianceProfileBound q lam varianceH)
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
      ν ≤ longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal ∧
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
  have hrho := longCodeRhoOfAlpha_pos_lt_one hα
  exact G.exists_degree_threshold_gapBounds_of_twoFunctionNoCommon_actualMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (twoFunctionNoCommonExistence_of_smoothedDoobVarianceProfile
      (q := q) (rho := longCodeRhoOfAlpha α) hq hrho varianceProfile)
    hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

end

end

end UniqueGames.ConstantRegime
