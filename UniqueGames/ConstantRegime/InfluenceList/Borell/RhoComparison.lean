import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.SmoothingParameters
import UniqueGames.ConstantRegime.InfluenceList.Smoothed.ProductReplacement
import Gaussian.Bivariate.RhoContinuity

/-!
# Balanced Borell benchmark comparison under smoothing

The smoothed two-endpoint route writes the target correlation as
`rho = rhoPrime * lam^2` and applies the analytic theorem at `rhoPrime`.
This file proves the corresponding benchmark comparison at the balanced mean:
by choosing `rhoPrime` close enough to `rho`, the balanced Borell profile at
`rhoPrime` is within the requested local error of the target benchmark.
-/

namespace UniqueGames.ConstantRegime

open Gaussian

noncomputable section

/--
At a balanced q-ary mean with `q ≥ 2`, `borelGamma rho (1/q)` is continuous as
a function of the correlation parameter on `(0,1)`.
-/
theorem borelGamma_continuousAt_rho_balanced
    (q : ℕ) [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q) (hrho : 0 < rho ∧ rho < 1) :
    ContinuousAt (fun r : ℝ => borelGamma r (1 / q)) rho := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne_nat : q ≠ 0 := NeZero.ne q
  have hq_ge_two : (2 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hmu_pos : 0 < (1 / q : ℝ) := one_div_pos.mpr hq_pos
  have hmu_lt_one : (1 / q : ℝ) < 1 := by
    rw [div_lt_iff₀ hq_pos]
    linarith
  have hnot_mu_le_zero : ¬ (1 / q : ℝ) ≤ 0 := not_le.mpr hmu_pos
  have hnot_one_le_mu : ¬ (1 : ℝ) ≤ (1 / q : ℝ) :=
    not_le.mpr hmu_lt_one
  have hnot_inv_le_zero : ¬ (q : ℝ)⁻¹ ≤ 0 := by
    simpa [one_div] using hnot_mu_le_zero
  have hnot_one_le_inv : ¬ (1 : ℝ) ≤ (q : ℝ)⁻¹ := by
    simpa [one_div] using hnot_one_le_mu
  have hcont :=
    Gaussian.bivariateGaussian_rectangleCDF_continuousAt_rho
      (a := stdNormalQuantile (1 / q : ℝ))
      (b := stdNormalQuantile (1 / q : ℝ)) hrho
  simpa [borelGamma, borellJ, one_div, hq_ne_nat, hnot_inv_le_zero,
    hnot_one_le_inv] using hcont

/--
Choose the smoothing factorization so that the balanced Borell benchmark at the
analytic correlation `rhoPrime` is within `eps / q` of the target benchmark at
`rho`.
-/
theorem exists_smoothingFactor_near_target_with_borellGammaComparison
    (q : ℕ) [NeZero q] {rho eps : ℝ}
    (hq : 2 ≤ q)
    (hrho0 : 0 < rho) (hrho1 : rho < 1) (heps : 0 < eps) :
    ∃ rhoPrime lam : ℝ,
      rho < rhoPrime ∧
      rhoPrime < 1 ∧
      0 < lam ∧
      lam < 1 ∧
      rho = rhoPrime * lam ^ (2 : ℕ) ∧
      BorellGammaRhoComparisonAtBalancedMean q rhoPrime rho eps := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hallow_pos : 0 < eps / q := div_pos heps hq_pos
  have hcont :=
    borelGamma_continuousAt_rho_balanced
      (q := q) hq ⟨hrho0, hrho1⟩
  rcases (Metric.continuousAt_iff.mp hcont) (eps / q) hallow_pos with
    ⟨eta, heta_pos, heta_close⟩
  rcases exists_smoothingFactor_near_target hrho0 hrho1 heta_pos with
    ⟨rhoPrime, lam, hrhoPrime_gt, hrhoPrime_lt, hrhoPrime_close,
      hlam_pos, hlam_lt, hfactor⟩
  have hdist : dist rhoPrime rho < eta := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hrhoPrime_gt))]
    exact hrhoPrime_close
  have hgamma_dist :
      dist (borelGamma rhoPrime (1 / q)) (borelGamma rho (1 / q))
        < eps / q :=
    heta_close (x := rhoPrime) hdist
  have hgamma_abs :
      |borelGamma rhoPrime (1 / q) - borelGamma rho (1 / q)| < eps / q := by
    simpa [Real.dist_eq] using hgamma_dist
  have hcompare :
      BorellGammaRhoComparisonAtBalancedMean q rhoPrime rho eps := by
    unfold BorellGammaRhoComparisonAtBalancedMean
    have hlower := (abs_sub_lt_iff.mp hgamma_abs).1
    exact le_of_lt (by linarith)
  exact ⟨rhoPrime, lam, hrhoPrime_gt, hrhoPrime_lt,
    hlam_pos, hlam_lt, hfactor, hcompare⟩

end

end UniqueGames.ConstantRegime
