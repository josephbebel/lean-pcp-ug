import Mathlib.Analysis.Convex.Deriv
import Invariance.Mossel.GaussianThreshold.Sheppard
import Gaussian.Borell.J.BaselineBound
import Gaussian.Bivariate.ZeroRectangle

/-!
# Gaussian optimization for the Majority Is Most Predictable theorem

In the proof of the Majority Is Most Predictable (MIMP) theorem of Mossel, *Gaussian bounds for
noise correlation of functions*, the second Boolean observable is the optimal predictor
`sgn(Tf)`, whose mean is not controlled by the hypotheses. The Gaussian step is therefore the
one-dimensional optimization

`4 StabThrmax(ρ; 1/2, ν) - 2ν ≤ (2/π) arcsin ρ`   for `0 ≤ ρ < 1` and `ν ∈ [0, 1]`,

whose maximum is attained at `ν = 1/2` (`balancedPredictabilityProfile_le_arcsin`).
-/

namespace Invariance.Mossel

open Gaussian

noncomputable section

/-- The Gaussian predictability profile `4 StabThrmax(ρ; 1/2, ν) - 2ν`, with first mean fixed to
`1/2`. -/
def balancedPredictabilityProfile (ρ ν : ℝ) : ℝ :=
  4 * stabThrMax₂ ρ (1 / 2) ν - 2 * ν

theorem stabThrMax₂_zero_half (ν : ℝ) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    stabThrMax₂ 0 (1 / 2) ν = (1 / 2 : ℝ) * ν := by
  by_cases hν0 : ν = 0
  · subst ν
    simp [stabThrMax₂, borellJ]
  · by_cases hν1 : ν = 1
    · subst ν
      norm_num [stabThrMax₂, borellJ]
    · have hνpos : 0 < ν := lt_of_le_of_ne hν.1 (Ne.symm hν0)
      have hνlt : ν < 1 := lt_of_le_of_ne hν.2 hν1
      have hlow : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ ν ≤ 0) := by
        intro h
        rcases h with h | h
        · norm_num at h
        · linarith
      have hcorner : ¬ ((1 / 2 : ℝ) ≥ 1 ∧ ν ≥ 1) := by
        intro h
        norm_num at h
      have hhalf_not_one : ¬ ((1 / 2 : ℝ) ≥ 1) := by norm_num
      have hν_not_one : ¬ (ν ≥ 1) := by linarith
      unfold stabThrMax₂ borellJ
      rw [ite_eq_right hlow]
      rw [ite_eq_right hcorner]
      rw [ite_eq_right hhalf_not_one]
      rw [ite_eq_right hν_not_one]
      rw [bivariateGaussian_zero_rectangle]
      rw [stdNormalQuantile_half]
      rw [stdNormalQuantile_spec ν hνpos hνlt]
      rw [stdNormalCDF_zero]

theorem balancedPredictabilityProfile_zero (ν : ℝ) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    balancedPredictabilityProfile 0 ν = 0 := by
  rw [balancedPredictabilityProfile, stabThrMax₂_zero_half ν hν]
  ring_nf

theorem hasDerivAt_balancedPredictabilityProfile
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 < ν ∧ ν < 1) :
    HasDerivAt (balancedPredictabilityProfile ρ)
      (4 * stdNormalCDF
        ((stdNormalQuantile (1 / 2 : ℝ) - ρ * stdNormalQuantile ν) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) - 2) ν := by
  have hρabs : |ρ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hJ :
      HasDerivAt (fun u : ℝ => stabThrMax₂ ρ (1 / 2) u)
        (stdNormalCDF
          ((stdNormalQuantile (1 / 2 : ℝ) - ρ * stdNormalQuantile ν) /
            Real.sqrt (1 - ρ ^ (2 : ℕ)))) ν := by
    simpa [stabThrMax₂] using
      (borellJ_hasDerivAt_y (1 / 2 : ℝ) ν ρ hρabs
        (by norm_num : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) hν)
  have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 ν := by
    simpa using (hasDerivAt_id ν).const_mul (2 : ℝ)
  have hderiv := (hJ.const_mul (4 : ℝ)).sub hlin
  change
    HasDerivAt
      ((fun y : ℝ => 4 * stabThrMax₂ ρ (1 / 2) y) - fun u : ℝ => 2 * u)
      (4 * stdNormalCDF
        ((stdNormalQuantile (1 / 2 : ℝ) - ρ * stdNormalQuantile ν) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) - 2) ν
  exact hderiv

theorem deriv_balancedPredictabilityProfile_nonneg_of_le_half
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hν : 0 < ν ∧ ν < 1) (hνhalf : ν ≤ 1 / 2) :
    0 ≤ deriv (balancedPredictabilityProfile ρ) ν := by
  rw [(hasDerivAt_balancedPredictabilityProfile hρ hν).deriv]
  have hq_nonpos : stdNormalQuantile ν ≤ 0 :=
    stdNormalQuantile_nonpos_of_le_half hν.1 hνhalf
  have hsqrt_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) := by
    apply Real.sqrt_pos.mpr
    nlinarith
  have harg_nonneg :
      0 ≤ (stdNormalQuantile (1 / 2 : ℝ) - ρ * stdNormalQuantile ν) /
        Real.sqrt (1 - ρ ^ (2 : ℕ)) := by
    rw [stdNormalQuantile_half]
    exact div_nonneg (by nlinarith) hsqrt_pos.le
  have hcdf_ge_half :
      (1 / 2 : ℝ) ≤
        stdNormalCDF
          ((stdNormalQuantile (1 / 2 : ℝ) - ρ * stdNormalQuantile ν) /
            Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
    have hmono := stdNormalCDF_strictMono.monotone harg_nonneg
    simpa [stdNormalCDF_zero] using hmono
  nlinarith

theorem stdNormalQuantile_nonneg_of_half_le
    {ν : ℝ} (hνhalf : (1 / 2 : ℝ) ≤ ν) (hνlt : ν < 1) :
    0 ≤ stdNormalQuantile ν := by
  by_contra hq
  have hqneg : stdNormalQuantile ν < 0 := lt_of_not_ge hq
  have hνpos : 0 < ν := by linarith
  have hq_cdf : stdNormalCDF (stdNormalQuantile ν) = ν :=
    stdNormalCDF_quantile_eq ν ⟨hνpos, hνlt⟩
  have hq_lt : stdNormalCDF (stdNormalQuantile ν) < stdNormalCDF 0 :=
    stdNormalCDF_strictMono hqneg
  linarith [hq_lt, stdNormalCDF_zero]

theorem deriv_balancedPredictabilityProfile_nonpos_of_half_le
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hν : 0 < ν ∧ ν < 1) (hhalfν : (1 / 2 : ℝ) ≤ ν) :
    deriv (balancedPredictabilityProfile ρ) ν ≤ 0 := by
  rw [(hasDerivAt_balancedPredictabilityProfile hρ hν).deriv]
  have hq_nonneg : 0 ≤ stdNormalQuantile ν :=
    stdNormalQuantile_nonneg_of_half_le hhalfν hν.2
  have hsqrt_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) := by
    apply Real.sqrt_pos.mpr
    nlinarith
  have harg_nonpos :
      (stdNormalQuantile (1 / 2 : ℝ) - ρ * stdNormalQuantile ν) /
        Real.sqrt (1 - ρ ^ (2 : ℕ)) ≤ 0 := by
    rw [stdNormalQuantile_half]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hsqrt_pos.le
  have hcdf_le_half :
      stdNormalCDF
          ((stdNormalQuantile (1 / 2 : ℝ) - ρ * stdNormalQuantile ν) /
            Real.sqrt (1 - ρ ^ (2 : ℕ)))
        ≤ (1 / 2 : ℝ) := by
    have hmono := stdNormalCDF_strictMono.monotone harg_nonpos
    simpa [stdNormalCDF_zero] using hmono
  nlinarith

theorem balancedPredictabilityProfile_continuousOn
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousOn (balancedPredictabilityProfile ρ) (Set.Icc (0 : ℝ) 1) := by
  have hJ :
      ContinuousOn (fun ν : ℝ => stabThrMax₂ ρ (1 / 2) ν)
        (Set.Icc (0 : ℝ) 1) := by
    exact stabThrMax₂_continuousOn_right_Icc hρ
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1)
  exact (hJ.const_mul (4 : ℝ)).sub
    ((continuousOn_id.const_mul (2 : ℝ)))

theorem balancedPredictabilityProfile_monotoneOn_left
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    MonotoneOn (balancedPredictabilityProfile ρ) (Set.Icc (0 : ℝ) (1 / 2)) := by
  have hcont :
      ContinuousOn (balancedPredictabilityProfile ρ) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (balancedPredictabilityProfile_continuousOn hρ).mono
      (by
        intro x hx
        exact ⟨hx.1, by linarith [hx.2]⟩)
  have hdiff :
      DifferentiableOn ℝ (balancedPredictabilityProfile ρ)
        (Set.Ioo (0 : ℝ) (1 / 2)) := by
    intro x hx
    exact (hasDerivAt_balancedPredictabilityProfile hρ
      ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
  have hderiv :
      ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 ≤ deriv (balancedPredictabilityProfile ρ) x := by
    intro x hx
    exact deriv_balancedPredictabilityProfile_nonneg_of_le_half hρ
      ⟨hx.1, by linarith [hx.2]⟩ hx.2.le
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont ?_ ?_
  · simpa [interior_Icc] using hdiff
  · simpa [interior_Icc] using hderiv

theorem balancedPredictabilityProfile_antitoneOn_right
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    AntitoneOn (balancedPredictabilityProfile ρ) (Set.Icc (1 / 2 : ℝ) 1) := by
  have hcont :
      ContinuousOn (balancedPredictabilityProfile ρ) (Set.Icc (1 / 2 : ℝ) 1) :=
    (balancedPredictabilityProfile_continuousOn hρ).mono
      (by
        intro x hx
        exact ⟨by linarith [hx.1], hx.2⟩)
  have hdiff :
      DifferentiableOn ℝ (balancedPredictabilityProfile ρ)
        (Set.Ioo (1 / 2 : ℝ) 1) := by
    intro x hx
    exact (hasDerivAt_balancedPredictabilityProfile hρ
      ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
  have hderiv :
      ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
        deriv (balancedPredictabilityProfile ρ) x ≤ 0 := by
    intro x hx
    exact deriv_balancedPredictabilityProfile_nonpos_of_half_le hρ
      ⟨by linarith [hx.1], hx.2⟩ hx.1.le
  refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) hcont ?_ ?_
  · simpa [interior_Icc] using hdiff
  · simpa [interior_Icc] using hderiv

theorem balancedPredictabilityProfile_le_at_half
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    balancedPredictabilityProfile ρ ν ≤
      balancedPredictabilityProfile ρ (1 / 2) := by
  by_cases hleft : ν ≤ 1 / 2
  · exact balancedPredictabilityProfile_monotoneOn_left hρ
      ⟨hν.1, hleft⟩ (by norm_num) hleft
  · have hhalfν : (1 / 2 : ℝ) ≤ ν := le_of_not_ge hleft
    exact balancedPredictabilityProfile_antitoneOn_right hρ
      (by norm_num) ⟨hhalfν, hν.2⟩ hhalfν

/--
For `0 ≤ ρ < 1` and `ν ∈ [0, 1]`, `4 StabThrmax(ρ; 1/2, ν) - 2ν ≤ (2/π) arcsin ρ`: against a
balanced halfspace the best threshold predictor has mean `ν = 1/2`, where Sheppard's formula gives
equality.
-/
theorem balancedPredictabilityProfile_le_arcsin
    {ρ ν : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hν : 0 ≤ ν ∧ ν ≤ 1) :
    balancedPredictabilityProfile ρ ν
      ≤ (2 / Real.pi) * Real.arcsin ρ := by
  by_cases hρpos : 0 < ρ
  · have hmax := balancedPredictabilityProfile_le_at_half
      (ρ := ρ) (ν := ν) ⟨hρpos, hρ1⟩ hν
    have hsheppard :=
      FiniteProbabilityMass.stabThrMax₂_half_half_eq_quarter_add_arcsin
        (ρ := ρ) ⟨by linarith, hρ1⟩
    calc
      balancedPredictabilityProfile ρ ν
          ≤ balancedPredictabilityProfile ρ (1 / 2) := hmax
      _ = (2 / Real.pi) * Real.arcsin ρ := by
          rw [balancedPredictabilityProfile, hsheppard]
          have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hπ]
          ring_nf
  · have hρeq : ρ = 0 := le_antisymm (le_of_not_gt hρpos) hρ0
    subst ρ
    simp [balancedPredictabilityProfile_zero ν hν]

end

end Invariance.Mossel
