import Gaussian.RobustBorell.DerivativeChain.TimeChoice.PaperMoment
import Gaussian.RobustBorell.SmoothedHalfspace.DerivChainCdf
import Gaussian.RobustBorell.SmoothedHalfspace.DerivChainHalfspace
import Gaussian.RobustBorell.DerivativeChain.ScaledD0
import Gaussian.RobustBorell.Assembly.RtOneLeBorell
import Gaussian.RobustBorell.Poincare.SideHermiteGrowth
import Gaussian.RobustBorell.Poincare.SideVtBasics
import Gaussian.RobustBorell.Poincare.SideHermiteVt
import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# Section 6 approximation from the derivative chain on a window `[a,1]`

Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, picks a time at
which the derivative of `s ↦ R_s` is small. Here the time `t₀ ∈ (a,1)` is chosen by the mean
value theorem on `[a,1]` with a positive left endpoint `a > 0`, from the increment bound
`R_1 - R_a ≤ δ`. The smallness condition `6 β (k_t t)² ≤ 1` (with `β = r/(1-r)`) is assumed only
at `t = a`; it cannot hold for every `t ∈ (0,1)` when `β > 0`, since `k_t t → ∞` as `t → 0`.

The conclusions are a CDF-affine `L²` approximation of `P_{t₀} f`
(`section6_cdfAffine_l2_from_scaledD0_of_inc_a1_and_leftNumeric`) and a smoothed-halfspace one
(`section6_smoothed_halfspace_l2_from_scaledD0_of_inc_a1_and_leftNumeric`).
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- Let `F` be a smooth `[0,1]`-valued function of Gaussian mean `1/2` with polynomially growing
derivatives, uniformly inside `(0,1)` (`I`), with positive variance. Let `0 < ρ < 1`, `δ > 0`,
`0 < r < 1` with `β = r/(1-r) ≤ 1/6`, and `0 < a < 1` with `6 β (k_t a)² ≤ 1`. If `s ↦ R_s`
is continuous on `[a,1]`, differentiable on `(a,1)`, and `R_1 - R_a ≤ δ`, then there is
`t₀ ∈ (a,1)` such that `‖P_{t₀} f - Φ(⟨E[∇v_{t₀}], x⟩ + E[v_{t₀}])‖₂` is at most
`(2π)^{-1/2} · √(1 / (4(1 - ρ))) · √(((2 k_t t₀)²)^{1-r} · ((δ / (1 - a)) / K(t₀))^r)`,
where `K = section6_K_paperMoment ρ f · r`. -/
theorem section6_cdfAffine_l2_from_scaledD0_of_inc_a1_and_leftNumeric
    (F : BoundedMeanHalfInput n)
    (I : Section6UniformInterior F.toBoundedSmoothGrowth3Input)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    -- The moment exponent `r` and `β = r/(1-r) ≤ 1/6`:
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hVar : 0 < gaussianVariance' n F.f)
    (hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ))
    -- The window `[a,1]` on which the time is chosen:
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (h_cont_a1 : ContinuousOn (fun s => R_t s F.f F.f ρ) (Set.Icc a 1))
    (h_diff_a1 : DifferentiableOn ℝ (fun s => R_t s F.f F.f ρ) (Set.Ioo a 1))
    (hinc_a1 : R_t 1 F.f F.f ρ - R_t a F.f F.f ρ ≤ δ)
    (hβa : 6 * (r / (1 - r)) * (k_t a) ^ 2 ≤ 1) :
    ∃ t₀ ∈ Set.Ioo a 1,
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ F.f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ F.f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) *
              (((δ / ((1 : ℝ) - a)) /
                section6_K_paperMoment (n := n) ρ F.f t₀ r) ^ r))) := by
  let f := F.f
  let ε := I.ε
  -- Write the increment bound as `R_1 - R_a ≤ (δ / (1 - a)) · (1 - a)`.
  have h1ma : 0 < (1 : ℝ) - a := sub_pos.2 ha1
  have hinc_scaled :
      R_t 1 f f ρ - R_t a f f ρ ≤ (δ / ((1 : ℝ) - a)) * ((1 : ℝ) - a) := by
    have : (δ / ((1 : ℝ) - a)) * ((1 : ℝ) - a) = δ := by
      field_simp [h1ma.ne']
    simpa [this] using hinc_a1

  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_paperMoment_of_inc_le_interval_of_left_numeric (n := n)
      (f := f) (hf_meas := F.measurable) (hf_smooth := F.smooth)
      (hf_grad_growth := F.gradGrowth) (hf_hess_growth := F.hessGrowth)
      (hf_third_growth := F.thirdGrowth)
      (hf_range := F.range01) (_h_mean := F.mean_half)
      (ρ := ρ) (hρ := hρ)
      (a := a) (b := (1 : ℝ)) (Δ := (δ / ((1 : ℝ) - a))) (hab := ha1) (ha0 := ha0)
      (h_cont := h_cont_a1) (h_diff := h_diff_a1) (hinc := hinc_scaled)
      (ε := ε) (hε := I.pos) (hε_half := I.le_half) (hf_uniform_interior := I.uniform)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar)
      (hβ_le := hβ_le) (hβa := hβa)

  -- Convert the moment bound at `t₀` into a CDF-affine `L²` approximation at `t₀`.
  have ht0pos : 0 < t₀ := lt_trans ha0 ht₀.1
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := I.uniform x
    refine ⟨lt_of_lt_of_le I.pos hx.1, ?_⟩
    have : f x ≤ 1 - ε := hx.2
    exact lt_of_le_of_lt this (by linarith [I.pos])
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f) (t := t₀)
      (hf_meas := F.measurable) (hf_range := F.range01) (hf_uniform_interior := hf_strict)

  let δ' : ℝ := ((δ / ((1 : ℝ) - a)) / section6_K_paperMoment (n := n) ρ f t₀ r) ^ r
  have ht₀01 : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 ht₀.1, ht₀.2⟩
  have hvtData : VtHermiteAffineData n t₀ f :=
    vtHermiteAffineData_of_uniformInterior (n := n) (t := t₀) (ht := ht₀01) (f := f)
      (hf_meas := F.measurable) (hf_smooth := F.smooth_two) (hf_grad_growth := F.gradGrowth)
      (hf_range := F.range01) (ε := ε) (hε := I.pos) (hε_half := I.le_half)
      (hf_uniform_interior := I.uniform)
  have hclose_cdf :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
    obtain hclose :=
      section6_cdfAffine_l2_of_derivative_chain (n := n)
        (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
        (ρ := ρ) (hρ := hρ) (t := t₀) (ht := ht0pos) (hPt_interior := hPt_interior)
        (hf_smooth := F.smooth.of_le (by
          simpa using (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
        (hf_grad_growth := F.gradGrowth)
        (hf_strict := hf_strict)
        (r := r) (C := (1 : ℝ)) (δ := δ') (hr0 := hr0) (hr1 := hr1)
        (h_grad_r := by
          simpa [δ', one_mul] using h_moment)
        (hvtData := hvtData)
    simpa [δ', one_mul, mul_assoc, mul_left_comm, mul_comm] using hclose

  refine ⟨t₀, ht₀, ?_⟩
  simpa [δ', one_mul] using hclose_cdf

/-- Under the hypotheses of `section6_cdfAffine_l2_from_scaledD0_of_inc_a1_and_leftNumeric` and
`E[∇v_t] ≠ 0` for all `t ∈ (a,1)`, there are `t₀ ∈ (a,1)` and a unit vector `a'` and threshold
`b'` such that `P_{t₀} f` is within the same `L²` error of the smoothed halfspace
`P_{t'} 1_{⟨a', x⟩ ≥ b'}` at `t' = timeOfSlope ‖E[∇v_{t₀}]‖₂`. -/
theorem section6_smoothed_halfspace_l2_from_scaledD0_of_inc_a1_and_leftNumeric
    (F : BoundedMeanHalfInput n)
    (I : Section6UniformInterior F.toBoundedSmoothGrowth3Input)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    -- The moment exponent `r` and `β = r/(1-r) ≤ 1/6`:
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hVar : 0 < gaussianVariance' n F.f)
    (hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ))
    -- The window `[a,1]` on which the time is chosen:
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (h_cont_a1 : ContinuousOn (fun s => R_t s F.f F.f ρ) (Set.Icc a 1))
    (h_diff_a1 : DifferentiableOn ℝ (fun s => R_t s F.f F.f ρ) (Set.Ioo a 1))
    (hinc_a1 : R_t 1 F.f F.f ρ - R_t a F.f F.f ρ ≤ δ)
    (hβa : 6 * (r / (1 - r)) * (k_t a) ^ 2 ≤ 1)
    (hg_nonzero : ∀ t ∈ Set.Ioo a 1, (expectedGradient (n := n) (v_t t F.f)) ≠ 0)
    :
    ∃ t₀ ∈ Set.Ioo a 1, ∃ (t' : ℝ) (a' : Fin n → ℝ) (b' : ℝ),
      (∑ i : Fin n, (a' i) ^ 2 = 1) ∧
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t₀ F.f))) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ F.f)
          (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a' i * x i ≥ b'})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) *
              (((δ / ((1 : ℝ) - a)) /
                section6_K_paperMoment (n := n) ρ F.f t₀ r) ^ r))) := by
  let f := F.f
  let ε := I.ε
  -- Write the increment bound as `R_1 - R_a ≤ (δ / (1 - a)) · (1 - a)`.
  have h1ma : 0 < (1 : ℝ) - a := sub_pos.2 ha1
  have hinc_scaled :
      R_t 1 f f ρ - R_t a f f ρ ≤ (δ / ((1 : ℝ) - a)) * ((1 : ℝ) - a) := by
    have : (δ / ((1 : ℝ) - a)) * ((1 : ℝ) - a) = δ := by
      field_simp [h1ma.ne']
    simpa [this] using hinc_a1

  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_paperMoment_of_inc_le_interval_of_left_numeric (n := n)
      (f := f) (hf_meas := F.measurable) (hf_smooth := F.smooth)
      (hf_grad_growth := F.gradGrowth) (hf_hess_growth := F.hessGrowth)
      (hf_third_growth := F.thirdGrowth)
      (hf_range := F.range01) (_h_mean := F.mean_half)
      (ρ := ρ) (hρ := hρ)
      (a := a) (b := (1 : ℝ)) (Δ := (δ / ((1 : ℝ) - a))) (hab := ha1) (ha0 := ha0)
      (h_cont := h_cont_a1) (h_diff := h_diff_a1) (hinc := hinc_scaled)
      (ε := ε) (hε := I.pos) (hε_half := I.le_half) (hf_uniform_interior := I.uniform)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar)
      (hβ_le := hβ_le) (hβa := hβa)

  -- Convert the moment bound at `t₀` into a CDF-affine `L²` approximation at `t₀`,
  -- then rewrite it as a smoothed halfspace at `t' := timeOfSlope(‖E∇v_t₀‖)`.
  have ht0pos : 0 < t₀ := lt_trans ha0 ht₀.1
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := I.uniform x
    refine ⟨lt_of_lt_of_le I.pos hx.1, ?_⟩
    have : f x ≤ 1 - ε := hx.2
    exact lt_of_le_of_lt this (by linarith [I.pos])
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f) (t := t₀)
      (hf_meas := F.measurable) (hf_range := F.range01) (hf_uniform_interior := hf_strict)

  let δ' : ℝ := ((δ / ((1 : ℝ) - a)) / section6_K_paperMoment (n := n) ρ f t₀ r) ^ r
  have ht₀01 : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 ht₀.1, ht₀.2⟩
  have hvtData : VtHermiteAffineData n t₀ f :=
    vtHermiteAffineData_of_uniformInterior (n := n) (t := t₀) (ht := ht₀01) (f := f)
      (hf_meas := F.measurable) (hf_smooth := F.smooth_two) (hf_grad_growth := F.gradGrowth)
      (hf_range := F.range01) (ε := ε) (hε := I.pos) (hε_half := I.le_half)
      (hf_uniform_interior := I.uniform)
  have hclose_cdf :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
    obtain hclose :=
      section6_cdfAffine_l2_of_derivative_chain (n := n)
        (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
        (ρ := ρ) (hρ := hρ) (t := t₀) (ht := ht0pos) (hPt_interior := hPt_interior)
        (hf_smooth := F.smooth.of_le (by
          simpa using (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
        (hf_grad_growth := F.gradGrowth)
        (hf_strict := hf_strict)
        (r := r) (C := (1 : ℝ)) (δ := δ') (hr0 := hr0) (hr1 := hr1)
        (h_grad_r := by
          simpa [δ', one_mul] using h_moment)
        (hvtData := hvtData)
    simpa [δ', one_mul, mul_assoc, mul_left_comm, mul_comm] using hclose

  have hg0 : (expectedGradient (n := n) (v_t t₀ f)) ≠ 0 := hg_nonzero t₀ ht₀
  obtain ⟨t', a', b', ha', ht', hclose⟩ :=
    cdfAffine_to_smoothedHalfspace_at_timeOfSlope (n := n)
      (f := f) (t := t₀) (ε := (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')))
      (h_cdf_close := hclose_cdf)
      (hg_nonzero := hg0)
  refine ⟨t₀, ht₀, t', a', b', ha', ht', ?_⟩
  simpa [δ', one_mul] using hclose

end

end Gaussian.RobustBorell
