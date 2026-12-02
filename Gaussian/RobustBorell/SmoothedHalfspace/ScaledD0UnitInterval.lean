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
# Section 6 approximation from the derivative chain on `(0,1)`

For `S : Section6Context n`, a time `t₀ ∈ (0,1)` at which `P_{t₀} f` is close in `L²` to a
CDF-affine function (`section6_cdfAffine_l2_from_scaledD0`) and to a smoothed halfspace
(`section6_smoothed_halfspace_l2_from_scaledD0`).

The field `hβL : ∀ t ∈ (0,1), 6 * β * (k_t t)^2 ≤ 1` of `Section6Context` is false for every
`β = r/(1-r) > 0`, since `k_t t → ∞` as `t → 0`; so `Section6Context` has no elements and both
theorems are vacuous. The theorems of `Gaussian.RobustBorell.SmoothedHalfspace.ScaledD0PaperWindow`
assume the bound only at a left endpoint `a > 0`.
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- For `S : Section6Context n` there is `t₀ ∈ (0,1)` such that
`‖P_{t₀} f - Φ(⟨E[∇v_{t₀}], x⟩ + E[v_{t₀}])‖₂` is at most
`(2π)^{-1/2} · √(1 / (4(1 - ρ))) · √(((2 k_t t₀)²)^{1-r} · (δ / K(t₀))^r)`,
where `K = section6_K_paperMoment ρ f · r`. Since `Section6Context` has no elements, this
statement is vacuous. -/
theorem section6_cdfAffine_l2_from_scaledD0
    (S : Section6Context n) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ S.F.f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ S.F.f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - S.ρ))) *
                Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - S.r)) *
                  ((S.δ / section6_K_paperMoment (n := n) S.ρ S.F.f t₀ S.r) ^ S.r))) := by
  let F := S.F
  let I : Section6UniformInterior F.toBoundedSmoothGrowth3Input := by
    simpa [F] using S.interior
  let ρ := S.ρ
  let δ := S.δ
  let r := S.r
  have hρ : 0 < ρ ∧ ρ < 1 := by simpa [ρ] using S.hρ
  have hr0 : 0 < r := by simpa [r] using S.hr0
  have hr1 : r < 1 := by simpa [r] using S.hr1
  have hVar : 0 < gaussianVariance' n F.f := by simpa [F] using S.hVar
  have hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ) := by simpa [r] using S.hβ_le
  have hβL : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1 := by
    simpa [r] using S.hβL
  have h_near_opt : gaussianNoiseStabilityJ' n ρ F.f F.f ≥ borellJ (1/2) (1/2) ρ - δ := by
    simpa [F, ρ, δ] using S.h_near_opt
  let f := F.f
  let ε := I.ε
  -- Derive the `R_t` regularity inputs from smoothness / uniform interior.
  have hf_cont : Continuous f := F.smooth.continuous
  have h_cont01 : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc (0 : ℝ) 1) := by
    have h :=
      R_t_continuousOn_Ici f f ρ hρ F.range01 F.range01
        ε I.pos I.uniform ε I.pos I.uniform
        F.measurable F.measurable hf_cont hf_cont F.smooth F.smooth F.gradGrowth F.gradGrowth
    exact h.mono (Set.Icc_subset_Ici_self)
  have h_diff01 : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo (0 : ℝ) 1) := by
    have h :=
      R_t_differentiableOn_Ioi f f ρ hρ F.range01 F.range01
        ε I.pos I.uniform ε I.pos I.uniform
        F.measurable F.measurable F.smooth F.smooth F.gradGrowth F.gradGrowth
    exact h.mono (Set.Ioo_subset_Ioi_self)

  have hR1_le' :
      R_t 1 f f ρ ≤ borellJ (1 / 2) (1 / 2) ρ :=
    R_t_one_le_borellJ_of_uniform_interior_mean_half (n := n)
      (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
      (ε := ε) (hε := I.pos) (hε_half := I.le_half) (hf_uniform_interior := I.uniform)
      (h_mean := F.mean_half) (ρ := ρ) (hρ := hρ)
  have hinc : R_t 1 f f ρ - R_t 0 f f ρ ≤ δ :=
    section6_inc_le_delta_unit (n := n) (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
      (_h_mean := F.mean_half) (ρ := ρ) (hρ := hρ) (δ := δ) (hR1_le := hR1_le')
      (h_near_opt := h_near_opt)
  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_paperMoment_of_inc_le_interval (n := n)
      (f := f) (hf_meas := F.measurable) (hf_smooth := F.smooth)
      (hf_grad_growth := F.gradGrowth) (hf_hess_growth := F.hessGrowth)
      (hf_third_growth := F.thirdGrowth)
      (hf_range := F.range01) (_h_mean := F.mean_half)
      (ρ := ρ) (hρ := hρ)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (Δ := δ) (hab := by norm_num)
      (hpos := by intro t ht; exact ht.1)
      (h_cont := h_cont01) (h_diff := h_diff01)
      (hinc := by simpa using hinc)
      (ε := ε) (hε := I.pos) (hε_half := I.le_half) (hf_uniform_interior := I.uniform)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar)
      (hβ_le := hβ_le) (hβL := by simpa using hβL)

  have ht0pos : 0 < t₀ := ht₀.1
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := I.uniform x
    refine ⟨lt_of_lt_of_le I.pos hx.1, ?_⟩
    have : f x ≤ 1 - ε := hx.2
    exact lt_of_le_of_lt this (by linarith [I.pos])
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f) (t := t₀)
      (hf_meas := F.measurable) (hf_range := F.range01) (hf_uniform_interior := hf_strict)

  let δ' : ℝ := (δ / section6_K_paperMoment (n := n) ρ f t₀ r) ^ r
  have hvtData : VtHermiteAffineData n t₀ f :=
    vtHermiteAffineData_of_uniformInterior (n := n) (t := t₀) (ht := ht₀) (f := f)
      (hf_meas := F.measurable) (hf_smooth := F.smooth_two) (hf_grad_growth := F.gradGrowth)
      (hf_range := F.range01) (ε := ε) (hε := I.pos) (hε_half := I.le_half)
      (hf_uniform_interior := I.uniform)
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
  refine ⟨t₀, ht₀, ?_⟩
  simpa [δ', one_mul] using hclose

/-- For `S : Section6Context n` there is `t₀ ∈ (0,1)` at which `P_{t₀} f` is within the error of
`section6_cdfAffine_l2_from_scaledD0` of a smoothed halfspace `P_{t'} 1_{⟨a, x⟩ ≥ b}` at
`t' = timeOfSlope ‖E[∇v_{t₀}]‖₂`. Since `Section6Context` has no elements, this statement is
vacuous. -/
theorem section6_smoothed_halfspace_l2_from_scaledD0
    (S : Section6Context n) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ (t' : ℝ) (a : Fin n → ℝ) (b : ℝ),
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t₀ S.F.f))) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ S.F.f)
          (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - S.ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - S.r)) *
              ((S.δ / section6_K_paperMoment (n := n) S.ρ S.F.f t₀ S.r) ^ S.r))) := by
  let F := S.F
  let I : Section6UniformInterior F.toBoundedSmoothGrowth3Input := by
    simpa [F] using S.interior
  let ρ := S.ρ
  let δ := S.δ
  let r := S.r
  have hρ : 0 < ρ ∧ ρ < 1 := by simpa [ρ] using S.hρ
  have hδ : 0 < δ := by simpa [δ] using S.hδ
  have hr0 : 0 < r := by simpa [r] using S.hr0
  have hr1 : r < 1 := by simpa [r] using S.hr1
  have hVar : 0 < gaussianVariance' n F.f := by simpa [F] using S.hVar
  have hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ) := by simpa [r] using S.hβ_le
  have hβL : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1 := by
    simpa [r] using S.hβL
  have h_near_opt : gaussianNoiseStabilityJ' n ρ F.f F.f ≥ borellJ (1/2) (1/2) ρ - δ := by
    simpa [F, ρ, δ] using S.h_near_opt
  have hg_nonzero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (expectedGradient (n := n) (v_t t F.f)) ≠ 0 := by
    simpa [F] using S.hg_nonzero
  let f := F.f
  let ε := I.ε
  -- Derive the `R_t` regularity inputs from smoothness / uniform interior.
  have hf_cont : Continuous f := F.smooth.continuous
  have h_cont01 : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc (0 : ℝ) 1) := by
    have h :=
      R_t_continuousOn_Ici f f ρ hρ F.range01 F.range01
        ε I.pos I.uniform ε I.pos I.uniform
        F.measurable F.measurable hf_cont hf_cont F.smooth F.smooth F.gradGrowth F.gradGrowth
    exact h.mono (Set.Icc_subset_Ici_self)
  have h_diff01 : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo (0 : ℝ) 1) := by
    have h :=
      R_t_differentiableOn_Ioi f f ρ hρ F.range01 F.range01
        ε I.pos I.uniform ε I.pos I.uniform
        F.measurable F.measurable F.smooth F.smooth F.gradGrowth F.gradGrowth
    exact h.mono (Set.Ioo_subset_Ioi_self)

  have hR1_le' :
      R_t 1 f f ρ ≤ borellJ (1 / 2) (1 / 2) ρ :=
    R_t_one_le_borellJ_of_uniform_interior_mean_half (n := n)
      (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
      (ε := ε) (hε := I.pos) (hε_half := I.le_half) (hf_uniform_interior := I.uniform)
      (h_mean := F.mean_half) (ρ := ρ) (hρ := hρ)
  have hinc : R_t 1 f f ρ - R_t 0 f f ρ ≤ δ :=
    section6_inc_le_delta_unit (n := n) (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
      (_h_mean := F.mean_half) (ρ := ρ) (hρ := hρ) (δ := δ) (hR1_le := hR1_le')
      (h_near_opt := h_near_opt)
  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_paperMoment_of_inc_le_interval (n := n)
      (f := f) (hf_meas := F.measurable) (hf_smooth := F.smooth)
      (hf_grad_growth := F.gradGrowth) (hf_hess_growth := F.hessGrowth)
      (hf_third_growth := F.thirdGrowth)
      (hf_range := F.range01) (_h_mean := F.mean_half)
      (ρ := ρ) (hρ := hρ)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (Δ := δ) (hab := by norm_num)
      (hpos := by intro t ht; exact ht.1)
      (h_cont := h_cont01) (h_diff := h_diff01)
      (hinc := by simpa using hinc)
      (ε := ε) (hε := I.pos) (hε_half := I.le_half) (hf_uniform_interior := I.uniform)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar)
      (hβ_le := hβ_le) (hβL := by simpa using hβL)

  have ht0pos : 0 < t₀ := ht₀.1
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := I.uniform x
    refine ⟨lt_of_lt_of_le I.pos hx.1, ?_⟩
    have : f x ≤ 1 - ε := hx.2
    exact lt_of_le_of_lt this (by linarith [I.pos])
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f) (t := t₀)
      (hf_meas := F.measurable) (hf_range := F.range01) (hf_uniform_interior := hf_strict)

  let δ' : ℝ := (δ / section6_K_paperMoment (n := n) ρ f t₀ r) ^ r
  have hδ'0 : 0 ≤ δ' := by
    have hKpos : 0 < section6_K_paperMoment (n := n) ρ f t₀ r :=
      section6_K_paperMoment_pos (n := n) (ρ := ρ) (f := f) (r := r) hρ hVar t₀
    have : 0 ≤ (δ / section6_K_paperMoment (n := n) ρ f t₀ r : ℝ) :=
      div_nonneg hδ.le hKpos.le
    simpa [δ'] using Real.rpow_nonneg this r

  obtain ⟨t', a, b, ht', hclose⟩ :=
    let hvtData : VtHermiteAffineData n t₀ f :=
      vtHermiteAffineData_of_uniformInterior (n := n) (t := t₀) (ht := ht₀) (f := f)
        (hf_meas := F.measurable) (hf_smooth := F.smooth_two) (hf_grad_growth := F.gradGrowth)
        (hf_range := F.range01) (ε := ε) (hε := I.pos) (hε_half := I.le_half)
        (hf_uniform_interior := I.uniform)
    section6_smoothed_halfspace_l2_of_derivative_chain (n := n)
      (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
      (ρ := ρ) (hρ := hρ) (t := t₀) (ht := ht0pos) (hPt_interior := hPt_interior)
      (hf_smooth := F.smooth.of_le (by
        -- `ContDiff` is indexed by `WithTop ℕ∞`.
        simpa using (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
      (hf_grad_growth := F.gradGrowth)
      (hf_strict := hf_strict)
      (r := r) (C := (1 : ℝ)) (δ := δ') (hr0 := hr0) (hr1 := hr1)
      (h_grad_r := by
        -- `h_moment : moment(t₀) ≤ (δ / K(t₀))^r` is `moment ≤ 1 * δ'`.
        simpa [δ', one_mul] using h_moment)
      (hvtData := hvtData)
      (hg_nonzero := hg_nonzero t₀ ht₀)

  refine ⟨t₀, ht₀, t', a, b, ht', ?_⟩
  simpa [δ', one_mul] using hclose

end

end Gaussian.RobustBorell
