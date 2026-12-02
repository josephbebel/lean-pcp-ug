import Gaussian.RobustBorell.DerivativeChain.TimeChoice.PaperMoment
import Gaussian.RobustBorell.DerivativeChain.ScaledD0
import Gaussian.RobustBorell.SmoothedHalfspace.DerivChainCdf
import Gaussian.RobustBorell.SmoothedHalfspace.DerivChainHalfspace
import Gaussian.RobustBorell.PerLevel.Approximation.UniformL2
import Gaussian.RobustBorell.Assembly.MomentConversion
import Gaussian.RobustBorell.Poincare.SideHermiteGrowth
import Gaussian.RobustBorell.Poincare.SideVtBasics
import Gaussian.RobustBorell.Poincare.SideHermiteVt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 6: direct CDF-affine approximation from a paper-moment bound

`exists_time_cdfAffine_l2_le_timeChoice_paperMoment` selects `t₀ ∈ (0,1)` and bounds
the Gaussian `L²` distance from `P_t₀ f` to the CDF of the affine model of `v_t₀`.
It takes a bounded smooth mean-half input, uniform interiority, positive variance,
near-optimality, path continuity/differentiability, the upper bound at time 1, and
explicit restrictions on `r`: `0 < r < 1`, `r/(1-r) ≤ 1/6`, and
`6*(r/(1-r))*(k_t t)^2 ≤ 1` for every `t ∈ (0,1)`.

The proof converts the time-choice moment estimate directly to the affine approximation.
It does not construct the alternative per-level `EnergyProfileBudget`; any consumer needing
that profile still has to supply it separately. The stated parameter restrictions remain
hypotheses of the direct result.
-/

namespace Gaussian

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace RobustBorell.OneFunc

namespace Section6

/--
Section 6 analytic output package (paper-moment route), in the exact shape consumed by
`Section6PerLevelFromUniformL2.uniform_L2_profile_of_uniform_gradDiffEnergy_profile`.

`energy : ℝ → ℝ` is the per-level profile on `u ∈ (0,1]` controlling the correlated
gradient-difference energy of the smooth-step approximants.

This package *deliberately* keeps the mean-matching thresholds `b u k` as explicit data, to avoid
requiring a global strictness hypothesis `0 < E[superlevelApprox] < 1` for all levels.  Downstream
users may either:

* supply such a strictness hypothesis and take `b u k` to be the mean-matched threshold from
  `BV.meanMatchedHalfspaceApproxThreshold`, or
* work with an `AE`-in-`u` strictness hypothesis and restrict to almost every level.
-/
structure EnergyProfileBudget
    (f : Rn(n) → ℝ)
    (t₀ ρ r δ : ℝ) : Type where
  energy : ℝ → ℝ
  energy_int : MeasureTheory.IntegrableOn energy (Set.Ioc (0 : ℝ) 1)
  /-- Level/step-dependent halfspace thresholds, used to match Gaussian means. -/
  b : ℝ → ℕ → ℝ
  /-- Mean matching for the smooth-step approximants at strict levels. -/
  hmean :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
      expectedValue (n := n) (BV.superlevelApprox (n := n) (ornsteinUhlenbeck' n t₀ f) u k) =
        expectedValue (n := n)
          (BV.halfspaceApprox (n := n)
            (expectedGradient (n := n) (v_t t₀ f)) (b u k) k)
  /-- Pointwise (in `u`) uniform (in `k`) energy control at strict levels. -/
  hEnergy :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ,
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n,
            (gradient' (BV.superlevelApprox (n := n) (ornsteinUhlenbeck' n t₀ f) u k) x i -
                gradient'
                  (BV.halfspaceApprox (n := n)
                    (expectedGradient (n := n) (v_t t₀ f)) (b u k) k) y i) ^ 2) ≤
        energy u
  /--
  Integrated budget on the profile.

  This is stated in the “paper scale” used by `section6Eta` so that the downstream Section 6
  symmDiff bound can be written without extra ad hoc constants.
  -/
  energy_budget :
    (∫ u in Set.Ioc (0 : ℝ) 1, energy u) ≤
      (1 - ρ) * (section6Eta (n := n) ρ δ r t₀ f) ^ 2

namespace EnergyProfileBudget

/--
Consume an `EnergyProfileBudget` as the hypotheses of
`BV.uniform_L2_profile_of_uniform_gradDiffEnergy_profile_with_threshold`.

This is the exact “plumbing” layer needed to connect the analytic budget package to the
deterministic strict-superlevel smooth-step pipeline.
-/
theorem uniform_L2_profile_with_threshold
    {f : Rn(n) → ℝ} {t₀ ρ r δ : ℝ}
    (budget : EnergyProfileBudget (n := n) f t₀ ρ r δ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_smooth : ContDiff ℝ 1 (ornsteinUhlenbeck' n t₀ f))
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' (ornsteinUhlenbeck' n t₀ f) x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 :
      ∀ u : ℝ, ∀ k : ℕ,
        MeasureTheory.MemLp (BV.superlevelApprox (n := n) (ornsteinUhlenbeck' n t₀ f) u k) 2 (gaussianPi n))
    (hw_L2 :
      ∀ u : ℝ, ∀ k : ℕ,
        MeasureTheory.MemLp
          (BV.halfspaceApprox (n := n)
            (expectedGradient (n := n) (v_t t₀ f)) (budget.b u k) k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp
          (fun x => gradient' (BV.superlevelApprox (n := n) (ornsteinUhlenbeck' n t₀ f) u k) x i)
          2 (gaussianPi n))
    (hgradw_L2 :
      ∀ u : ℝ, ∀ k : ℕ, ∀ i : Fin n,
        MeasureTheory.MemLp
          (fun x =>
            gradient'
              (BV.halfspaceApprox (n := n)
                (expectedGradient (n := n) (v_t t₀ f)) (budget.b u k) k) x i)
          2 (gaussianPi n)) :
    ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ k : ℕ,
        (∫ x : Rn(n),
            (BV.superlevelApprox (n := n) (ornsteinUhlenbeck' n t₀ f) u k x -
                BV.halfspaceApprox (n := n)
                  (expectedGradient (n := n) (v_t t₀ f)) (budget.b u k) k x) ^ 2
            ∂gaussianPi n) ≤
          (1 / (1 - ρ)) * budget.energy u := by
  intro u hu k
  -- Apply the existing uniform `L²` profile lemma, with mean-matching and energy control from
  -- the budget package.
  have hmean :
      expectedValue (n := n) (BV.superlevelApprox (n := n) (ornsteinUhlenbeck' n t₀ f) u k) =
        expectedValue (n := n)
          (BV.halfspaceApprox (n := n)
            (expectedGradient (n := n) (v_t t₀ f)) (budget.b u k) k) :=
    budget.hmean u hu k
  have hE :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n,
            (gradient' (BV.superlevelApprox (n := n) (ornsteinUhlenbeck' n t₀ f) u k) x i -
                gradient'
                  (BV.halfspaceApprox (n := n)
                    (expectedGradient (n := n) (v_t t₀ f)) (budget.b u k) k) y i) ^ 2) ≤
        budget.energy u :=
    budget.hEnergy u hu k
  exact BV.uniform_L2_profile_of_uniform_gradDiffEnergy_profile_with_threshold (n := n)
    (f := (ornsteinUhlenbeck' n t₀ f))
    (a := expectedGradient (n := n) (v_t t₀ f))
    (b := budget.b)
    (ρ := ρ) (hρ := hρ)
    (energy := budget.energy)
    (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
    (hv_L2 := hv_L2) (hw_L2 := hw_L2) (hgradv_L2 := hgradv_L2) (hgradw_L2 := hgradw_L2)
    (hmean := fun u hu k => budget.hmean u hu k)
    (hEnergy := fun u hu k => budget.hEnergy u hu k)
    u hu k

end EnergyProfileBudget

/-!
## First conversion: `r`-moment to first moment

Before building the per-level energy profile, we convert the paper-moment bound

`E_ρ[(∑ᵢ (∂ᵢ v(X) - ∂ᵢ v(Y))^2)^r] ≤ ε`

into a bound on the first moment of the correlated gradient-difference energy. This is purely
analytic and uses only boundedness of the energy (from the Lipschitz bound on `v_t`) together with
`0 < r < 1`. It is implemented in `Assembly/MomentConversion.lean`.
-/

lemma correlated_gradEnergy_le_of_paperMomentBound
    (f : Rn(n) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (εMoment : ℝ)
    (hMoment :
      gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r) ≤
        εMoment) :
    gaussianExpectation (n := n) ρ (fun x y =>
        ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤
      ((((2 * k_t t) ^ 2) ^ (1 - r))) * εMoment := by
  have hf_smooth2 : ContDiff ℝ 2 f := by
    simpa using hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_uniform_interior x
    refine ⟨lt_of_lt_of_le hε hx.1, ?_⟩
    have : f x ≤ 1 - ε := hx.2
    exact lt_of_le_of_lt this (by linarith [hε])
  have hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f) (t := t)
      (hf_meas := hf_meas) (hf_range := hf_range) (hf_uniform_interior := hf_strict)
  -- Apply the packaged boundedness-based conversion.
  simpa using
    (correlated_gradient_energy_from_rpow_moment (n := n)
      (f := f) (hf_meas := hf_meas) (hf_smooth := hf_smooth2)
      (hf_range := hf_range) (hf_grad_growth := hf_grad_growth)
      (t := t) (ht := ht)
      (hf_interior := hf_interior) (hf_strict := hf_strict)
      (ρ := ρ) (_hρ := hρ)
      (r := r) (hr0 := hr0) (hr1 := hr1)
      (ε := εMoment) (h_rpow_moment := by simpa using hMoment))

/-!
## Direct approximation from the paper moment

The theorem below bounds the Gaussian `L²` distance to a CDF of an affine
function directly from the time-choice moment estimate. A per-level
mean-matching argument would require additional care at extreme levels,
where strict-superlevel smooth-step approximants are identically `0` or `1`.
That intermediate `EnergyProfileBudget` construction is not an input here.
-/

/--
Paper-faithful Section 6 output from the time-choice paper-moment lemma:
`P_t f` is close in Gaussian `L²` to `x ↦ Φ(affineOfExpectedGradient(v_t t f)(x))`.

This matches the step in the proof of Proposition `prop:1-func-large-t` in `borell.tex`,
where one bounds `ε(v_t)` from the correlated gradient-difference moment and then transfers
through `Φ` (using its global Lipschitz constant).

In particular, this avoids the non-paper “per-level mean-matched smooth-step” machinery.
-/
theorem exists_time_cdfAffine_l2_le_timeChoice_paperMoment
    (F : BoundedMeanHalfInput n)
    (I : Section6UniformInterior F.toBoundedSmoothGrowth3Input)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ)
    -- Regularity of `R_t` on `[0,1]`:
    (h_cont01 : ContinuousOn (fun s => R_t s F.f F.f ρ) (Set.Icc (0 : ℝ) 1))
    (h_diff01 : DifferentiableOn ℝ (fun s => R_t s F.f F.f ρ) (Set.Ioo (0 : ℝ) 1))
    (hR1_le : R_t 1 F.f F.f ρ ≤ borellJ (1/2) (1/2) ρ)
    -- Section 6 choice of moment exponent:
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hVar : 0 < gaussianVariance' n F.f)
    (hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ))
    (hβL : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ F.f F.f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ F.f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ F.f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) *
              ((δ / section6_K_paperMoment (n := n) ρ F.f t₀ r) ^ r))) := by
  let f := F.f
  let ε := I.ε
  have hinc : R_t 1 f f ρ - R_t 0 f f ρ ≤ δ :=
    section6_inc_le_delta_unit (n := n)
      (f := f) (hf_meas := F.measurable) (hf_range := F.range01) (_h_mean := F.mean_half)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hR1_le := hR1_le) (h_near_opt := h_near_opt)
  obtain ⟨t₀, ht₀, hMoment⟩ :=
    section6_exists_time_moment_le_paperMoment_of_inc_le_interval (n := n)
      (f := f) (hf_meas := F.measurable) (hf_smooth := F.smooth)
      (hf_grad_growth := F.gradGrowth) (hf_hess_growth := F.hessGrowth)
      (hf_third_growth := F.thirdGrowth)
      (hf_range := F.range01) (_h_mean := F.mean_half) (ρ := ρ) (hρ := hρ)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (Δ := δ) (hab := by norm_num)
      (hpos := by intro t ht; exact ht.1)
      (h_cont := h_cont01) (h_diff := h_diff01) (hinc := by simpa using hinc)
      (ε := ε) (hε := I.pos) (hε_half := I.le_half) (hf_uniform_interior := I.uniform)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar)
      (hβ_le := hβ_le) (hβL := by simpa using hβL)
  refine ⟨t₀, ht₀, ?_⟩
  have ht₀_pos : 0 < t₀ := ht₀.1
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := I.uniform x
    refine ⟨lt_of_lt_of_le I.pos hx.1, ?_⟩
    have : f x ≤ 1 - ε := hx.2
    exact lt_of_le_of_lt this (by linarith [I.pos])
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f x ∈ Set.Ioo 0 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f) (t := t₀)
      (hf_meas := F.measurable) (hf_range := F.range01) (hf_uniform_interior := hf_strict)
  have hvtData : VtHermiteAffineData n t₀ f :=
    vtHermiteAffineData_of_uniformInterior (n := n) (t := t₀) (ht := ht₀) (f := f)
      (hf_meas := F.measurable) (hf_smooth := F.smooth_two) (hf_grad_growth := F.gradGrowth)
      (hf_range := F.range01) (ε := ε) (hε := I.pos) (hε_half := I.le_half)
      (hf_uniform_interior := I.uniform)
  have hgrad_r' :
      gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) ≤
          1 * ((δ / section6_K_paperMoment (n := n) ρ f t₀ r) ^ r) := by
    simpa [one_mul] using hMoment
  have hcdf :=
    section6_cdfAffine_l2_of_derivative_chain (n := n)
      (f := f) (hf_meas := F.measurable) (hf_range := F.range01)
      (ρ := ρ) (hρ := hρ) (t := t₀) (ht := ht₀_pos) (hPt_interior := hPt_interior)
      (hf_smooth := F.smooth_two) (hf_grad_growth := F.gradGrowth) (hf_strict := hf_strict)
      (r := r) (C := (1 : ℝ)) (δ := (δ / section6_K_paperMoment (n := n) ρ f t₀ r) ^ r)
      (hr0 := hr0) (hr1 := hr1) (h_grad_r := hgrad_r')
      (hvtData := hvtData)
  -- Rewrite `stdNormalCDF (v_t t₀ f x)` as `P_{t₀} f x`.
  have hPt_eq : ornsteinUhlenbeck' n t₀ f = fun x => stdNormalCDF ((v_t t₀ f) x) :=
    ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior (n := n) f t₀ hPt_interior
  simpa [f, hPt_eq, mul_assoc, mul_left_comm, mul_comm] using hcdf

end Section6

end RobustBorell.OneFunc

end

end Gaussian
