import Gaussian.RobustBorell.Route2.ToCdfAffine.Strict
import Gaussian.OU.KernelDensity.Basic
import Gaussian.OU.Regularization.ApproxL1
import Gaussian.OU.Regularization.Stability
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.Base.L1Triangle
import Gaussian.RobustBorell.PaperFacts
import Gaussian.Measure.Range01.Integrable

/-!
# The `1/4 - ε` bound for general `[0,1]`-valued functions

This file extends the `1/4 - ε` form of the one-function robust Borell inequality (Theorem 1.5
of Mossel–Neeman, *Robust optimality of Gaussian noise stability*) from functions with values
in `(0, 1)` (`robust_gaussian_stability_1_func_borellTex_strict_aux`) to `[0,1]`-valued
functions. It applies the strict case to `g := KernelInterior.epsPerturb η f = η + (1 - 2η) f`,
which has values in `(0, 1)`, the same mean, `L¹` distance at most `η` from `f`, and deficit at
most `δ + 2η`.

The parameters stay explicit in the bound: `η` is the perturbation size and `τ > 0` the
additive slack of the strict theorem.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace OneFunc

/-- One-function robust Borell inequality with exponent `1/4 - ε` for `[0,1]`-valued `f` of mean
`1/2`, with uniform constants: for `0 < ε < 1/4` there are `ρ0 < 1` and `C > 0` such that for
all `η ∈ (0, 1/2)`, `τ > 0`, all `n`, `f`, `ρ ∈ (max ρ0 0, 1)` and `δ > 0` with noise stability of
`f` at `ρ` within `δ` of `borellJ (1/2) (1/2) ρ`, some `cdfAffine a 0` is within `L¹` distance
`η + C·((δ + 2η)/√(1-ρ))^(1/4-ε) + τ` of `f`. -/
theorem robust_gaussian_stability_1_func_borellTex_uniform_epsPerturb_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {η τ : ℝ},
        (0 < η ∧ η < (1 / 2 : ℝ)) →
          0 < τ →
            ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
              Measurable f →
                (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
                  gaussianMean n f = (1 / 2 : ℝ) →
                    ρ0 < ρ →
                      (0 < ρ ∧ ρ < 1) →
                        0 < δ →
                          gaussianNoiseStabilityJ' n ρ f f ≥
                              borellJ (1 / 2) (1 / 2) ρ - δ →
                            ∃ a : Fin n → ℝ,
                              gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                                η + C * ((δ + 2 * η) / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  rcases robust_gaussian_stability_1_func_borellTex_strict_aux
      (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, hstrict⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro η τ hη hτ n f ρ δ hf_meas hf_range h_mean hρ0 hρ hδ hnear
  let g : (Fin n → ℝ) → ℝ := KernelInterior.epsPerturb (n := n) η f
  have hf_int : MeasureTheory.Integrable f (gaussianPi n) :=
    integrable_of_range01 (f := f) hf_meas hf_range
  have hg_meas : Measurable g := by
    unfold g KernelInterior.epsPerturb
    exact measurable_const.add (measurable_const.mul hf_meas)
  have hg_strict : ∀ x, 0 < g x ∧ g x < 1 := by
    intro x
    have hx := KernelInterior.epsPerturb_interior (n := n) (f := f) hf_range hη x
    constructor <;> linarith [hx.1, hx.2, hη.1, hη.2]
  have hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x
    have hx := hg_strict x
    constructor <;> linarith
  have hmean_g : gaussianMean n g = (1 / 2 : ℝ) := by
    unfold g
    rw [Gaussian.Regularization.gaussianMean_epsPerturb (n := n) η f hf_int, h_mean]
    ring
  have hL1_fg : gaussianL1Distance' n f g ≤ η := by
    unfold g gaussianL1Distance'
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      Gaussian.Regularization.epsPerturb_L1_dist_le (n := n) f hf_range η (le_of_lt hη.1)
  have hstab_lip :
      |gaussianNoiseStabilityJ' n ρ g g - gaussianNoiseStabilityJ' n ρ f f| ≤ 2 * η := by
    have hbase :=
      Gaussian.Regularization.noiseStabilityJ'_L1_lipschitz_of_interior
        (n := n) ρ hρ g f hg_meas hf_meas hg_strict hf_range
    calc
      |gaussianNoiseStabilityJ' n ρ g g - gaussianNoiseStabilityJ' n ρ f f|
          ≤ 2 * ∫ (x : Fin n → ℝ), |g x - f x|
              ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := hbase
      _ ≤ 2 * η := by
        gcongr
        simpa [gaussianL1Distance', abs_sub_comm] using hL1_fg
  have hnear_g :
      gaussianNoiseStabilityJ' n ρ g g ≥
        borellJ (1 / 2) (1 / 2) ρ - (δ + 2 * η) := by
    have hdiff_lower :
        gaussianNoiseStabilityJ' n ρ f f - 2 * η ≤ gaussianNoiseStabilityJ' n ρ g g := by
      have hle :=
        abs_le.mp hstab_lip
      linarith
    linarith
  have hδg : 0 < δ + 2 * η := by
    linarith
  rcases hstrict (τ := τ) hτ (n := n) (f := g) (ρ := ρ) (δ := δ + 2 * η)
      hg_meas hg_strict hmean_g hρ0 hρ hδg hnear_g with
    ⟨a, ha⟩
  have htri :=
    gaussianL1Distance'_triangle_of_range01_cdfAffine
      (n := n) (f := f) (g := g) hf_meas hg_meas hf_range hg_range a 0
  refine ⟨a, ?_⟩
  linarith

/-- `robust_gaussian_stability_1_func_borellTex_uniform_epsPerturb_aux` with `δ` the deficit
`borellDefect1Func n ρ f`, for fixed `η ∈ (0, 1/2)` and `τ > 0`: there are `ρ0 < 1` and `C > 0` such that every `[0,1]`-valued `f` of
mean `1/2` with positive deficit at `ρ ∈ (max ρ0 0, 1)` is within `L¹` distance
`η + C·((borellDefect1Func n ρ f + 2η)/√(1-ρ))^(1/4-ε) + τ` of some `cdfAffine a 0`. -/
theorem robust_gaussian_stability_1_func_borellTex_of_borellDefect
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (η : ℝ) (hη : 0 < η ∧ η < (1 / 2 : ℝ))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        η + C * ((borellDefect1Func n ρ f + 2 * η) / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  exact map_borellTex_constants
    (robust_gaussian_stability_1_func_borellTex_uniform_epsPerturb_aux
      (ε := ε) hε hε_lt)
    (fun {ρ0 C} hmain {n} {f} {ρ} hf_meas hf_range h_mean hρ0 hρ hδ =>
      hmain (η := η) (τ := τ) hη hτ (n := n) (f := f) (ρ := ρ)
        (δ := borellDefect1Func n ρ f)
        hf_meas hf_range h_mean hρ0 hρ hδ
        (near_opt_of_borellDefect1Func (n := n) (ρ := ρ) (f := f)))

end OneFunc

end

end Gaussian.RobustBorell
