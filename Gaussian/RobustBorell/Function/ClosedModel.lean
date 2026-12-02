import Gaussian.RobustBorell.Function.FiniteSlope
import Gaussian.RobustBorell.Function.Model
import Gaussian.RobustBorell.Function.HalfspaceModel
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# One-function robust Borell theorem with the closed target family

Theorem 1.5 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, approximates `f` by
finite-slope models `x ↦ Φ(⟨a, x⟩)`. As printed it fails in the exact zero-defect case: the
equality cases also include halfspace indicators, which arise as infinite-slope limits.

This file proves the corrected theorem, with the target family enlarged to the Gaussian
`L¹`-closure of the finite-slope `cdfAffine` models (`IsBorellTexModel`). With that target
family, the paper's power-law bound holds with no additive slack.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- Combines the positive-defect and zero-defect cases into a single closed-family model `g`
with `‖f - g‖_{L¹(γ)} ≤ C (δ / sqrt(1-ρ))^(1/4-ε)`, where `δ = borellDefect1Func n ρ f`. -/
private lemma exists_borellTexModel_of_corrected_branches
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ C ε : ℝ}
    (hdef_nonneg : 0 ≤ borellDefect1Func n ρ f)
    (hp_pos : 0 < borellTexExponent ε)
    (hbranches :
      (0 < borellDefect1Func n ρ f →
        ∃ a : Fin n → ℝ,
          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
            C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε) ∧
      (borellDefect1Func n ρ f = 0 →
        ∀ {τ : ℝ}, 0 < τ →
          ∃ a : Fin n → ℝ,
            gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ)) :
    ∃ g : (Fin n → ℝ) → ℝ,
      IsBorellTexModel n g ∧
      gaussianL1Distance' n f g ≤
        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε := by
  rcases hbranches with ⟨hpos, hzero⟩
  by_cases hdef0 : borellDefect1Func n ρ f = 0
  · refine ⟨f, ?_, ?_⟩
    · intro τ hτ
      exact hzero hdef0 hτ
    · simp only [gaussianL1Distance', sub_self, abs_zero, MeasureTheory.integral_zero]
      rw [hdef0]
      simp [Real.zero_rpow hp_pos.ne']
  · have hdef_pos : 0 < borellDefect1Func n ρ f :=
      borellDefect1Func_pos_of_nonneg_of_ne hdef_nonneg hdef0
    rcases hpos hdef_pos with ⟨a, ha⟩
    refine ⟨cdfAffine (n := n) a 0, ?_, ?_⟩
    · intro τ hτ
      refine ⟨a, ?_⟩
      simp only [gaussianL1Distance', sub_self, abs_zero, MeasureTheory.integral_zero]
      linarith
    simpa using ha

/--
One-function robust Borell theorem (Theorem 1.5 of Mossel–Neeman, corrected). For
`0 < ε < 1/4` there are `ρ0 < 1` and `C > 0` such that every measurable `f : ℝⁿ → [0,1]` with
`E_γ[f] = 1/2` and every `ρ ∈ (ρ0, 1)` admit a `g` in the closed target family with
`‖f - g‖_{L¹(γ)} ≤ C (δ / sqrt(1-ρ))^(1/4-ε)`, where `δ = borellDefect1Func n ρ f`.

The power law is the paper's, but the target family is enlarged from the finite-slope models
`Φ(⟨a, x⟩)` to their Gaussian `L¹`-closure, which contains the halfspace-indicator equality
cases as infinite-slope limits.
-/
theorem robust_gaussian_stability_1_func_borellTex
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  ∃ g : (Fin n → ℝ) → ℝ,
                    IsBorellTexModel n g ∧
                    gaussianL1Distance' n f g ≤
                      C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) := by
  rcases robust_gaussian_stability_1_func_borellTex_corrected
      (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, hmain⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ hf_meas hf_range h_mean hρ0 hρ
  have hdef_nonneg :
      0 ≤ borellDefect1Func n ρ f :=
    borellDefect1Func_nonneg_of_borellTexData
      (n := n) (f := f) hf_meas hf_range hρ h_mean
  rcases hmain (n := n) (f := f) (ρ := ρ) hf_meas hf_range h_mean hρ0 hρ with
    hbranches
  exact exists_borellTexModel_of_corrected_branches
    (n := n) (f := f) (ρ := ρ) (C := C) (ε := ε)
    hdef_nonneg (borellTexExponent_pos hε_lt) hbranches

end

end OneFunc

end Gaussian.RobustBorell
