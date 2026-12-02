import Gaussian.RobustBorell.Final
import Gaussian.RobustBorell.Function.FiniteSlopeCore
import Gaussian.RobustBorell.DefectFinal

/-!
# Finite-slope theorems for the one-function robust Borell theorem

This module contains the results of the one-function formalization of Theorem 1.5 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, whose target is the finite-slope
family `x ↦ Φ(⟪a, x⟫) = cdfAffine (n := n) a 0`:

* `robust_gaussian_stability_1_func_borellTex_corrected`: the power-law bound for positive
  deficit, and arbitrarily good `L¹` approximation for zero deficit;
* the `..._with_slack` theorems: the power-law bound plus an arbitrary additive slack `τ > 0`,
  with no case split on the deficit.

The exact zero-deficit statement for this family is false in dimension `1`
(`no_exact_zeroDefect_cdfAffine_model`); the slack-free theorem uses the `L¹`-closure of the
family, in `Gaussian.RobustBorell.Function.ClosedModel`.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-!
## Form with explicit smallness conditions

The theorems below keep the smallness conditions involving the regularization margin `ε0`.
-/

/-- The correlation threshold `cos(ε/2)` of the paper's change-of-correlation step
(Proposition 6.8 of Mossel–Neeman). -/
noncomputable def rho0_borellTex (ε : ℝ) : ℝ :=
  Real.cos (ε / 2)

/--
Theorem 1.5 of Mossel–Neeman with exponent `1/4 - ε`, conditional form: for measurable
`f : ℝⁿ → [0,1]` with mean `1/2`, `0 < ρ < 1`, `δ > 0` and
`J_ρ(f, f) ≥ borellJ (1/2) (1/2) ρ - δ`, there is `C > 0` such that, if `δ ≤ 1`, there is
`ε0 > 0` for which `2δ ≤ ε0/4` and `2δ ≤ (ε0/(4C))⁴ · √(1-ρ) / 2` imply
`‖f - cdfAffine a b‖_{L¹} ≤ (2 + C · 2^{1/4}) · (2δ/√(1-ρ))^{1/4-ε}` for some `a`, `b`.

Since `C` is chosen after `f` and enters the smallness conditions, the statement is weaker than
the paper's (see the implementation notes of `Gaussian.RobustBorell.Final`).
This is `Gaussian.RobustBorell.robust_gaussian_stability_1_func_sub_eps_oneScale`. The
unconditional statement for the closed target family is
`Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_borellTex`.
-/
theorem robust_gaussian_stability_1_func_borellTex_entryStyle
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1/4 : ℝ))
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ C : ℝ, 0 < C ∧
      (δ ≤ 1 →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (2 * δ ≤ ε0 / 4 →
            2 * δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
              ∃ (a : Fin n → ℝ) (b : ℝ),
                gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                  (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                    ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ))) := by
  simpa using
    (Gaussian.RobustBorell.robust_gaussian_stability_1_func_sub_eps_oneScale
      (ε := ε) (hε := hε) (hε_lt := hε_lt)
      (n := n) (f := f) (hf_meas := hf_meas) (h_range := hf_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

/-- `robust_gaussian_stability_1_func_borellTex_entryStyle` with `δ` replaced by the deficit
`δ(f,f) = borellDefect1Func n ρ f = borellJ (1/2) (1/2) ρ - J_ρ(f, f)`, assumed positive. -/

theorem robust_gaussian_stability_1_func_borellTex_entryStyle_of_borellDefect
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1/4 : ℝ))
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 < borellDefect1Func n ρ f) :
    ∃ C : ℝ, 0 < C ∧
      (borellDefect1Func n ρ f ≤ 1 →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (2 * borellDefect1Func n ρ f ≤ ε0 / 4 →
            2 * borellDefect1Func n ρ f ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
              ∃ (a : Fin n → ℝ) (b : ℝ),
                gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                  (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                    ((2 * borellDefect1Func n ρ f) / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ))) := by
  simpa [borellDefect1Func] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_sub_eps_oneScale_of_borellDefect
      (ε := ε) (hε := hε) (hε_lt := hε_lt)
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (hδ := hδ))

/--
Theorem 1.5 of Mossel–Neeman for the finite-slope family `cdfAffine a 0`, in the form that holds
for that family: there are `ρ0 < 1` and `C > 0` such that for measurable `f : ℝⁿ → [0,1]` with
mean `1/2` and `ρ ∈ (max ρ0 0, 1)`:

* if the deficit `δ(f,f)` is positive, some `a` has
  `‖f - Φ(⟪a, ·⟫)‖_{L¹} ≤ C (δ(f,f)/√(1-ρ))^{1/4-ε}`;
* if the deficit is zero, `f` is approximated within any `τ > 0` in `L¹` by such models.

By `no_exact_zeroDefect_cdfAffine_model`, the zero-deficit conclusion cannot in general be
improved to `L¹` distance zero from a single model.
-/
theorem robust_gaussian_stability_1_func_borellTex_corrected
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  ((0 < borellDefect1Func n ρ f →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                          C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε)) ∧
                    (borellDefect1Func n ρ f = 0 →
                      ∀ {τ : ℝ}, 0 < τ →
                        ∃ a : Fin n → ℝ,
                          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ)) := by
  rcases robust_gaussian_stability_1_func_borellTex_pos_of_borellDefect
      (ε := ε) hε hε_lt with
    ⟨ρ0pos, C, hρ0pos_lt, hC_pos, hpos⟩
  rcases robust_gaussian_stability_1_func_borellTex_zeroDefect_approx
      (ε := ε) hε hε_lt with
    ⟨ρ0zero, _Czero, hρ0zero_lt, _hCzero_pos, hzero⟩
  exact borellTex_corrected_exists_of_pos_zero
    (ε := ε) hρ0pos_lt hρ0zero_lt hC_pos hpos hzero

/--
The finite-slope bound with additive slack: there are `ρ0 < 1` and `C > 0` such that for
measurable `f : ℝⁿ → [0,1]` with mean `1/2`, `ρ ∈ (max ρ0 0, 1)`, `δ(f,f) ≥ 0`, and `τ > 0`,
some `a` has `‖f - Φ(⟪a, ·⟫)‖_{L¹} ≤ C (δ(f,f)/√(1-ρ))^{1/4-ε} + τ`.

The hypothesis `0 ≤ δ(f,f)` is the non-robust Borell inequality. The proof combines the
positive-deficit bound with the zero-deficit approximation.
-/
theorem robust_gaussian_stability_1_func_borellTex_of_borellDefect_with_slack
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 ≤ borellDefect1Func n ρ f →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                          C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  rcases robust_gaussian_stability_1_func_borellTex_pos_of_borellDefect
      (ε := ε) hε hε_lt with
    ⟨ρ0pos, C, hρ0pos_lt, hC_pos, hpos⟩
  rcases robust_gaussian_stability_1_func_borellTex_zeroDefect_approx
      (ε := ε) hε hε_lt with
    ⟨ρ0zero, _Czero, hρ0zero_lt, _hCzero_pos, hzero⟩
  exact borellTex_slack_exists_of_pos_zero
    (ε := ε) hε_lt hρ0pos_lt hρ0zero_lt hC_pos hpos hzero

/--
The slack form with an external deficit bound: under the hypotheses of
`robust_gaussian_stability_1_func_borellTex_of_borellDefect_with_slack`, if moreover
`J_ρ(f, f) ≥ borellJ (1/2) (1/2) ρ - δ`, then some `a` has
`‖f - Φ(⟪a, ·⟫)‖_{L¹} ≤ C (δ/√(1-ρ))^{1/4-ε} + τ`.
-/
theorem robust_gaussian_stability_1_func_borellTex_with_slack_aux_of_nonneg_defect
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 ≤ borellDefect1Func n ρ f →
                    gaussianNoiseStabilityJ' n ρ f f ≥
                        borellJ (1 / 2) (1 / 2) ρ - δ →
                      ∀ {τ : ℝ}, 0 < τ →
                        ∃ a : Fin n → ℝ,
                          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                            C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  let p : ℝ := borellTexExponent ε
  have hp_nonneg : 0 ≤ p := borellTexExponent_nonneg hε_lt
  rcases robust_gaussian_stability_1_func_borellTex_of_borellDefect_with_slack
      (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, hmain⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ δ hf_meas hf_range h_mean hρ0 hρ hdef_nonneg hnear τ hτ
  rcases hmain (n := n) (f := f) (ρ := ρ)
      hf_meas hf_range h_mean hρ0 hρ hdef_nonneg (τ := τ) hτ with
    ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hpow_le :
      (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ p ≤
        (δ / Real.sqrt (1 - ρ)) ^ p :=
    borellDefect1Func_rpow_div_sqrt_one_sub_le_of_near_opt
      (n := n) (f := f) hρ hdef_nonneg hnear hp_nonneg
  have hmul_le :
      C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ p ≤
        C * (δ / Real.sqrt (1 - ρ)) ^ p := by
    gcongr
  have hbound :
      C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ ≤
        C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
    simpa [p, borellTexExponent] using add_le_add_right hmul_le τ
  exact le_trans ha hbound

/--
The slack form with an external deficit bound, for all measurable `[0,1]`-valued `f` with mean
`1/2`: `‖f - Φ(⟪a, ·⟫)‖_{L¹} ≤ C (δ/√(1-ρ))^{1/4-ε} + τ` for some `a`, whenever
`J_ρ(f, f) ≥ borellJ (1/2) (1/2) ρ - δ`, `ρ ∈ (max ρ0 0, 1)` and `τ > 0`.

The nonnegativity of the deficit comes from the non-robust Borell inequality for measurable
functions. The statement differs from the printed theorem only by the slack `τ`, which is
needed when `f` is a zero-deficit extremizer.
-/
theorem robust_gaussian_stability_1_func_borellTex_with_slack_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  gaussianNoiseStabilityJ' n ρ f f ≥
                      borellJ (1 / 2) (1 / 2) ρ - δ →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                          C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  exact map_borellTex_constants
    (robust_gaussian_stability_1_func_borellTex_with_slack_aux_of_nonneg_defect
      (ε := ε) hε hε_lt)
    (fun {ρ0 C} hmain {n} {f} {ρ} {δ} hf_meas hf_range h_mean hρ0 hρ hnear τ hτ =>
      hmain (n := n) (f := f) (ρ := ρ) (δ := δ)
        hf_meas hf_range h_mean hρ0 hρ
        (borellDefect1Func_nonneg_of_borellTexData
          (n := n) (f := f) hf_meas hf_range hρ h_mean)
        hnear hτ)

/--
The finite-slope bound in deficit form with additive slack, for all measurable `[0,1]`-valued
`f` with mean `1/2`: `‖f - Φ(⟪a, ·⟫)‖_{L¹} ≤ C (δ(f,f)/√(1-ρ))^{1/4-ε} + τ` for some `a`.

This is `robust_gaussian_stability_1_func_borellTex_of_borellDefect_with_slack` with the
hypothesis `0 ≤ δ(f,f)` discharged by the measurable Borell inequality.
-/
theorem robust_gaussian_stability_1_func_borellTex_with_slack
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  ∀ {τ : ℝ}, 0 < τ →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  exact map_borellTex_constants
    (robust_gaussian_stability_1_func_borellTex_of_borellDefect_with_slack
      (ε := ε) hε hε_lt)
    (fun {ρ0 C} hmain {n} {f} {ρ} hf_meas hf_range h_mean hρ0 hρ τ hτ =>
      hmain (n := n) (f := f) (ρ := ρ)
        hf_meas hf_range h_mean hρ0 hρ
        (borellDefect1Func_nonneg_of_borellTexData
          (n := n) (f := f) hf_meas hf_range hρ h_mean)
        hτ)

/--
The deficit form with slack for `C³` functions `f` with values in `[δ, 1 - δ]` (`0 < δ ≤ 1/2`)
and polynomially growing first, second and third derivatives; here the nonnegativity of the
deficit comes from the smooth non-robust Borell inequality.

The slack-free statement holds for the closed target family
(`robust_gaussian_stability_1_func_borellTex`).
-/
theorem robust_gaussian_stability_1_func_borellTex_with_slack_of_uniformInterior_smooth
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
        0 < δ →
          δ ≤ 1 / 2 →
            (∀ x, δ ≤ f x ∧ f x ≤ 1 - δ) →
              Measurable f →
                ContDiff ℝ 3 f →
                  Continuous f →
                    (∃ C' m : ℝ, 0 < C' ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C' * (1 + ‖y‖ ^ m)) →
                      (∃ C' m : ℝ, 0 < C' ∧ 0 ≤ m ∧
                        ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C' * (1 + ‖y‖ ^ m)) →
                        (∃ C' m : ℝ, 0 < C' ∧ 0 ≤ m ∧
                          ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤
                            C' * (1 + ‖y‖ ^ m)) →
                          gaussianMean n f = (1 / 2 : ℝ) →
                            ρ0 < ρ →
                              (0 < ρ ∧ ρ < 1) →
                                ∀ {τ : ℝ}, 0 < τ →
                                  ∃ a : Fin n → ℝ,
                                    gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                                      C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  exact map_borellTex_constants
    (robust_gaussian_stability_1_func_borellTex_of_borellDefect_with_slack
      (ε := ε) hε hε_lt)
    (fun {ρ0 C} hmain {n} {f} {ρ} {δ} hδ hδ_half hf_range hf_meas hf_smooth hf_cont
      hf_grad_growth hf_hess_growth hf_third_growth h_mean hρ0 hρ τ hτ =>
      hmain (n := n) (f := f) (ρ := ρ)
        hf_meas
        (by
          intro x
          have hx := hf_range x
          constructor
          · linarith [hδ, hx.1]
          · linarith [hδ, hδ_half, hx.2])
        h_mean hρ0 hρ
        (borellDefect1Func_nonneg_of_uniformInterior_smooth (n := n) (f := f)
          (δ := δ) hδ hδ_half hf_range hf_meas hf_smooth hf_cont
          hf_grad_growth hf_hess_growth hf_third_growth ρ hρ h_mean)
        hτ)

/--
The slack form with an external deficit bound, under the smoothness and range hypotheses of
`robust_gaussian_stability_1_func_borellTex_with_slack_of_uniformInterior_smooth` (with margin
`ε0`): if `J_ρ(f, f) ≥ borellJ (1/2) (1/2) ρ - δ`, then `f` is within
`C (δ/√(1-ρ))^{1/4-ε} + τ` in `L¹` of a model `Φ(⟪a, ·⟫)`.
-/
theorem robust_gaussian_stability_1_func_borellTex_with_slack_aux_of_uniformInterior_smooth
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ ε0 : ℝ},
        0 < ε0 →
          ε0 ≤ 1 / 2 →
            (∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0) →
              Measurable f →
                ContDiff ℝ 3 f →
                  Continuous f →
                    (∃ C' m : ℝ, 0 < C' ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C' * (1 + ‖y‖ ^ m)) →
                      (∃ C' m : ℝ, 0 < C' ∧ 0 ≤ m ∧
                        ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C' * (1 + ‖y‖ ^ m)) →
                        (∃ C' m : ℝ, 0 < C' ∧ 0 ≤ m ∧
                          ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤
                            C' * (1 + ‖y‖ ^ m)) →
                          gaussianMean n f = (1 / 2 : ℝ) →
                            ρ0 < ρ →
                              (0 < ρ ∧ ρ < 1) →
                                gaussianNoiseStabilityJ' n ρ f f ≥
                                    borellJ (1 / 2) (1 / 2) ρ - δ →
                                  ∀ {τ : ℝ}, 0 < τ →
                                    ∃ a : Fin n → ℝ,
                                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                                        C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  let p : ℝ := borellTexExponent ε
  have hp_nonneg : 0 ≤ p := borellTexExponent_nonneg hε_lt
  rcases robust_gaussian_stability_1_func_borellTex_with_slack_of_uniformInterior_smooth
      (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, hmain⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ δ ε0 hε0 hε0_half hf_range hf_meas hf_smooth hf_cont
    hf_grad_growth hf_hess_growth hf_third_growth h_mean hρ0 hρ hnear τ hτ
  have hdef_nonneg :
      0 ≤ borellDefect1Func n ρ f :=
    borellDefect1Func_nonneg_of_uniformInterior_smooth (n := n) (f := f)
      (δ := ε0) hε0 hε0_half hf_range hf_meas hf_smooth hf_cont
      hf_grad_growth hf_hess_growth hf_third_growth ρ hρ h_mean
  have hpow_le :
      (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ p ≤
        (δ / Real.sqrt (1 - ρ)) ^ p :=
    borellDefect1Func_rpow_div_sqrt_one_sub_le_of_near_opt
      (n := n) (f := f) hρ hdef_nonneg hnear hp_nonneg
  rcases hmain (n := n) (f := f) (ρ := ρ) (δ := ε0)
      hε0 hε0_half hf_range hf_meas hf_smooth hf_cont
      hf_grad_growth hf_hess_growth hf_third_growth h_mean hρ0 hρ
      (τ := τ) hτ with
    ⟨a, ha_def⟩
  refine ⟨a, ?_⟩
  have hmul_le :
      C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ p ≤
        C * (δ / Real.sqrt (1 - ρ)) ^ p := by
    gcongr
  have hbound :
      C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ ≤
        C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
    simpa [p, borellTexExponent] using add_le_add_right hmul_le τ
  exact le_trans ha_def hbound


end

end OneFunc

end Gaussian.RobustBorell
