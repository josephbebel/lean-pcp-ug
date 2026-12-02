import Gaussian.Isoperimetry.L1IndicatorApprox
import Gaussian.Isoperimetry.L1SetTransfer
import Gaussian.Borell.J.Measurability
import Gaussian.Borell.Crossing
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Borell noise-stability inequalities (Gaussian space)

This file states Borell's inequality in the two forms used elsewhere in the library:

1. **Set version** (no smoothness assumptions):
   `gaussianNoiseStabilitySet A ρ ≤ Γ_ρ(γ(A))`.

2. **Function version** (under the smoothness and uniform-interior hypotheses of the semigroup
   proof):
   `gaussianNoiseStability n ρ f ≤ Γ_ρ(E[f])`.

The underlying results (`noiseStability_truncated_le_borellJ`,
`set_noise_stability_le_borellJ`) are formulated in terms of
  - the J-functional stability `gaussianNoiseStabilityJ'`, and
  - explicit event probabilities (for sets).
This file converts them to statements about `gaussianNoiseStability` and `borelGamma`.

## Implementation notes

- `borelGamma ρ μ` is *defined* as `borellJ μ μ ρ` (`Gaussian.Borell.J.Basic`).
- The step from stability `E[f(X)f(Y)]` to J-stability `E[J(f(X),f(Y);ρ)]` is the
  elementary pointwise inequality `x*y ≤ borellJ x y ρ` for `x,y ∈ [0,1]`, proved below from the
  Gaussian FKG inequality on rectangles (`gaussian_fkg_rectangle`).
- The set inequality is unconditional (for measurable sets). The function inequality here
  assumes the smoothness and truncation hypotheses of the semigroup proof; the measurable
  `[0,1]`-valued version is in `Gaussian.Borell.Nonrobust`.
-/

/-!
## 1. A pointwise inequality: `x*y ≤ borellJ x y ρ` on `[0,1] × [0,1]`

Mathematically: for `0 < ρ < 1`, the bivariate Gaussian law is positively associated, so for any
thresholds `a,b` we have

`P[X ≤ a ∧ Y ≤ b] ≥ P[X ≤ a] P[Y ≤ b]`.

The definition of `borellJ x y ρ` is exactly the LHS evaluated at `a = Φ⁻¹(x)` and `b = Φ⁻¹(y)` in
the interior `(0,1) × (0,1)`, with boundary values filled in by hand. The proof treats the
boundary cases `x ∈ {0,1}` or `y ∈ {0,1}` directly, and in the interior applies
`gaussian_fkg_rectangle` and `Φ(Φ⁻¹(x)) = x` (`stdNormalCDF_quantile_eq`).
-/

lemma mul_le_borellJ_of_Icc (x y ρ : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hρ : 0 < ρ ∧ ρ < 1) :
    x * y ≤ borellJ x y ρ := by
  -- Boundary case 1: `x = 0`.
  by_cases hx0 : x = 0
  · subst hx0
    simp [borellJ]
  -- Boundary case 2: `y = 0`.
  by_cases hy0 : y = 0
  · subst hy0
    simp [borellJ]
  -- Boundary case 3: `x = 1`.
  by_cases hx1 : x = 1
  · subst hx1
    -- Then `borellJ 1 y ρ = y` (unless `y = 0`, already handled).
    have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hy_not_le0 : ¬ y ≤ 0 := not_le_of_gt hy_pos
    by_cases hy1 : y = 1
    · subst hy1
      -- Corner `(1,1)`: both sides are 1.
      have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp [borellJ, h10]
    · have hy_lt_one : y < 1 := lt_of_le_of_ne hy.2 hy1
      have hy_not_ge1 : ¬ y ≥ 1 := not_le_of_gt hy_lt_one
      have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp [borellJ, h10, hy_not_le0, hy_not_ge1]
  -- Boundary case 4: `y = 1`.
  by_cases hy1 : y = 1
  · subst hy1
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx_not_le0 : ¬ x ≤ 0 := not_le_of_gt hx_pos
    have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    by_cases hx1 : x = 1
    · subst hx1
      have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp [borellJ, h10]
    · have hx_lt_one : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hx_not_ge1 : ¬ x ≥ 1 := not_le_of_gt hx_lt_one
      simp [borellJ, h10, hx_not_le0, hx_not_ge1]

  -- Interior case: `0 < x < 1` and `0 < y < 1`.
  have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  have hx_lt_one : x < 1 := lt_of_le_of_ne hx.2 hx1
  have hy_lt_one : y < 1 := lt_of_le_of_ne hy.2 hy1

  -- Apply Gaussian FKG on the rectangle `(-∞, Φ⁻¹(x)] × (-∞, Φ⁻¹(y)]`.
  have h_fkg :
      stdNormalCDF (stdNormalQuantile x) * stdNormalCDF (stdNormalQuantile y) ≤
        (bivariateGaussian ρ).real
          (Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile y)) :=
    gaussian_fkg_rectangle ρ (stdNormalQuantile x) (stdNormalQuantile y) hρ
  have hx_cdf : stdNormalCDF (stdNormalQuantile x) = x :=
    stdNormalCDF_quantile_eq x ⟨hx_pos, hx_lt_one⟩
  have hy_cdf : stdNormalCDF (stdNormalQuantile y) = y :=
    stdNormalCDF_quantile_eq y ⟨hy_pos, hy_lt_one⟩
  have hxy :
      x * y ≤
        (bivariateGaussian ρ).real
          (Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile y)) := by
    simpa [hx_cdf, hy_cdf] using h_fkg

  have hx_not_le0 : ¬ x ≤ 0 := not_le_of_gt hx_pos
  have hy_not_le0 : ¬ y ≤ 0 := not_le_of_gt hy_pos
  have hx_not_ge1 : ¬ x ≥ 1 := not_le_of_gt hx_lt_one
  have hy_not_ge1 : ¬ y ≥ 1 := not_le_of_gt hy_lt_one
  have h_not_or : ¬ (x ≤ 0 ∨ y ≤ 0) := by
    exact not_or.mpr ⟨hx_not_le0, hy_not_le0⟩
  simpa [borellJ, h_not_or, hx_not_ge1, hy_not_ge1] using hxy

/-!
## 2. From stability to J-stability

For `0 < ρ < 1` and `f : ℝⁿ → [0,1]`, we have the pointwise bound

`f(X)f(Y) ≤ J(f(X), f(Y); ρ)`.

Integrating over the product bivariate Gaussian measure gives:

`gaussianNoiseStability n ρ f ≤ gaussianNoiseStabilityJ' n ρ f f`.
-/

lemma gaussianNoiseStability_le_gaussianNoiseStabilityJ (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_meas : Measurable f) :
    gaussianNoiseStability n ρ f ≤ gaussianNoiseStabilityJ' n ρ f f := by
  classical
  -- Expand both definitions over the common product measure `μ2n`.
  let μ2n : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  have hx_coords_meas : Measurable x_coords := by
    simpa [x_coords] using
      (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
  have hy_coords_meas : Measurable y_coords := by
    simpa [y_coords] using
      (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))

  have h_meas_mul :
      Measurable (fun xy : Fin n → ℝ × ℝ => f (x_coords xy) * f (y_coords xy)) :=
    (hf_meas.comp hx_coords_meas).mul (hf_meas.comp hy_coords_meas)
  have h_pair_meas :
      Measurable (fun xy : Fin n → ℝ × ℝ => (f (x_coords xy), f (y_coords xy))) :=
    Measurable.prodMk (hf_meas.comp hx_coords_meas) (hf_meas.comp hy_coords_meas)
  have hJ_meas : Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) :=
    borellJ_measurable ρ hρ
  have h_meas_J :
      Measurable (fun xy : Fin n → ℝ × ℝ => borellJ (f (x_coords xy)) (f (y_coords xy)) ρ) :=
    hJ_meas.comp h_pair_meas

  -- Integrability of both integrands (bounded by 1 on a probability space).
  have h_int_mul :
      Integrable (fun xy : Fin n → ℝ × ℝ => f (x_coords xy) * f (y_coords xy)) μ2n := by
    refine MeasureTheory.Integrable.of_bound (h_meas_mul.aestronglyMeasurable) 1 ?_
    filter_upwards with xy
    have hx := hf_range (x_coords xy)
    have hy := hf_range (y_coords xy)
    have h_le_one :
        f (x_coords xy) * f (y_coords xy) ≤ (1 : ℝ) := by
      simpa using
        (mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0 : ℝ) ≤ 1))
    have h_abs_le_one :
        |f (x_coords xy)| * |f (y_coords xy)| ≤ (1 : ℝ) := by
      simpa [abs_of_nonneg hx.1, abs_of_nonneg hy.1] using h_le_one
    simpa [norm_mul, Real.norm_eq_abs] using h_abs_le_one
  have h_int_J :
      Integrable (fun xy : Fin n → ℝ × ℝ => borellJ (f (x_coords xy)) (f (y_coords xy)) ρ) μ2n := by
    refine MeasureTheory.Integrable.of_bound (h_meas_J.aestronglyMeasurable) 1 ?_
    filter_upwards with xy
    have hx := hf_range (x_coords xy)
    have hy := hf_range (y_coords xy)
    have hJ := borellJ_range (f (x_coords xy)) (f (y_coords xy)) ρ hx hy hρ
    have hJ_le_one : borellJ (f (x_coords xy)) (f (y_coords xy)) ρ ≤ (1 : ℝ) := by
      exact le_trans hJ.2 (le_trans (min_le_left _ _) hx.2)
    have hJ_nonneg : 0 ≤ borellJ (f (x_coords xy)) (f (y_coords xy)) ρ := hJ.1
    simpa [Real.norm_eq_abs, abs_of_nonneg hJ_nonneg] using hJ_le_one

  -- Pointwise inequality and integrate.
  have h_pointwise :
      (fun xy : Fin n → ℝ × ℝ => f (x_coords xy) * f (y_coords xy)) ≤
        (fun xy : Fin n → ℝ × ℝ => borellJ (f (x_coords xy)) (f (y_coords xy)) ρ) := by
    intro xy
    exact mul_le_borellJ_of_Icc (f (x_coords xy)) (f (y_coords xy)) ρ
      (hf_range (x_coords xy)) (hf_range (y_coords xy)) hρ

  have h_integral :
      (∫ xy : Fin n → ℝ × ℝ, f (x_coords xy) * f (y_coords xy) ∂μ2n) ≤
        ∫ xy : Fin n → ℝ × ℝ, borellJ (f (x_coords xy)) (f (y_coords xy)) ρ ∂μ2n :=
    MeasureTheory.integral_mono h_int_mul h_int_J h_pointwise
  simpa [gaussianNoiseStability, gaussianNoiseStabilityJ', μ2n, x_coords, y_coords] using h_integral

/-!
## 3. Borell's inequality
-/

/-- **Borell inequality, set version**.

For any measurable set `A ⊆ ℝⁿ` and `0 < ρ < 1`,

`Stab_ρ(A) ≤ Γ_ρ(γ(A))`.

This is `set_noise_stability_le_borellJ` plus rewriting:
- `Stab_ρ(A)` is `gaussianNoiseStabilitySet A ρ`,
- `γ(A)` is `gaussianMeasure A`,
- `Γ_ρ(μ)` is `borelGamma ρ μ = borellJ μ μ ρ`.
-/
theorem gaussianNoiseStabilitySet_le_borelGamma {n : ℕ} (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    gaussianNoiseStabilitySet A ρ ≤ borelGamma ρ (gaussianMeasure A) := by
  have h :=
    (set_noise_stability_le_borellJ (n := n) A hA ρ hρ)
  rw [gaussianNoiseStabilitySet_eq_measureReal_both (n := n) A ρ hA]
  simpa [borelGamma, gaussianMeasure, gaussianMeasure', MeasureTheory.Measure.real] using h

/-- **Borell inequality, function version** (smooth, truncated hypotheses).

Hypotheses:
- `f` takes values in `[δ, 1-δ]` for some `0 < δ ≤ 1/2` (uniform interior bounds)
- `f` is measurable, continuous and `C³`, and its first, second and third derivatives grow at
  most polynomially
- `0 < ρ < 1`

Conclusion:
`Stab_ρ(f) ≤ Γ_ρ(E[f])`.

Proof:
1. Use `gaussianNoiseStability_le_gaussianNoiseStabilityJ` (Section 2) to go from stability to
   J-stability.
2. Use `noiseStability_truncated_le_borellJ` to bound J-stability by `borellJ` of
   the mean.
3. Rewrite `borellJ (E[f]) (E[f]) ρ` as `borelGamma ρ (E[f])`.
-/
theorem gaussianNoiseStability_le_borelGamma_of_truncated {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1/2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ)
    (hf_meas : Measurable f) (hf_smooth : ContDiff ℝ 3 f) (hf_cont : Continuous f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    gaussianNoiseStability n ρ f ≤ borelGamma ρ (gaussianMean n f) := by
  have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
    ⟨le_trans (le_of_lt hδ) (hf_range x).1, le_trans (hf_range x).2 (by linarith)⟩

  -- Mean lies strictly in (0,1) because `f ∈ [δ, 1-δ]` pointwise with `δ > 0`.
  have hμf : 0 < gaussianMean n f ∧ gaussianMean n f < 1 := by
    let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    have h_int : Integrable f γn := by
      refine MeasureTheory.Integrable.of_bound (hf_meas.aestronglyMeasurable) 1 ?_
      filter_upwards with x
      have hx := hf_range01 x
      have h_abs : |f x| ≤ 1 := by
        exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      simpa [Real.norm_eq_abs] using h_abs
    have hδ_int : Integrable (fun _ : Fin n → ℝ => (δ : ℝ)) γn :=
      MeasureTheory.integrable_const δ
    have h1δ_int : Integrable (fun _ : Fin n → ℝ => (1 - δ : ℝ)) γn :=
      MeasureTheory.integrable_const (1 - δ)
    have h_lower : (δ : ℝ) ≤ gaussianMean n f := by
      -- Integrate `δ ≤ f` and use `∫ δ = δ` on a probability space.
      have hmono :
          (∫ x : Fin n → ℝ, (δ : ℝ) ∂γn) ≤ ∫ x : Fin n → ℝ, f x ∂γn :=
        MeasureTheory.integral_mono hδ_int h_int (fun x => (hf_range x).1)
      change (δ : ℝ) ≤ ∫ x : Fin n → ℝ, f x ∂γn
      simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hmono
    have h_upper : gaussianMean n f ≤ (1 - δ : ℝ) := by
      have hmono :
          (∫ x : Fin n → ℝ, f x ∂γn) ≤ ∫ x : Fin n → ℝ, (1 - δ : ℝ) ∂γn :=
        MeasureTheory.integral_mono h_int h1δ_int (fun x => (hf_range x).2)
      change (∫ x : Fin n → ℝ, f x ∂γn) ≤ (1 - δ : ℝ)
      simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hmono
    refine ⟨lt_of_lt_of_le hδ h_lower, ?_⟩
    have : (1 - δ : ℝ) < 1 := by linarith [hδ]
    exact lt_of_le_of_lt h_upper this

  -- Step 1: stability ≤ J-stability.
  have h_stab_le_J :
      gaussianNoiseStability n ρ f ≤ gaussianNoiseStabilityJ' n ρ f f :=
    gaussianNoiseStability_le_gaussianNoiseStabilityJ n ρ f hρ hf_range01 hf_meas

  -- Step 2: J-stability ≤ borellJ(mean, mean; ρ), by the semigroup argument.
  have h_J_le :
      gaussianNoiseStabilityJ' n ρ f f ≤ borellJ (gaussianMean n f) (gaussianMean n f) ρ :=
    noiseStability_truncated_le_borellJ (n := n) (f := f) (δ := δ)
      hδ hδ_half hf_range hf_meas hf_smooth hf_cont
      hf_grad_growth hf_hess_growth hf_third_growth ρ hρ hμf

  -- Step 3: combine and rewrite `borellJ` as `borelGamma`.
  exact le_trans h_stab_le_J (by simpa [borelGamma] using h_J_le)

end Gaussian
