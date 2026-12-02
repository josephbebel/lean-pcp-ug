import Gaussian.Bivariate.Defs
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Prod
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory

/-!
# Moments of the bivariate Gaussian distribution

Moment identities for `bivariateGaussian ρ`, the law of `(Z₁, ρZ₁ + √(1-ρ²)Z₂)` for independent
standard Gaussians `Z₁, Z₂`. This law is defined for every real `ρ`; for `|ρ| ≤ 1` it is the
standard bivariate Gaussian with correlation `ρ`, while for `|ρ| > 1` the square root vanishes
(`Real.sqrt` of a negative number is `0`) and the second variance is `ρ²`.

* `E[X] = 0`, `E[Y] = 0`;
* `E[X²] = 1`, and `E[Y²] = ρ² + √(1-ρ²)²` for every `ρ` (`= 1` when `|ρ| ≤ 1`);
* `E[XY] = ρ` and `Cov(X, Y) = ρ` for every `ρ`.
-/

section StandardGaussianMoments

/-- The mean of N(0,1) is 0. -/
lemma gaussianReal_mean : ∫ x, x ∂(gaussianReal 0 1) = 0 :=
  integral_id_gaussianReal

/-- The second moment `E[X²]` of `N(0,1)` equals `1`, since the variance is `1` and the mean `0`. -/
lemma gaussianReal_sq : ∫ x, x^2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := variance_id_gaussianReal
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  convert hvar using 1

/-- Identity is integrable under standard Gaussian. -/
lemma integrable_id_gaussianReal : Integrable id (gaussianReal (0 : ℝ) 1) :=
  IsGaussian.integrable_id

/-- Square is integrable under standard Gaussian. -/
lemma integrable_sq_gaussianReal : Integrable (fun x => x^2) (gaussianReal (0 : ℝ) 1) := by
  have h := IsGaussian.memLp_two_id (μ := gaussianReal (0 : ℝ) 1)
  have h2 : Integrable (fun x => id x ^ 2) (gaussianReal (0 : ℝ) 1) := h.integrable_sq
  simp only [id_eq] at h2
  exact h2

/-- The integral of a constant over the standard Gaussian equals the constant. -/
lemma integral_const_gaussianReal (c : ℝ) : ∫ _ : ℝ, c ∂(gaussianReal (0 : ℝ) 1) = c := by
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- `E[Z₁ Z₂] = 0` for independent standard Gaussians `Z₁, Z₂`. -/
lemma gaussianReal_prod_cross_moment :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  let γ := gaussianReal (0 : ℝ) 1
  have h_int : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (γ.prod γ) :=
    Integrable.mul_prod integrable_id_gaussianReal integrable_id_gaussianReal
  rw [integral_prod _ h_int]
  -- The inner integral: ∫ y, x * y ∂γ = x * ∫ y, y ∂γ = x * 0 = 0
  have h_inner : ∀ x : ℝ, ∫ y, x * y ∂γ = x * ∫ y, y ∂γ := fun x => integral_const_mul x id
  have h_mean : ∫ y, y ∂γ = 0 := integral_id_gaussianReal
  simp only [h_inner, h_mean, mul_zero, integral_zero]

end StandardGaussianMoments

section BivariateGaussianMoments

variable (ρ : ℝ)

/-- `∫∫ x ∂γ(y) ∂γ(x) = 0` for the standard Gaussian `γ`. -/
private lemma integral_fst_prod_gaussianReal :
    ∫ x : ℝ, ∫ _ : ℝ, x ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) = 0 := by
  have h : ∀ x : ℝ, ∫ _ : ℝ, x ∂(gaussianReal 0 1) = x := integral_const_gaussianReal
  simp only [h, integral_id_gaussianReal]

/-- `∫∫ x² ∂γ(y) ∂γ(x) = 1` for the standard Gaussian `γ`. -/
private lemma integral_sq_fst_prod_gaussianReal :
    ∫ x : ℝ, ∫ _ : ℝ, x^2 ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) = 1 := by
  have h : ∀ x : ℝ, ∫ _ : ℝ, x^2 ∂(gaussianReal 0 1) = x^2 := fun x => integral_const_gaussianReal (x^2)
  simp only [h, gaussianReal_sq]

/-- `E[X] = 0` under `bivariateGaussian ρ`, for every `ρ`. -/
lemma bivariateGaussian_mean_fst :
    ∫ p : ℝ × ℝ, p.1 ∂(bivariateGaussian ρ) = 0 := by
  let γ := gaussianReal (0 : ℝ) 1
  unfold bivariateGaussian
  rw [integral_map (gaussianCoupling ρ).measurable.aemeasurable
      measurable_fst.aestronglyMeasurable]
  simp only [gaussianCoupling_apply]
  have h_int : Integrable (fun z : ℝ × ℝ => z.1) (γ.prod γ) :=
    Integrable.comp_fst integrable_id_gaussianReal γ
  rw [integral_prod _ h_int]
  exact integral_fst_prod_gaussianReal

/-- `E[Y] = 0` under `bivariateGaussian ρ`, for every `ρ`. -/
lemma bivariateGaussian_mean_snd :
    ∫ p : ℝ × ℝ, p.2 ∂(bivariateGaussian ρ) = 0 := by
  let γ := gaussianReal (0 : ℝ) 1
  unfold bivariateGaussian
  rw [integral_map (gaussianCoupling ρ).measurable.aemeasurable
      measurable_snd.aestronglyMeasurable]
  simp only [gaussianCoupling_apply]
  have h_int1 : Integrable (fun z : ℝ × ℝ => ρ * z.1) (γ.prod γ) :=
    (Integrable.comp_fst integrable_id_gaussianReal γ).const_mul ρ
  have h_int2 : Integrable (fun z : ℝ × ℝ => Real.sqrt (1 - ρ^2) * z.2) (γ.prod γ) :=
    (Integrable.comp_snd integrable_id_gaussianReal γ).const_mul _
  rw [integral_add h_int1 h_int2]
  have hI1 :
      ∫ z : ℝ × ℝ, ρ * z.1 ∂(γ.prod γ) = ρ * ∫ z : ℝ × ℝ, z.1 ∂(γ.prod γ) := by
    simpa using (integral_const_mul (r := ρ) (f := fun z : ℝ × ℝ => z.1) (μ := γ.prod γ))
  have hI2 :
      ∫ z : ℝ × ℝ, Real.sqrt (1 - ρ ^ 2) * z.2 ∂(γ.prod γ) =
        Real.sqrt (1 - ρ ^ 2) * ∫ z : ℝ × ℝ, z.2 ∂(γ.prod γ) := by
    simpa using (integral_const_mul
      (r := Real.sqrt (1 - ρ ^ 2)) (f := fun z : ℝ × ℝ => z.2) (μ := γ.prod γ))
  rw [hI1, hI2]
  have h_fst : ∫ (z : ℝ × ℝ), z.1 ∂(γ.prod γ) = 0 := by
    have h_int : Integrable (fun z : ℝ × ℝ => z.1) (γ.prod γ) :=
      Integrable.comp_fst integrable_id_gaussianReal γ
    rw [integral_prod _ h_int]
    exact integral_fst_prod_gaussianReal
  have h_snd : ∫ (z : ℝ × ℝ), z.2 ∂(γ.prod γ) = 0 := by
    have h_int : Integrable (fun z : ℝ × ℝ => z.2) (γ.prod γ) :=
      Integrable.comp_snd integrable_id_gaussianReal γ
    rw [integral_prod_symm _ h_int]
    -- ∫ y, ∫ x, y ∂γ ∂γ = ∫ y, y ∂γ = 0
    have h : ∀ y : ℝ, ∫ _ : ℝ, y ∂γ = y := integral_const_gaussianReal
    simp only [h]
    exact integral_id_gaussianReal
  simp [h_fst, h_snd]

/-- `E[X²] = 1` under `bivariateGaussian ρ`, for every `ρ`. -/
lemma bivariateGaussian_sq_fst :
    ∫ p : ℝ × ℝ, p.1^2 ∂(bivariateGaussian ρ) = 1 := by
  let γ := gaussianReal (0 : ℝ) 1
  unfold bivariateGaussian
  rw [integral_map (gaussianCoupling ρ).measurable.aemeasurable
      (measurable_fst.pow_const 2).aestronglyMeasurable]
  simp only [gaussianCoupling_apply]
  have h_int : Integrable (fun z : ℝ × ℝ => z.1^2) (γ.prod γ) :=
    Integrable.comp_fst integrable_sq_gaussianReal γ
  rw [integral_prod _ h_int]
  exact integral_sq_fst_prod_gaussianReal

/-- `E[XY] = ρ` under `bivariateGaussian ρ`, for every real `ρ`. -/
theorem bivariateGaussian_cross_moment :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂(bivariateGaussian ρ) = ρ := by
  let γ := gaussianReal (0 : ℝ) 1
  have hprod : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := by
    change Measurable ((fun p : ℝ × ℝ => p.1) * fun p => p.2)
    exact measurable_fst.mul measurable_snd
  unfold bivariateGaussian
  rw [integral_map (gaussianCoupling ρ).measurable.aemeasurable
      hprod.aestronglyMeasurable]
  simp only [gaussianCoupling_apply]
  have h_expand : ∀ z : ℝ × ℝ,
      z.1 * (ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) =
      ρ * z.1^2 + Real.sqrt (1 - ρ^2) * (z.1 * z.2) := by intro z; ring
  simp_rw [h_expand]
  have h_int1 : Integrable (fun z : ℝ × ℝ => ρ * z.1^2) (γ.prod γ) :=
    (Integrable.comp_fst integrable_sq_gaussianReal γ).const_mul ρ
  have h_int2 : Integrable (fun z : ℝ × ℝ => Real.sqrt (1 - ρ^2) * (z.1 * z.2)) (γ.prod γ) :=
    (Integrable.mul_prod integrable_id_gaussianReal integrable_id_gaussianReal).const_mul _
  rw [integral_add h_int1 h_int2]
  have hI1 :
      ∫ z : ℝ × ℝ, ρ * z.1 ^ 2 ∂(γ.prod γ) =
        ρ * ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(γ.prod γ) := by
    simpa using (integral_const_mul (r := ρ) (f := fun z : ℝ × ℝ => z.1 ^ 2) (μ := γ.prod γ))
  have hI2 :
      ∫ z : ℝ × ℝ, Real.sqrt (1 - ρ ^ 2) * (z.1 * z.2) ∂(γ.prod γ) =
        Real.sqrt (1 - ρ ^ 2) * ∫ z : ℝ × ℝ, z.1 * z.2 ∂(γ.prod γ) := by
    simpa using (integral_const_mul
      (r := Real.sqrt (1 - ρ ^ 2)) (f := fun z : ℝ × ℝ => z.1 * z.2) (μ := γ.prod γ))
  rw [hI1, hI2]
  have h_sq : ∫ (z : ℝ × ℝ), z.1^2 ∂(γ.prod γ) = 1 := by
    have h_int : Integrable (fun z : ℝ × ℝ => z.1^2) (γ.prod γ) :=
      Integrable.comp_fst integrable_sq_gaussianReal γ
    rw [integral_prod _ h_int]
    exact integral_sq_fst_prod_gaussianReal
  rw [h_sq, gaussianReal_prod_cross_moment]
  ring

/-- `Cov(X, Y) = E[XY] - E[X]E[Y] = ρ` under `bivariateGaussian ρ`, for every real `ρ`. -/
theorem bivariateGaussian_covariance :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂(bivariateGaussian ρ) -
    (∫ p : ℝ × ℝ, p.1 ∂(bivariateGaussian ρ)) * (∫ p : ℝ × ℝ, p.2 ∂(bivariateGaussian ρ)) = ρ := by
  rw [bivariateGaussian_mean_fst, bivariateGaussian_mean_snd, mul_zero, sub_zero]
  exact bivariateGaussian_cross_moment ρ

/-- `Var(X) = E[X²] - E[X]² = 1` under `bivariateGaussian ρ`, for every `ρ`. -/
theorem bivariateGaussian_variance_fst :
    ∫ p : ℝ × ℝ, p.1^2 ∂(bivariateGaussian ρ) -
    (∫ p : ℝ × ℝ, p.1 ∂(bivariateGaussian ρ))^2 = 1 := by
  rw [bivariateGaussian_mean_fst, sq, mul_zero, sub_zero]
  exact bivariateGaussian_sq_fst ρ

/-- For every real `ρ`, `E[Y²] = ρ² + √(1-ρ²)²` under `bivariateGaussian ρ`.

For `|ρ| > 1` the square root vanishes, so this is `ρ²` rather than one. -/
lemma bivariateGaussian_sq_snd_raw :
    ∫ p : ℝ × ℝ, p.2^2 ∂(bivariateGaussian ρ) =
      ρ^2 + (Real.sqrt (1 - ρ^2))^2 := by
  let γ := gaussianReal (0 : ℝ) 1
  let σ := Real.sqrt (1 - ρ^2)
  unfold bivariateGaussian
  rw [integral_map (gaussianCoupling ρ).measurable.aemeasurable
      (measurable_snd.pow_const 2).aestronglyMeasurable]
  simp only [gaussianCoupling_apply]
  -- Y = ρX + σZ, so Y² = ρ²X² + 2ρσXZ + σ²Z²
  have h_expand : (fun z : ℝ × ℝ => (ρ * z.1 + σ * z.2)^2) =
      fun z => ρ^2 * z.1^2 + 2 * ρ * σ * (z.1 * z.2) + σ^2 * z.2^2 := by
    ext z; ring
  rw [h_expand]
  -- Integrability
  have h_int1 : Integrable (fun z : ℝ × ℝ => ρ^2 * z.1^2) (γ.prod γ) :=
    (Integrable.comp_fst integrable_sq_gaussianReal γ).const_mul _
  have h_int2 : Integrable (fun z : ℝ × ℝ => 2 * ρ * σ * (z.1 * z.2)) (γ.prod γ) :=
    (Integrable.mul_prod integrable_id_gaussianReal integrable_id_gaussianReal).const_mul _
  have h_int3 : Integrable (fun z : ℝ × ℝ => σ^2 * z.2^2) (γ.prod γ) :=
    (Integrable.comp_snd integrable_sq_gaussianReal γ).const_mul _
  -- Compute each base integral
  have h_sq_fst : ∫ (z : ℝ × ℝ), z.1^2 ∂(γ.prod γ) = 1 := by
    have h_int : Integrable (fun z : ℝ × ℝ => z.1^2) (γ.prod γ) :=
      Integrable.comp_fst integrable_sq_gaussianReal γ
    rw [integral_prod _ h_int]
    exact integral_sq_fst_prod_gaussianReal
  have h_sq_snd : ∫ (z : ℝ × ℝ), z.2^2 ∂(γ.prod γ) = 1 := by
    have h_int : Integrable (fun z : ℝ × ℝ => z.2^2) (γ.prod γ) :=
      Integrable.comp_snd integrable_sq_gaussianReal γ
    rw [integral_prod_symm _ h_int]
    -- ∫ y, ∫ x, y² ∂γ ∂γ = ∫ y, y² ∂γ = 1
    have h_inner : ∀ y : ℝ, ∫ _ : ℝ, y^2 ∂γ = y^2 := fun y => integral_const_gaussianReal (y^2)
    simp only [h_inner]
    exact gaussianReal_sq
  have h_cross : ∫ (z : ℝ × ℝ), z.1 * z.2 ∂(γ.prod γ) = 0 := gaussianReal_prod_cross_moment
  -- Compute individual integrals
  have h1 : ∫ (z : ℝ × ℝ), ρ^2 * z.1^2 ∂(γ.prod γ) = ρ^2 := by
    have hI :
        ∫ z : ℝ × ℝ, ρ ^ 2 * z.1 ^ 2 ∂(γ.prod γ) =
          ρ ^ 2 * ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(γ.prod γ) := by
      simpa using (integral_const_mul (r := ρ ^ 2) (f := fun z : ℝ × ℝ => z.1 ^ 2) (μ := γ.prod γ))
    rw [hI, h_sq_fst, mul_one]
  have h2 : ∫ (z : ℝ × ℝ), 2 * ρ * σ * (z.1 * z.2) ∂(γ.prod γ) = 0 := by
    have hI :
        ∫ z : ℝ × ℝ, (2 * ρ * σ) * (z.1 * z.2) ∂(γ.prod γ) =
          (2 * ρ * σ) * ∫ z : ℝ × ℝ, z.1 * z.2 ∂(γ.prod γ) := by
      simpa [mul_assoc] using (integral_const_mul
        (r := 2 * ρ * σ) (f := fun z : ℝ × ℝ => z.1 * z.2) (μ := γ.prod γ))
    rw [hI, h_cross, mul_zero]
  have h3 : ∫ (z : ℝ × ℝ), σ^2 * z.2^2 ∂(γ.prod γ) = σ^2 := by
    have hI :
        ∫ z : ℝ × ℝ, σ ^ 2 * z.2 ^ 2 ∂(γ.prod γ) =
          σ ^ 2 * ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(γ.prod γ) := by
      simpa using (integral_const_mul (r := σ ^ 2) (f := fun z : ℝ × ℝ => z.2 ^ 2) (μ := γ.prod γ))
    rw [hI, h_sq_snd, mul_one]
  -- Sum up using linearity
  calc ∫ (z : ℝ × ℝ), ρ^2 * z.1^2 + 2 * ρ * σ * (z.1 * z.2) + σ^2 * z.2^2 ∂(γ.prod γ)
    _ = (∫ (z : ℝ × ℝ), ρ^2 * z.1^2 + 2 * ρ * σ * (z.1 * z.2) ∂(γ.prod γ)) +
        (∫ (z : ℝ × ℝ), σ^2 * z.2^2 ∂(γ.prod γ)) := integral_add (h_int1.add h_int2) h_int3
    _ = ((∫ (z : ℝ × ℝ), ρ^2 * z.1^2 ∂(γ.prod γ)) + (∫ (z : ℝ × ℝ), 2 * ρ * σ * (z.1 * z.2) ∂(γ.prod γ))) +
        (∫ (z : ℝ × ℝ), σ^2 * z.2^2 ∂(γ.prod γ)) := by rw [integral_add h_int1 h_int2]
    _ = (ρ^2 + 0) + σ^2 := by rw [h1, h2, h3]
    _ = ρ^2 + σ^2 := by ring
    _ = ρ^2 + (Real.sqrt (1 - ρ^2))^2 := rfl

/-- For `|ρ| ≤ 1`, `E[Y²] = 1` under `bivariateGaussian ρ`. -/
lemma bivariateGaussian_sq_snd (hρ : |ρ| ≤ 1) :
    ∫ p : ℝ × ℝ, p.2^2 ∂(bivariateGaussian ρ) = 1 := by
  rw [bivariateGaussian_sq_snd_raw]
  have hρ_sq : ρ^2 ≤ 1 := (sq_le_one_iff_abs_le_one ρ).mpr hρ
  have h_sqrt_sq : (Real.sqrt (1 - ρ^2))^2 = 1 - ρ^2 :=
    Real.sq_sqrt (by linarith)
  rw [h_sqrt_sq]
  ring

/-- For `|ρ| ≤ 1`, `Var(Y) = E[Y²] - E[Y]² = 1` under `bivariateGaussian ρ`. -/
theorem bivariateGaussian_variance_snd (hρ : |ρ| ≤ 1) :
    ∫ p : ℝ × ℝ, p.2^2 ∂(bivariateGaussian ρ) -
    (∫ p : ℝ × ℝ, p.2 ∂(bivariateGaussian ρ))^2 = 1 := by
  rw [bivariateGaussian_mean_snd, sq, mul_zero, sub_zero]
  exact bivariateGaussian_sq_snd ρ hρ

end BivariateGaussianMoments

end Gaussian
