import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Linear functionals of the standard Gaussian

The linear functional `x ↦ ∑ i, v i * x i` on `Fin n → ℝ` and the fact that, for `∑ vᵢ² = 1`,
its pushforward of the standard Gaussian is `N(0,1)` (`gaussianPi_map_linearFunctional`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-- The linear functional `x ↦ ∑ i, v i * x i` on `Fin n → ℝ`. -/
def linearFunctional (v : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, v i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    congr 1
    ext i
    ring

/-- The linear functional is measurable (as a finite sum of measurable functions). -/
lemma linearFunctional_measurable (v : Fin n → ℝ) : Measurable (linearFunctional v) := by
  unfold linearFunctional
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (measurable_pi_apply i)

/-- For the standard Gaussian on `Fin n → ℝ`, the pushforward under `⟨v, ·⟩` with ∑vᵢ² = 1 is
N(0,1).

This is because `∑ vᵢ Xᵢ` for independent `Xᵢ ~ N(0,1)` is `N(0, ∑ vᵢ²) = N(0, 1)`. -/
lemma gaussianPi_map_linearFunctional {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    MeasureTheory.Measure.map (linearFunctional v) μn = ProbabilityTheory.gaussianReal 0 1 := by
  intro μn
  -- Use characteristic function approach: two measures are equal if their charFuns agree.
  apply MeasureTheory.Measure.ext_of_charFun
  ext t
  -- Both sides are real Gaussians, use charFun_apply_real: charFun μ t = ∫ x, exp (t * x * I) ∂μ
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real]
  -- Compute LHS via integral_map
  have h_meas : Measurable (linearFunctional v) := linearFunctional_measurable v
  rw [MeasureTheory.integral_map h_meas.aemeasurable (by fun_prop)]
  -- The exponential of the sum is the product of the exponentials.
  have h_integrand_eq : ∀ x : Fin n → ℝ,
      Complex.exp (↑t * ↑(linearFunctional v x) * Complex.I) =
      ∏ i : Fin n, Complex.exp (↑(v i) * ↑(x i) * ↑t * Complex.I) := by
    intro x
    simp only [linearFunctional, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Complex.ofReal_sum]
    have h_mul : (↑t : ℂ) * (∑ i, ↑(v i * x i)) * Complex.I =
        ∑ i, ↑(v i) * ↑(x i) * ↑t * Complex.I := by
      simp only [Complex.ofReal_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      congr 1; ext i; ring
    rw [h_mul, Complex.exp_sum]
  simp_rw [h_integrand_eq]
  -- Now apply Fubini: ∫ ∏ᵢ f_i(x_i) dμ = ∏ᵢ ∫ f_i dμᵢ
  have h_fubini := @MeasureTheory.integral_fintype_prod_eq_prod ℂ (Fin n) _ _
    (fun _ => ℝ) (fun i (y : ℝ) => Complex.exp (↑(v i) * ↑y * ↑t * Complex.I))
    (fun _ => inferInstance) (fun _ => ProbabilityTheory.gaussianReal 0 1) (fun _ => inferInstance)
  simp only [μn] at h_fubini ⊢
  have h_fubini' :
      (∫ x : Fin n → ℝ, ∏ i : Fin n, Complex.exp (↑(v i) * ↑(x i) * ↑t * Complex.I)
        ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
      ∏ i : Fin n, ∫ y : ℝ, Complex.exp (↑(v i) * ↑y * ↑t * Complex.I)
        ∂ProbabilityTheory.gaussianReal 0 1 := by
    simpa using h_fubini
  rw [h_fubini']
  -- Each factor: ∫ exp(vᵢ y t I) dN(0,1) = charFun(N(0,1))(vᵢ t) = exp(-(vᵢ t)²/2)
  have h_factor : ∀ i : Fin n, ∫ y, Complex.exp (↑(v i) * ↑y * ↑t * Complex.I)
      ∂(ProbabilityTheory.gaussianReal 0 1) = Complex.exp (-(↑(v i) * ↑t)^2 / 2) := by
    intro i
    have h_rw : ∀ y : ℝ, ↑(v i) * ↑y * ↑t * Complex.I = ↑(v i * t) * ↑y * Complex.I := by
      intro y; push_cast; ring
    simp_rw [h_rw]
    rw [← MeasureTheory.charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one]
    congr 1; push_cast; ring
  simp_rw [h_factor]
  -- Product of exponentials = exponential of sum
  rw [← Complex.exp_sum]
  -- ∑ᵢ -(vᵢ t)²/2 = -t²/2 when ∑ vᵢ² = 1
  have h_sum : ∑ i : Fin n, (-(↑(v i) * ↑t)^2 / 2 : ℂ) = -(↑t : ℂ)^2 / 2 := by
    -- First, factor out the division and negation
    have h1 : ∀ i : Fin n, (-(↑(v i) * ↑t : ℂ)^2 / 2 : ℂ) = -((↑(v i))^2 * (↑t)^2) / 2 := by
      intro i; ring
    simp_rw [h1]
    rw [← Finset.sum_div]
    congr 1
    -- First, rewrite to match the form where we can factor out -t^2
    have h_assoc : ∀ i : Fin n, -(↑(v i) ^ 2 * (↑t : ℂ) ^ 2) = -↑(v i) ^ 2 * ↑t ^ 2 := by
      intro i; ring
    simp_rw [h_assoc]
    have h2 : ∑ i : Fin n, (-↑(v i) ^ 2 * (↑t : ℂ) ^ 2) = -(↑t)^2 * ∑ i, (↑(v i) : ℂ)^2 := by
      rw [Finset.mul_sum]
      congr 1; ext i; ring
    rw [h2]
    have hv' : (∑ i : Fin n, (↑(v i) : ℂ)^2) = 1 := by
      have : ∑ i : Fin n, (↑(v i) : ℂ)^2 = ↑(∑ i, (v i)^2) := by push_cast; rfl
      rw [this, hv]; simp
    rw [hv', mul_one]
  rw [h_sum]
  -- RHS: ∫ exp(t x I) dN(0,1) = charFun(N(0,1))(t) = exp(-t²/2)
  rw [← MeasureTheory.charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one]
  congr 1; ring

end Gaussian
