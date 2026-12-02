import Gaussian.Bivariate.LogConcavity
import Gaussian.Bivariate.BoundaryNull
import Gaussian.Bivariate.ConditionalCDF
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-!
# Bivariate Gaussian integrals for the correlation inequality

The partial integral `∫ y in Iic b, bivariateGaussianPDF ρ x y = φ(x) · Φ((b - ρx)/√(1-ρ²))`
and the quadratic-form identities behind the characteristic functions of the Gaussian coupling
and its swap.
-/



/-- For `|ρ| < 1`, integrating the bivariate Gaussian density over `y ≤ b` gives the marginal
density times the conditional CDF:
  `∫ y in Iic b, bivariateGaussianPDF ρ x y = stdNormalPDF x · conditionalCDF_bivariate ρ b x`,
where `conditionalCDF_bivariate ρ b x = Φ((b - ρx)/√(1-ρ²))`. It is used to differentiate the
joint CDF in its upper limits.

Proof: completing the square, `f(x,y) = φ(x) · g(y)` with `g` the density of
`N(ρx, 1-ρ²)`; the integral of `g` over `Iic b` is the CDF of `N(ρx, 1-ρ²)` at `b`, which is
`Φ((b-ρx)/√(1-ρ²))` by an affine change of variables. -/
lemma setIntegral_Iic_bivariateGaussianPDF_eq {ρ : ℝ} (hρ : |ρ| < 1) (x b : ℝ) :
    ∫ y in Set.Iic b, bivariateGaussianPDF ρ x y =
    stdNormalPDF x * conditionalCDF_bivariate ρ b x := by
  have hv_pos : 0 < 1 - ρ^2 := by
    have h := abs_lt.mp hρ
    nlinarith [sq_nonneg ρ]
  have hσ_pos : 0 < Real.sqrt (1 - ρ^2) := Real.sqrt_pos_of_pos hv_pos
  set σ := Real.sqrt (1 - ρ^2)
  set μ := ρ * x
  -- v = 1 - ρ², the conditional variance
  set v : NNReal := ⟨1 - ρ^2, hv_pos.le⟩
  have hv_ne : v ≠ 0 := by
    simp only [v]
    intro h
    have := NNReal.coe_eq_zero.mpr h
    exact hv_pos.ne' this
  have hv_coe : (v : ℝ) = 1 - ρ^2 := rfl
  have h_σsq_eq_v : σ^2 = (v : ℝ) := by
    simp only [σ]
    exact Real.sq_sqrt hv_pos.le
  have h_σ_ne : σ ≠ 0 := hσ_pos.ne'

  unfold conditionalCDF_bivariate

  -- Step 1: f(x, y) = stdNormalPDF x * (density of N(ρx, 1-ρ²) at y)
  have h_factor_pdf : ∀ y, bivariateGaussianPDF ρ x y =
      stdNormalPDF x * (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(y - μ)^2 / (2 * v)) := by
    intro y
    unfold bivariateGaussianPDF stdNormalPDF
    -- Complete the square
    have h_complete : x^2 - 2*ρ*x*y + y^2 = (y - ρ*x)^2 + (1 - ρ^2)*x^2 := by ring
    rw [h_complete]
    -- Factor the exponential
    have h_exp_split : Real.exp (-((y - ρ*x)^2 + (1 - ρ^2)*x^2) / (2 * (1 - ρ^2))) =
        Real.exp (-x^2/2) * Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [h_exp_split]
    -- Factor the normalization constant: (2πσ)⁻¹ = (√(2π))⁻¹ × (√(2πv))⁻¹
    have h_sqrt_2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos_of_pos (by positivity)
    have h_sqrt_2pi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      rw [Real.sqrt_mul_self (by positivity : 0 ≤ 2 * Real.pi)]
    have h_sqrt_2piv : Real.sqrt (2 * Real.pi * (1 - ρ^2)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ^2) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    have h_norm : (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (1 - ρ^2)))⁻¹ := by
      rw [h_sqrt_2piv]
      have h_ne1 : Real.sqrt (2 * Real.pi) ≠ 0 := h_sqrt_2pi_pos.ne'
      have h_ne2 : Real.sqrt (1 - ρ^2) ≠ 0 := hσ_pos.ne'
      have h_rhs : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ^2))⁻¹ =
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ^2))⁻¹ := by
        rw [mul_inv, mul_inv]
        ring
      rw [h_rhs, h_sqrt_2pi_sq]
    simp only [hv_coe]
    rw [h_norm]
    ring

  -- Step 2: the integral of the N(ρx, 1-ρ²) density over Iic b is Φ((b - ρx)/σ)
  have h_integrate_cond : ∫ y in Set.Iic b, (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(y - μ)^2 / (2 * v)) = stdNormalCDF ((b - μ) / σ) := by
    -- The integral equals the CDF of gaussianReal μ v at b
    have h_pdf_eq : ∀ y, ProbabilityTheory.gaussianPDFReal μ v y =
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - μ)^2 / (2 * v)) := by
      intro y
      unfold ProbabilityTheory.gaussianPDFReal
      simp only [hv_coe]

    -- The measure of Iic b under N(μ, v) equals the integral of the PDF
    have h_measure_eq : (ProbabilityTheory.gaussianReal μ v).real (Set.Iic b) =
        ∫ y in Set.Iic b, ProbabilityTheory.gaussianPDFReal μ v y := by
      rw [MeasureTheory.Measure.real_def]
      have h_apply := ProbabilityTheory.gaussianReal_apply_eq_integral μ hv_ne (Set.Iic b)
      rw [h_apply, ENNReal.toReal_ofReal]
      exact MeasureTheory.integral_nonneg (fun _ => ProbabilityTheory.gaussianPDFReal_nonneg μ v _)

    have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal μ v) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ v
    have h_cdf_eq_real : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) b =
        (ProbabilityTheory.gaussianReal μ v).real (Set.Iic b) := by
      rw [ProbabilityTheory.cdf_eq_real]

    -- CDF_{N(μ,v)}(b) = Φ((b-μ)/σ) using affine transformation
    have h_σ_eq : σ = Real.sqrt v := by
      change Real.sqrt (1 - ρ ^ 2) = Real.sqrt ↑v
      rw [hv_coe]

    -- (gaussianReal μ v).map (· - μ) = gaussianReal 0 v
    have h_map_sub : (ProbabilityTheory.gaussianReal μ v).map (· - μ) =
        ProbabilityTheory.gaussianReal 0 v := by
      rw [ProbabilityTheory.gaussianReal_map_sub_const μ]
      simp only [sub_self]

    have h_scale_var : (Real.toNNReal ((1/σ)^2)) * v = 1 := by
      have h_sq_nonneg : 0 ≤ (1/σ)^2 := sq_nonneg _
      ext
      simp only [NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ h_sq_nonneg]
      rw [h_σ_eq]
      have hv_coe' : (v : ℝ) = 1 - ρ^2 := hv_coe
      rw [hv_coe']
      have h_sqrt_sq : Real.sqrt (1 - ρ^2) ^ 2 = 1 - ρ^2 := Real.sq_sqrt hv_pos.le
      have h_sqrt_mul : Real.sqrt (1 - ρ^2) * Real.sqrt (1 - ρ^2) = 1 - ρ^2 := by
        rw [← sq]; exact h_sqrt_sq
      calc (1 / Real.sqrt (1 - ρ^2)) ^ 2 * (1 - ρ^2)
          = (1 / (Real.sqrt (1 - ρ^2) * Real.sqrt (1 - ρ^2))) * (1 - ρ^2) := by ring
        _ = (1 / (1 - ρ^2)) * (1 - ρ^2) := by rw [h_sqrt_mul]
        _ = 1 := by field_simp

    have h_scale_var' : ⟨(1/σ)^2, sq_nonneg _⟩ * v = (1 : NNReal) := by
      ext
      simp only [NNReal.coe_one]
      rw [h_σ_eq, hv_coe]
      have h_sqrt_sq : Real.sqrt (1 - ρ^2) ^ 2 = 1 - ρ^2 := Real.sq_sqrt hv_pos.le
      have h_sqrt_mul : Real.sqrt (1 - ρ^2) * Real.sqrt (1 - ρ^2) = 1 - ρ^2 := by
        rw [← sq]; exact h_sqrt_sq
      calc (1 / Real.sqrt (1 - ρ^2)) ^ 2 * (1 - ρ^2)
          = (1 / (Real.sqrt (1 - ρ^2) * Real.sqrt (1 - ρ^2))) * (1 - ρ^2) := by ring
        _ = (1 / (1 - ρ^2)) * (1 - ρ^2) := by rw [h_sqrt_mul]
        _ = 1 := by field_simp

    have h_map_scale : (ProbabilityTheory.gaussianReal 0 v).map ((1/σ) * ·) =
        ProbabilityTheory.gaussianReal 0 1 := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul (1/σ)]
      simp only [mul_zero]
      congr 1

    have h_map_composed : (ProbabilityTheory.gaussianReal μ v).map (fun x => (x - μ) / σ) =
        ProbabilityTheory.gaussianReal 0 1 := by
      have h_eq_comp : (fun x => (x - μ) / σ) = (fun y => (1/σ) * y) ∘ (fun x => x - μ) := by
        ext x; simp [div_eq_mul_inv, mul_comm]
      rw [h_eq_comp]
      have h_meas_sub : Measurable (fun x => x - μ) := measurable_sub_const _
      have h_meas_mul : Measurable (fun y => (1/σ) * y) := measurable_const_mul _
      rw [← MeasureTheory.Measure.map_map h_meas_mul h_meas_sub]
      rw [h_map_sub, h_map_scale]

    have h_preimage : (fun x => (x - μ) / σ) ⁻¹' (Set.Iic ((b - μ) / σ)) = Set.Iic b := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [div_le_div_iff_of_pos_right hσ_pos]
      constructor <;> intro h <;> linarith

    have h_cdf_transform : (ProbabilityTheory.gaussianReal μ v) (Set.Iic b) =
        (ProbabilityTheory.gaussianReal 0 1) (Set.Iic ((b - μ) / σ)) := by
      calc (ProbabilityTheory.gaussianReal μ v) (Set.Iic b)
          = (ProbabilityTheory.gaussianReal μ v)
              ((fun x => (x - μ) / σ) ⁻¹' (Set.Iic ((b - μ) / σ))) := by rw [h_preimage]
        _ = ((ProbabilityTheory.gaussianReal μ v).map (fun x => (x - μ) / σ))
              (Set.Iic ((b - μ) / σ)) := by
            rw [MeasureTheory.Measure.map_apply ((measurable_sub_const μ).div_const σ)
                measurableSet_Iic]
        _ = (ProbabilityTheory.gaussianReal 0 1) (Set.Iic ((b - μ) / σ)) := by
            rw [h_map_composed]

    -- Convert between the integral and measure forms
    have h_integral_to_pdf : ∫ y in Set.Iic b, (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(y - μ)^2 / (2 * v)) =
        ∫ y in Set.Iic b, ProbabilityTheory.gaussianPDFReal μ v y := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Iic
      intro y' _
      rw [h_pdf_eq y']

    -- The real-valued measure equals the CDF
    have h_real_eq_cdf : (ProbabilityTheory.gaussianReal μ v).real (Set.Iic b) =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) b := by
      rw [h_cdf_eq_real]

    -- stdNormalCDF = cdf (gaussianReal 0 1)
    have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
    have h_std_cdf_eq : stdNormalCDF ((b - μ) / σ) =
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic ((b - μ) / σ)) := by
      unfold stdNormalCDF
      rw [ProbabilityTheory.cdf_eq_real]
    have h_transform_real : (ProbabilityTheory.gaussianReal μ v).real (Set.Iic b) =
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic ((b - μ) / σ)) := by
      simp only [MeasureTheory.Measure.real_def]
      congr 1
    calc ∫ y in Set.Iic b, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - μ)^2 / (2 * v))
        = ∫ y in Set.Iic b, ProbabilityTheory.gaussianPDFReal μ v y := h_integral_to_pdf
      _ = (ProbabilityTheory.gaussianReal μ v).real (Set.Iic b) := by rw [← h_measure_eq]
      _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic ((b - μ) / σ)) := h_transform_real
      _ = stdNormalCDF ((b - μ) / σ) := h_std_cdf_eq.symm

  -- Step 3: combine
  calc ∫ y in Set.Iic b, bivariateGaussianPDF ρ x y
      = ∫ y in Set.Iic b, stdNormalPDF x * (Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(y - μ)^2 / (2 * v)) := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Iic
        intro y _; exact h_factor_pdf y
    _ = stdNormalPDF x * ∫ y in Set.Iic b, (Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(y - μ)^2 / (2 * v)) := by
        have h_pull : ∀ y, stdNormalPDF x * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
            Real.exp (-(y - μ)^2 / (2 * v))) =
            stdNormalPDF x * (Real.sqrt (2 * Real.pi * v))⁻¹ *
            Real.exp (-(y - μ)^2 / (2 * v)) := by intro y; ring
        simp_rw [← h_pull]
        change
          ∫ y, stdNormalPDF x * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * v)))
            ∂(MeasureTheory.volume.restrict (Set.Iic b))
            =
          stdNormalPDF x *
            ∫ y, ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * v)))
              ∂(MeasureTheory.volume.restrict (Set.Iic b))
        simpa using
          (MeasureTheory.integral_const_mul (μ := MeasureTheory.volume.restrict (Set.Iic b))
            (r := stdNormalPDF x)
            (f := fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * v))))
    _ = stdNormalPDF x * stdNormalCDF ((b - μ) / σ) := by rw [h_integrate_cond]
    _ = stdNormalPDF x * stdNormalCDF ((b - ρ * x) / Real.sqrt (1 - ρ^2)) := rfl

/-- `(L₁ + ρL₂)² + (1-ρ²)L₂² = L₁² + 2ρL₁L₂ + L₂²`: the quadratic form in the characteristic
function of the Gaussian coupling. -/
lemma quadratic_form_coupling (L₁ L₂ ρ : ℝ) :
    (L₁ + ρ*L₂)^2 + (1-ρ^2)*L₂^2 = L₁^2 + 2*ρ*L₁*L₂ + L₂^2 := by
  ring

/-- `(ρL₁ + L₂)² + (1-ρ²)L₁² = L₁² + 2ρL₁L₂ + L₂²`: the same quadratic form for the swapped
coupling. -/
lemma quadratic_form_swap_coupling (L₁ L₂ ρ : ℝ) :
    (ρ*L₁ + L₂)^2 + (1-ρ^2)*L₁^2 = L₁^2 + 2*ρ*L₁*L₂ + L₂^2 := by
  ring






end Gaussian
