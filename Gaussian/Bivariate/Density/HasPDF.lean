import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Basic
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.Density.PDF
import Gaussian.Bivariate.Plackett.Coupling
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# The density of the bivariate Gaussian

For `|ρ| < 1`, the bivariate Gaussian measure has density `bivariateGaussianPDF ρ` with respect
to Lebesgue measure on `ℝ²` (`bivariateGaussian_withDensity`).

The ingredients are:
1. the change of variables formula for the Gaussian coupling map;
2. the Jacobian determinant of the inverse coupling.
-/

/-! ### Measurability -/

/-- The bivariate Gaussian PDF is measurable. -/
lemma measurable_bivariateGaussianPDF (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ => bivariateGaussianPDF ρ p.1 p.2) := by
  unfold bivariateGaussianPDF
  apply Measurable.mul
  · exact measurable_const
  · apply Measurable.exp
    apply Measurable.div_const
    apply Measurable.neg
    apply Measurable.add
    · apply Measurable.sub
      · exact (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).pow_const (2 : ℕ)
      · exact ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).const_mul
          (2 * ρ)).mul measurable_snd
    · exact (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).pow_const (2 : ℕ)

/-! ### The density -/

/-- For `|ρ| < 1`, the bivariate Gaussian has density `bivariateGaussianPDF ρ` with respect to
Lebesgue measure on `ℝ²`.

Proof outline. `bivariateGaussian ρ` is the pushforward of the product of two standard Gaussians
by `gaussianCoupling ρ`, and
1. `gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1)` (mathlib);
2. `(μ.withDensity f).prod (ν.withDensity g) = (μ.prod ν).withDensity (f ⊗ g)`;
3. the pushforward of a density under the linear coupling, whose determinant is `√(1-ρ²)`, has
   density `productGaussianPDF (gaussianCouplingInv ρ p) / √(1-ρ²)`, which is
   `bivariateGaussianPDF ρ p`. -/
lemma bivariateGaussian_withDensity (ρ : ℝ) (hρ : |ρ| < 1) :
    bivariateGaussian ρ = (MeasureTheory.Measure.prod MeasureTheory.volume MeasureTheory.volume).withDensity
      (fun p => ENNReal.ofReal (bivariateGaussianPDF ρ p.1 p.2)) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ^2) := sigma_pos_of_abs_lt_one ρ hρ
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := sigma_ne_zero_of_abs_lt_one ρ hρ

  -- Step 1: gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1)
  have h_gauss_wd : ProbabilityTheory.gaussianReal 0 1 =
      MeasureTheory.volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) :=
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero)

  -- Step 2: Product measure has product density
  have h_prod_wd : (MeasureTheory.volume.withDensity (ProbabilityTheory.gaussianPDF 0 1)).prod
      (MeasureTheory.volume.withDensity (ProbabilityTheory.gaussianPDF 0 1)) =
      (MeasureTheory.volume.prod MeasureTheory.volume).withDensity
        (fun z => ProbabilityTheory.gaussianPDF 0 1 z.1 * ProbabilityTheory.gaussianPDF 0 1 z.2) :=
    MeasureTheory.prod_withDensity (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (ProbabilityTheory.measurable_gaussianPDF 0 1)

  -- Combine: (gaussianReal 0 1).prod (gaussianReal 0 1) has product PDF density
  have h_gauss_prod : (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) =
      (MeasureTheory.volume.prod MeasureTheory.volume).withDensity
        (fun z => ProbabilityTheory.gaussianPDF 0 1 z.1 * ProbabilityTheory.gaussianPDF 0 1 z.2) := by
    rw [h_gauss_wd, h_prod_wd]

  unfold bivariateGaussian
  rw [h_gauss_prod]

  have h_meas_coupling : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable

  -- `PDF(ρ, p) = productGaussianPDF (gaussianCouplingInv ρ p) / √(1-ρ²)`
  have h_density_eq : ∀ p : ℝ × ℝ,
      bivariateGaussianPDF ρ p.1 p.2 =
      productGaussianPDF (gaussianCouplingInv ρ hρ p) / Real.sqrt (1 - ρ^2) :=
    fun p => bivariateGaussianPDF_eq_transform ρ p.1 p.2 hρ

  apply MeasureTheory.Measure.ext
  intro s hs
  rw [MeasureTheory.Measure.map_apply h_meas_coupling hs]

  have h_preimage_eq : gaussianCoupling ρ ⁻¹' s = gaussianCouplingInv ρ hρ '' s :=
    gaussianCoupling_preimage_eq_inv_image ρ hρ s
  rw [h_preimage_eq]

  have h_meas_inv : Measurable (gaussianCouplingInv ρ hρ) :=
    (gaussianCouplingInv ρ hρ).measurable

  have h_image_meas : MeasurableSet (gaussianCouplingInv ρ hρ '' s) := by
    rw [← h_preimage_eq]; exact h_meas_coupling hs

  rw [MeasureTheory.withDensity_apply _ h_image_meas]
  rw [MeasureTheory.withDensity_apply _ hs]

  let σ := Real.sqrt (1 - ρ^2)
  let invDeriv := gaussianCouplingInv ρ hρ

  have h_inj : Set.InjOn (gaussianCouplingInv ρ hρ) s :=
    (gaussianCouplingInv_injective ρ hρ).injOn

  have h_deriv : ∀ y ∈ s, HasFDerivWithinAt (gaussianCouplingInv ρ hρ) invDeriv s y :=
    fun y _ => (gaussianCouplingInv_hasFDerivAt ρ hρ y).hasFDerivWithinAt

  have h_det : invDeriv.det = σ⁻¹ := gaussianCouplingInv_det ρ hρ

  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := MeasureTheory.volume.prod MeasureTheory.volume)
      hs (fun y hy => h_deriv y hy) h_inj]

  have h_abs_det : |invDeriv.det| = σ⁻¹ := by
    rw [h_det, abs_of_pos (by positivity : 0 < σ⁻¹)]

  apply MeasureTheory.setLIntegral_congr_fun hs
  intro y _
  simp only [h_abs_det]

  have h_pdf_convert : ProbabilityTheory.gaussianPDF 0 1 (gaussianCouplingInv ρ hρ y).1 *
      ProbabilityTheory.gaussianPDF 0 1 (gaussianCouplingInv ρ hρ y).2 =
      ENNReal.ofReal (productGaussianPDF (gaussianCouplingInv ρ hρ y)) := by
    rw [productGaussianPDF_eq_mul]
    simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal,
      NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity)]

  rw [h_pdf_convert, h_density_eq]
  rw [ENNReal.ofReal_div_of_pos hσ_pos]
  simp only [σ]
  rw [ENNReal.ofReal_inv_of_pos hσ_pos]
  rw [ENNReal.div_eq_inv_mul, mul_comm]

end Gaussian
