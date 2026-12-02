import Invariance.Mossel.Borell.Corollary
import Invariance.Mossel.GaussianThreshold.Independent

/-!
# Independent endpoint for Mossel's Borell theorem

This file proves the `ρ = 0` endpoint of Theorem 5.1 of Mossel, *Gaussian bounds for noise
correlation of functions*. At zero correlation, the bivariate Gaussian product is an independent
product, so the product stability is exactly the product of the Gaussian means.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

/-- At zero correlation, Mossel's product stability factors into the product of Gaussian means. -/
theorem gaussianProductStability_zero_eq_mul_means
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    gaussianProductStability n 0 f g = gaussianMean n f * gaussianMean n g := by
  classical
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γn : Measure (Fin n → ℝ) := gaussianPi n
  let μpair : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => γ.prod γ)
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let H : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => f (fun i => (xy i).1) * g (fun i => (xy i).2)
  have hzero : Measure.pi (fun _ : Fin n => Gaussian.bivariateGaussian 0) = μpair := by
    simp [μpair, γ, Gaussian.bivariateGaussian_at_zero]
  have hE :
      MeasurePreserving E μpair (γn.prod γn) := by
    simpa [μpair, γn, γ] using
      MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ : Fin n => γ) (fun _ : Fin n => γ)
  have hmap :
      (∫ xy : Fin n → ℝ × ℝ, H xy ∂μpair)
        = ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), H (E.symm xy) ∂(γn.prod γn) := by
    have h := (integral_map_equiv (μ := μpair) E (fun xy => H (E.symm xy))).symm
    simpa [hE.map_eq] using h
  have hprod :
      (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), H (E.symm xy) ∂(γn.prod γn))
        = (∫ x : Fin n → ℝ, f x ∂γn) * ∫ y : Fin n → ℝ, g y ∂γn := by
    have hH :
        (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => H (E.symm xy)) =
          fun xy => f xy.1 * g xy.2 := by
      funext xy
      simp [H, E, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    simpa [hH] using
      (integral_prod_mul (μ := γn) (ν := γn) f g)
  calc
    gaussianProductStability n 0 f g
        = ∫ xy : Fin n → ℝ × ℝ, H xy ∂(Measure.pi (fun _ : Fin n => Gaussian.bivariateGaussian 0)) := by
            rfl
    _ = ∫ xy : Fin n → ℝ × ℝ, H xy ∂μpair := by rw [hzero]
    _ = (∫ x : Fin n → ℝ, f x ∂γn) * ∫ y : Fin n → ℝ, g y ∂γn := hmap.trans hprod
    _ = gaussianMean n f * gaussianMean n g := by
          simp [gaussianMean, γn, gaussianPi]

/--
Zero-correlation endpoint of Mossel's Theorem 5.1: for measurable `[0,1]`-valued `f`, `g` with
means `μ`, `ν`, the product stability at `ρ = 0` lies between `stabThrMin₂ 0 μ ν` and
`stabThrMax₂ 0 μ ν`.

The strict `0 < ρ < 1` case is `mossel_cor_bor`; at `ρ = 0` the product stability is `μ ν`
(`gaussianProductStability_zero_eq_mul_means`).
-/
theorem mossel_cor_bor_zero
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ 0 μ ν ≤ gaussianProductStability n 0 f g ∧
      gaussianProductStability n 0 f g ≤ stabThrMax₂ 0 μ ν := by
  have hμ_range : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [← hf_mean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) f hf_meas hf_range
  have hν_range : 0 ≤ ν ∧ ν ≤ 1 := by
    simpa [← hg_mean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) g hg_meas hg_range
  have hprod :
      gaussianProductStability n 0 f g = μ * ν := by
    rw [gaussianProductStability_zero_eq_mul_means n f g, hf_mean, hg_mean]
  have hmax : stabThrMax₂ 0 μ ν = μ * ν :=
    stabThrMax₂_zero hμ_range hν_range
  have hmin : stabThrMin₂ 0 μ ν = μ * ν :=
    stabThrMin₂_zero hμ_range hν_range
  constructor
  · rw [hmin, hprod]
  · rw [hmax, hprod]

end

end Invariance.Mossel
