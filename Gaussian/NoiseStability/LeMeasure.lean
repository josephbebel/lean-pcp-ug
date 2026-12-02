import Gaussian.NoiseStability.Basic
import Gaussian.NoiseStability.SetOne
import Gaussian.NoiseStability.BorellDefs
import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PartialDerivatives
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.Density.AsymptoticDecay
import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Plackett.Coupling
import Gaussian.Bivariate.Density.HasPDF
import Gaussian.Bivariate.Plackett.CDFIntegral
import Gaussian.Bivariate.Density.DerivativeIntegrand
import Gaussian.Bivariate.Density.IntegrabilityOnIic
import Gaussian.Bivariate.Plackett.FTC
import Gaussian.Bivariate.Density.DifferentiabilityRho
import Gaussian.Bivariate.Density.Schwarz
import Gaussian.Bivariate.Plackett.CornerValue
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Plackett.XDerivIntegral
import Gaussian.Bivariate.Plackett.MixedPartialBound
import Gaussian.Bivariate.Plackett.InnerIntegralDeriv
import Gaussian.Bivariate.Density.XDerivativeBounds
import Gaussian.Bivariate.Plackett.OuterIntegralHelpers
import Gaussian.Bivariate.Plackett.OuterIntegralDeriv
import Gaussian.Bivariate.Plackett.Formula
import Gaussian.Bivariate.GCI.PlackettGap
import Gaussian.Bivariate.Marginal

/-!
# Set noise stability is at most the measure

`Stab_ρ(A) ≤ γⁿ(A)` for every measurable set `A` and correlation `ρ`.
-/

namespace Gaussian
open Gaussian Classical

/-- Set noise stability is at most the Gaussian measure: for every measurable `A ⊆ ℝⁿ` and every
`ρ`, `E[1_A(X) 1_A(Y)] ≤ E[1_A(X)] = γⁿ(A)`.

The proof uses `1_A(X) 1_A(Y) ≤ 1_A(X)` pointwise, monotonicity of the integral, and the fact
that the first marginal of the correlated pair is the standard Gaussian. -/
lemma gaussianNoiseStabilitySet_le_measure {n : ℕ} (A : Set (Fin n → ℝ)) (ρ : ℝ)
    (hA : MeasurableSet A) :
    gaussianNoiseStabilitySet A ρ ≤ gaussianMeasure A := by
  unfold gaussianNoiseStabilitySet gaussianNoiseStabilitySet' gaussianNoiseStability
  unfold gaussianMeasure gaussianMeasure'
  simp only [setIndicator']

  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)

  -- Projection map: extract first coordinates
  let projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1

  let fst_indicator : (Fin n → ℝ × ℝ) → ℝ := fun xy => if projFst xy ∈ A then 1 else 0
  let product_indicator : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    (if projFst xy ∈ A then 1 else 0) * (if (fun i => (xy i).2) ∈ A then 1 else 0)

  -- Key bound: product_indicator ≤ fst_indicator pointwise
  have h_pointwise : ∀ xy, product_indicator xy ≤ fst_indicator xy := by
    intro xy
    simp only [product_indicator, fst_indicator]
    split_ifs with h1 h2
    · simp
    · simp
    · simp
    · simp

  -- First marginal of bivariate Gaussian is standard Gaussian
  have h_fst_marginal : (bivariateGaussian ρ).map Prod.fst = γ := bivariateGaussian_fst_marginal ρ

  -- The projection is measurable (pointwise fst on each coordinate)
  have h_proj_meas : Measurable projFst := by
    simp only [projFst]
    exact Measurable.of_eval (fun i => measurable_pi_apply i |>.fst)

  -- The projected measure equals γn
  have h_fst_map : μn.map projFst = γn := by
    simp only [μn, γn, projFst]
    have h_ae : ∀ i : Fin n, AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) (bivariateGaussian ρ) :=
      fun _ => measurable_fst.aemeasurable
    rw [MeasureTheory.Measure.pi_map_pi h_ae]
    congr 1
    funext i
    exact h_fst_marginal

  -- The preimage of A under projFst is measurable
  have h_preimage_meas : MeasurableSet (projFst ⁻¹' A) := h_proj_meas hA

  -- The expectation of fst_indicator under μn equals γn(A)
  have h_marginal_integral : ∫ xy, fst_indicator xy ∂μn = (γn A).toReal := by
    simp only [fst_indicator]
    -- Change variables: ∫ (f ∘ projFst) dμn = ∫ f d(μn.map projFst) = ∫ f dγn
    let f : (Fin n → ℝ) → ℝ := fun x => if x ∈ A then (1:ℝ) else 0
    have h_indicator_meas : MeasureTheory.AEStronglyMeasurable f (μn.map projFst) := by
      rw [h_fst_map]
      exact (measurable_const.indicator hA).aestronglyMeasurable
    calc ∫ xy, (if projFst xy ∈ A then (1:ℝ) else 0) ∂μn
        = ∫ xy, f (projFst xy) ∂μn := rfl
      _ = ∫ x, f x ∂(μn.map projFst) :=
          (MeasureTheory.integral_map h_proj_meas.aemeasurable h_indicator_meas).symm
      _ = ∫ x, f x ∂γn := by rw [h_fst_map]
      _ = (γn A).toReal := MeasureTheory.integral_indicator_one hA

  -- Prove integrability of fst_indicator (bounded indicator on probability measure)
  have h_fst_integrable : MeasureTheory.Integrable fst_indicator μn := by
    simp only [fst_indicator]
    have h_const_int : MeasureTheory.Integrable (fun _ : Fin n → ℝ × ℝ => (1:ℝ)) μn :=
      MeasureTheory.integrable_const 1
    have : MeasureTheory.Integrable (Set.indicator (projFst ⁻¹' A) (fun _ => (1:ℝ))) μn :=
      h_const_int.indicator h_preimage_meas
    convert this using 1
    funext xy
    by_cases hxy : projFst xy ∈ A
    · simp [Set.indicator, hxy]
    · simp [Set.indicator, hxy]

  -- Apply monotonicity of integration
  calc ∫ xy, product_indicator xy ∂μn
      ≤ ∫ xy, fst_indicator xy ∂μn := by
          apply MeasureTheory.integral_mono_of_nonneg
          · apply MeasureTheory.ae_of_all; intro xy; simp only [product_indicator]; split_ifs <;> simp
          · exact h_fst_integrable
          · apply MeasureTheory.ae_of_all; exact h_pointwise
    _ = (γn A).toReal := h_marginal_integral
end Gaussian
