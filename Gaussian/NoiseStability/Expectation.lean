import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Gaussian.Measure.Basic

/-!
# Correlated Gaussian expectations as iterated integrals

`E_{(X,Y)~ρ}[F(X, Y)] = E_X[E_Z[F(X, ρX + √(1-ρ²)Z)]]` for independent `X, Z ~ γⁿ`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory _root_.MeasureTheory Gaussian

/-- Tower law for `gaussianExpectation`: if `F` is jointly measurable and
`(x, z) ↦ F(x, ρx + σz)` is integrable for `γⁿ ⊗ γⁿ`, where `σ = √(1-ρ²)`, then
`E_{(X,Y)~ρ}[F(X, Y)] = E_X[E_Z[F(X, ρX + σZ)]]` with `X, Z` independent standard Gaussians.

This generalizes `bivariateGaussian_pi_integral_eq` from `f(X) f(Y)` to arbitrary `F(X, Y)`. -/
lemma gaussianExpectation_eq_iterated_integral (ρ : ℝ)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_meas : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => F xy.1 xy.2))
    (hF_int : Integrable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        F z₁z₂.1 (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i))
        ((Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n))) :
    gaussianExpectation ρ F =
      ∫ x, ∫ z, F x (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i) ∂(Gaussian.gaussianPi n) ∂(Gaussian.gaussianPi n) := by
  -- Write `μn = pi (bivariateGaussian ρ)` as the pushforward of `γ ⊗ γ` under the coordinatewise
  -- coupling, change variables, pass to `γn ⊗ γn`, and apply Fubini.
  unfold gaussianExpectation Gaussian.gaussianPi _root_.gaussianPi
  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  let γγ : MeasureTheory.Measure (ℝ × ℝ) := γ.prod γ
  let prodγγ := MeasureTheory.Measure.pi (fun _ : Fin n => γγ)
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

  have hcoupling_meas : Measurable (gaussianCoupling ρ) := by
    exact (gaussianCoupling ρ).measurable

  have hcoord_meas : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => gaussianCoupling ρ (xy i)) := by
    apply Measurable.of_eval
    intro i
    exact hcoupling_meas.comp (measurable_pi_apply i)

  have hμn_eq : μn = prodγγ.map (fun xy i => gaussianCoupling ρ (xy i)) := by
    simp only [μn, prodγγ, γγ, γ]
    conv_lhs => rw [show (fun _ : Fin n => bivariateGaussian ρ) =
        (fun _ => (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) |>.map (gaussianCoupling ρ)) by ext i; rfl]
    rw [← MeasureTheory.Measure.pi_map_pi]
    intro i
    exact hcoupling_meas.aemeasurable

  have hMeasPres : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      prodγγ (γn.prod γn) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)

  let g : (Fin n → ℝ × ℝ) → ℝ := fun xy => F (fun i => (xy i).1) (fun i => (xy i).2)

  have hproj1 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).1) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hproj2 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).2) :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hg_meas : Measurable g := hF_meas.comp (Measurable.prodMk hproj1 hproj2)

  -- Step 1: change of variables for `μn = prodγγ.map coupling`
  have step1 : ∫ (xy : Fin n → ℝ × ℝ), g xy ∂μn =
      ∫ (zw : Fin n → ℝ × ℝ), g (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ := by
    rw [hμn_eq]
    rw [MeasureTheory.integral_map hcoord_meas.aemeasurable hg_meas.aestronglyMeasurable]

  -- Step 2: the coupling sends `(z, w)` to `(z, ρz + √(1-ρ²)w)` coordinatewise
  have step2 : ∀ zw : Fin n → ℝ × ℝ,
      g (fun i => gaussianCoupling ρ (zw i)) =
      F (fun i => (zw i).1) (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) := by
    intro zw
    simp only [g, gaussianCoupling_apply]

  -- Step 3: the integrand after step 2
  have step3 : ∫ (zw : Fin n → ℝ × ℝ), g (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ =
      ∫ (zw : Fin n → ℝ × ℝ),
        F (fun i => (zw i).1) (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ := by
    congr 1

  -- Step 4: transfer to `γn ⊗ γn` by the measure-preserving equivalence
  have step4 : ∫ (zw : Fin n → ℝ × ℝ),
        F (fun i => (zw i).1) (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ =
      ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
        F z₁z₂.1 (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) := by
    have h := hMeasPres.symm.integral_comp
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.measurableEmbedding
      (fun zw => F (fun i => (zw i).1) (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2))
    rw [← h]; congr 1

  -- Step 5: Fubini
  have step5 : ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
        F z₁z₂.1 (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) =
      ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
        F z₁ (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := by
    rw [MeasureTheory.integral_prod]
    exact hF_int

  calc ∫ (xy : Fin n → ℝ × ℝ), F (fun i => (xy i).1) (fun i => (xy i).2) ∂μn
      = ∫ (xy : Fin n → ℝ × ℝ), g xy ∂μn := rfl
    _ = ∫ (zw : Fin n → ℝ × ℝ), g (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ := step1
    _ = ∫ (zw : Fin n → ℝ × ℝ),
          F (fun i => (zw i).1) (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ := step3
    _ = ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
          F z₁z₂.1 (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) := step4
    _ = ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
          F z₁ (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := step5
end Gaussian
