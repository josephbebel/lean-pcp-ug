import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Uniformizable
import Gaussian.Bivariate.Defs
import Gaussian.NoiseOp.Basic
import Gaussian.Measure.Mean
import Gaussian.NoiseStability.Basic
import Gaussian.NoiseStability.Integrable

/-!
# Noise stability via the noise operator

The coupling identity for products of bivariate Gaussians and its consequence
`Stab_ρ(f) = E_X[f(X) · U_ρ f(X)]`, in a version with explicit integrability hypotheses and one
for bounded measurable `f`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-- **Coupling form of the correlated-pair integral.** For measurable `f` with
`(z₁, z₂) ↦ f(z₁) f(ρz₁ + √(1-ρ²) z₂)` integrable on `γⁿ ⊗ γⁿ`, the integral of
`f(X) f(Y)` over `n` independent `bivariateGaussian ρ` coordinate pairs equals the iterated
integral `∫∫ f(z₁) f(ρz₁ + √(1-ρ²) z₂) dγⁿ(z₂) dγⁿ(z₁)`. -/
lemma bivariateGaussian_pi_integral_eq (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_int : MeasureTheory.Integrable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i))
        ((MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).prod
         (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn =
    ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
      f z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  let γγ : MeasureTheory.Measure (ℝ × ℝ) := γ.prod γ
  let prodγγ := MeasureTheory.Measure.pi (fun _ : Fin n => γγ)

  -- The gaussianCoupling is measurable
  have hcoupling_meas : Measurable (gaussianCoupling ρ) := by
    exact (gaussianCoupling ρ).measurable

  -- `bivariateGaussian ρ` is the pushforward of `γ ⊗ γ` under `gaussianCoupling ρ`.
  have hbivariate : bivariateGaussian ρ = γγ.map (gaussianCoupling ρ) := rfl

  have hcoord_meas : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => gaussianCoupling ρ (xy i)) := by
    apply Measurable.of_eval
    intro i
    exact hcoupling_meas.comp (measurable_pi_apply i)

  -- Each coordinate's image measure is σ-finite.
  have : ∀ i : Fin n, MeasureTheory.SigmaFinite ((γγ).map (gaussianCoupling ρ)) := by
    intro i
    infer_instance

  -- `pi_map_pi` expresses `μn` as a pushforward.
  have hμn_eq : MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ) =
      prodγγ.map (fun xy i => gaussianCoupling ρ (xy i)) := by
    conv_lhs => rw [show (fun _ : Fin n => bivariateGaussian ρ) =
        (fun i => (γγ).map (gaussianCoupling ρ)) by ext i; rfl]
    rw [← MeasureTheory.Measure.pi_map_pi]
    intro i
    exact hcoupling_meas.aemeasurable

  have hMeasPres : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      prodγγ (γn.prod γn) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)

  let g : (Fin n → ℝ × ℝ) → ℝ := fun xy => f (fun i => (xy i).1) * f (fun i => (xy i).2)

  -- Change of variables from the pushforward measure.
  have step1 : ∫ (xy : Fin n → ℝ × ℝ), g xy
      ∂(MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) =
      ∫ (zw : Fin n → ℝ × ℝ), g (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ := by
    rw [hμn_eq]
    -- g is measurable: it's the product of two measurable functions
    have hproj1 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).1) :=
      Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
    have hproj2 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).2) :=
      Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
    have hg_meas : Measurable g := (hf_meas.comp hproj1).mul (hf_meas.comp hproj2)
    rw [MeasureTheory.integral_map hcoord_meas.aemeasurable hg_meas.aestronglyMeasurable]

  -- The coupling transforms the integrand pointwise.
  have step2 : ∀ zw : Fin n → ℝ × ℝ,
      g (fun i => gaussianCoupling ρ (zw i)) =
      f (fun i => (zw i).1) * f (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) := by
    intro zw
    simp only [g, gaussianCoupling_apply]

  have step3 : ∫ (zw : Fin n → ℝ × ℝ), g (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ =
      ∫ (zw : Fin n → ℝ × ℝ),
        f (fun i => (zw i).1) * f (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ := by
    congr 1

  -- Pass from `(γ ⊗ γ)ⁿ` to `γⁿ ⊗ γⁿ`.
  have step4 : ∫ (zw : Fin n → ℝ × ℝ),
        f (fun i => (zw i).1) * f (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ =
      ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
        f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) := by
    -- Use hMeasPres.symm and the fact that the equivalence maps (z₁, z₂) to (fun i => (z₁ i, z₂ i))
    have h := hMeasPres.symm.integral_comp (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.measurableEmbedding
      (fun zw => f (fun i => (zw i).1) * f (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2))
    rw [← h]; congr 1

  -- Fubini.
  have step5 : ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
        f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) =
      ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
        f z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := by
    rw [MeasureTheory.integral_prod]
    exact hf_int

  calc ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * f (fun i => (xy i).2)
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
      = ∫ (zw : Fin n → ℝ × ℝ), g (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ := step1
    _ = ∫ (zw : Fin n → ℝ × ℝ),
          f (fun i => (zw i).1) * f (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ := step3
    _ = ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
          f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) := step4
    _ = ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
          f z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := step5


/-- **Noise stability via the noise operator** (version with an explicit integrability
hypothesis). For measurable `f` with `(z₁, z₂) ↦ f(z₁) f(ρz₁ + √(1-ρ²) z₂)` integrable on
`γⁿ ⊗ γⁿ`,

  `Stab_ρ(f) = E_X[f(X) · U_ρ f(X)]`. -/
lemma gaussianNoiseStability_eq_mean_times_noiseOp' (n : ℕ) (ρ : ℝ)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_int : MeasureTheory.Integrable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i))
        ((MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).prod
         (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) :
    gaussianNoiseStability n ρ f =
    gaussianMean n (fun x => f x * gaussianNoiseOp n ρ f x) := by
  unfold gaussianNoiseStability gaussianMean gaussianNoiseOp
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  -- Rewrite the left side in coupling form.
  have h_coupling := bivariateGaussian_pi_integral_eq n ρ f hf_meas hf_int
  simp only at h_coupling
  rw [h_coupling]
  -- On the right, `f(x)` is constant in the inner integral, so both sides are
  -- `∫∫ f(z₁) f(ρz₁ + √(1-ρ²) z₂) dγⁿ(z₂) dγⁿ(z₁)`.
  congr 1
  ext x
  simp only
  have hmul :
      (∫ (z₂ : Fin n → ℝ),
        f x * f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z₂ i)
          ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
      f x *
        (∫ (z : Fin n → ℝ), f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)
          ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa using (MeasureTheory.integral_const_mul
      (r := f x)
      (f := fun z : Fin n → ℝ => f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
      (μ := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
  exact hmul

/-- **Noise stability via the noise operator.** For bounded measurable `f`,

  `Stab_ρ(f) = E_X[f(X) · U_ρ f(X)]`.

The integrability hypothesis of `gaussianNoiseStability_eq_mean_times_noiseOp'` is supplied by
`gaussianNoiseStability_integrable`. -/
lemma gaussianNoiseStability_eq_mean_times_noiseOp (n : ℕ) (ρ : ℝ)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    gaussianNoiseStability n ρ f =
    gaussianMean n (fun x => f x * gaussianNoiseOp n ρ f x) :=
  gaussianNoiseStability_eq_mean_times_noiseOp' n ρ f hf_meas
    (gaussianNoiseStability_integrable n ρ f hf_meas hf_bdd)



end Gaussian
