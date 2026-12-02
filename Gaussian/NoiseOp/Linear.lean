import Gaussian.NoiseOp.Basic

/-!
# Linearity of the noise operator

`U_ρ (c₁ f₁ + c₂ f₂) = c₁ U_ρ f₁ + c₂ U_ρ f₂` pointwise, when the noisy compositions are
integrable.
-/

namespace Gaussian
/-- The noise operator is linear in the function argument:
`U_ρ (c₁ f₁ + c₂ f₂)(x) = c₁ U_ρ f₁(x) + c₂ U_ρ f₂(x)`.

The hypotheses require `z ↦ fᵢ(ρx + √(1-ρ²)z)` to be integrable; this holds for bounded
measurable `fᵢ`. -/
lemma gaussianNoiseOp_linear (n : ℕ) (ρ : ℝ) (c₁ c₂ : ℝ)
    (f₁ f₂ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf₁ : MeasureTheory.Integrable (fun z => f₁ (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hf₂ : MeasureTheory.Integrable (fun z => f₂ (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    gaussianNoiseOp n ρ (fun y => c₁ * f₁ y + c₂ * f₂ y) x =
    c₁ * gaussianNoiseOp n ρ f₁ x + c₂ * gaussianNoiseOp n ρ f₂ x := by
  unfold gaussianNoiseOp
  rw [MeasureTheory.integral_add (hf₁.const_mul c₁) (hf₂.const_mul c₂),
      MeasureTheory.integral_const_mul c₁, MeasureTheory.integral_const_mul c₂]
end Gaussian
