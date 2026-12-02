import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals over `withDensity` in the scalar case

The scalar form of the mathlib identity

`∫ x, g x ∂(μ.withDensity f) = ∫ x, (f x).toReal • g x ∂μ`

with `•` written as multiplication.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X}

/-- For a measurable density `f` that is a.e. finite and real `g`,
`∫ g ∂(μ.withDensity f) = ∫ (f x).toReal * g x ∂μ`. -/
theorem integral_withDensity_eq_integral_toReal_mul {f : X → ENNReal} (hf : Measurable f)
    (hf_lt_top : ∀ᵐ x ∂μ, f x < (⊤ : ENNReal)) (g : X → ℝ) :
    (∫ x, g x ∂μ.withDensity f) = ∫ x, (f x).toReal * g x ∂μ := by
  -- `•` is multiplication in `ℝ`.
  simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    (_root_.integral_withDensity_eq_integral_toReal_smul (μ := μ) (f := f)
      (f_meas := hf) (hf_lt_top := hf_lt_top) (g := g))

end MeasureTheory

end

end ForMathlib
