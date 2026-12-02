import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ForMathlib.Compat

open scoped BigOperators
open MeasureTheory

/-!
# Pulling constants out of integrals

Variants of `integral_const_mul` / `integral_mul_const` (and their `lintegral` analogues) for use
with `simpa [mul_assoc, mul_comm, mul_left_comm]` when the integrand is not syntactically in the
shape `rw` expects.
-/

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma integral_const_mul' (r : ℝ) (f : α → ℝ) :
    (∫ x, r * f x ∂μ) = r * (∫ x, f x ∂μ) := by
  simpa using (MeasureTheory.integral_const_mul (μ := μ) (r := r) (f := f))

lemma integral_mul_const' (r : ℝ) (f : α → ℝ) :
    (∫ x, f x * r ∂μ) = (∫ x, f x ∂μ) * r := by
  simpa using (MeasureTheory.integral_mul_const (μ := μ) (r := r) (f := f))

lemma lintegral_mul_const' (r : ENNReal) (f : α → ENNReal) (hf : Measurable f) :
    (∫⁻ x, f x * r ∂μ) = (∫⁻ x, f x ∂μ) * r := by
  simpa using (MeasureTheory.lintegral_mul_const (μ := μ) (r := r) (f := f) hf)

lemma lintegral_const_mul' (r : ENNReal) (f : α → ENNReal) (hf : Measurable f) :
    (∫⁻ x, r * f x ∂μ) = r * (∫⁻ x, f x ∂μ) := by
  -- Use right-constant form and commutativity.
  simpa [mul_comm] using (MeasureTheory.lintegral_mul_const (μ := μ) (r := r) (f := f) hf)

end

end ForMathlib.Compat
