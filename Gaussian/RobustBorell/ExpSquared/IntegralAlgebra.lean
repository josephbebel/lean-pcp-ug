import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two integral identities for the exponential-moment bound

`integral_add_div_two`: `∫ (f + g)/2 = (∫ f + ∫ g)/2` for integrable `f, g`; and
`integral_avg_le_avg_integrals`: if `f ≤ (g + h)/2` pointwise, then `∫ f ≤ (∫ g + ∫ h)/2`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open _root_.MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

noncomputable section

lemma integral_add_div_two {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) / 2 ∂μ) = ((∫ x, f x ∂μ) + (∫ x, g x ∂μ)) / 2 := by
  calc
    (∫ x, (f x + g x) / 2 ∂μ)
        = ∫ x, (f x + g x) * (1 / 2 : ℝ) ∂μ := by
            simp [div_eq_mul_inv]
    _ = (∫ x, (f x + g x) ∂μ) * (1 / 2 : ℝ) := by
          simpa using (MeasureTheory.integral_mul_const (μ := μ) (1 / 2 : ℝ) (fun x => f x + g x))
    _ = ((∫ x, f x ∂μ) + (∫ x, g x ∂μ)) * (1 / 2 : ℝ) := by
          simp [MeasureTheory.integral_add hf hg]
    _ = ((∫ x, f x ∂μ) + (∫ x, g x ∂μ)) / 2 := by
          simp [div_eq_mul_inv]

lemma integral_avg_le_avg_integrals
    {f g h : α → ℝ}
    (hfg : ∀ x, f x ≤ (g x + h x) / 2)
    (hf : Integrable f μ)
    (hg : Integrable g μ)
    (hh : Integrable h μ) :
    (∫ x, f x ∂μ) ≤ ((∫ x, g x ∂μ) + (∫ x, h x ∂μ)) / 2 := by
  have hgh : Integrable (fun x => (g x + h x) / 2) μ := by
    simpa [div_eq_mul_inv, mul_add, add_mul] using (hg.add hh).mul_const (1 / 2 : ℝ)
  have hle : f ≤ᵐ[μ] fun x => (g x + h x) / 2 := ae_of_all _ hfg
  have hint : (∫ x, f x ∂μ) ≤ ∫ x, (g x + h x) / 2 ∂μ := integral_mono_ae hf hgh hle
  simpa [integral_add_div_two hg hh] using hint

end

end Gaussian.RobustBorell
