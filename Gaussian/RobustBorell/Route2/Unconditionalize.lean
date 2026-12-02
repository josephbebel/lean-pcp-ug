import Gaussian.RobustBorell.CdfAffine.Basic

/-!
# Removing a smallness hypothesis

A conditional bound "if `E < A` then `f` is `E`-close in Gaussian `L¹` to some `Φ(⟪a, x⟫ - b)`"
becomes the unconditional bound `max 1 (1/A) * E`, using that every `[0,1]`-valued `f` is within
`1` of `Φ_{0,0}`. This is how the robust Borell inequality loses the factor `max 1 (1/ε0)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace OneFunc

/--
For measurable `f` with values in `[0,1]`: from `E < A → ∃ a b, ‖f - Φ_{a,b}‖₁ ≤ E`, with
`0 < A` and `0 ≤ E`, conclude
`∃ a b, ‖f - Φ_{a,b}‖₁ ≤ max 1 (1/A) * E`. When `E ≥ A` the witness is `a = 0, b = 0`, using
`‖f - Φ_{0,0}‖₁ ≤ 1 ≤ E / A`.
-/
theorem exists_cdfAffine_of_lt_threshold_imp
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {A E : ℝ}
    (hA_pos : 0 < A)
    (hE_nonneg : 0 ≤ E)
    (himp :
      E < A →
        ∃ a : Fin n → ℝ, ∃ b : ℝ,
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ E) :
    ∃ a : Fin n → ℝ, ∃ b : ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
        max (1 : ℝ) (1 / A) * E := by
  by_cases hsmall : E < A
  · rcases himp hsmall with ⟨a, b, hL1⟩
    refine ⟨a, b, ?_⟩
    have hmul : (1 : ℝ) ≤ max (1 : ℝ) (1 / A) := le_max_left _ _
    have hE_le : E ≤ max (1 : ℝ) (1 / A) * E := by
      simpa [one_mul] using (mul_le_mul_of_nonneg_right hmul hE_nonneg)
    exact le_trans hL1 hE_le
  · have hE_ge : A ≤ E := le_of_not_gt hsmall
    refine ⟨0, 0, ?_⟩
    have hL1_le_one :
        gaussianL1Distance' n f (cdfAffine (n := n) 0 0) ≤ 1 :=
      gaussianL1Distance'_le_one_of_range01_cdfAffine_zero_zero
        (n := n) (f := f) hf_range hf_meas
    have h1_le : (1 : ℝ) ≤ (1 / A) * E := by
      have hone : (1 : ℝ) = (1 / A) * A := by
        field_simp [hA_pos.ne']
      have hmono : (1 / A) * A ≤ (1 / A) * E :=
        mul_le_mul_of_nonneg_left hE_ge (by positivity [hA_pos.le])
      calc
        (1 : ℝ) = (1 / A) * A := hone
        _ ≤ (1 / A) * E := hmono
    have hmax_ge : (1 / A : ℝ) ≤ max (1 : ℝ) (1 / A) := le_max_right _ _
    have hmax : (1 / A) * E ≤ max (1 : ℝ) (1 / A) * E :=
      mul_le_mul_of_nonneg_right hmax_ge hE_nonneg
    exact le_trans hL1_le_one (le_trans h1_le hmax)

end OneFunc

end

end Gaussian.RobustBorell
