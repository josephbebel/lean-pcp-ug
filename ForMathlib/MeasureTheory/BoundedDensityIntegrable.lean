import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Integrability of bounded functions

On a finite measure space:
* a function that is a.e. bounded in absolute value (or in norm) by a constant and
  a.e. strongly measurable is integrable (`integrable_of_ae_abs_le_const`,
  `integrable_of_ae_norm_le_const`);
* an integrable `g` with `∫ x in s, g ≤ μ s` for every measurable `s` satisfies `g ≤ 1` a.e.
  (`ae_le_one_of_forall_setIntegral_le_measure`).
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

variable {α : Type*} [MeasurableSpace α]

namespace MeasureTheory

/-- On a finite measure space, an integrable `g` whose integral over every measurable set `s` is at
most `μ s` satisfies `g ≤ 1` almost everywhere. -/
theorem ae_le_one_of_forall_setIntegral_le_measure {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Integrable g μ)
    (hbound : ∀ s : Set α, MeasurableSet s → ∫ x in s, g x ∂μ ≤ (μ s).toReal) :
    (∀ᵐ x ∂μ, g x ≤ 1) := by
  -- Compare `g` to the constant function `1` via the general lemma
  -- `ae_le_of_forall_setIntegral_le`.
  have hone : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const 1
  have h :
      ∀ s : Set α, MeasurableSet s → μ s < ⊤ →
        ∫ x in s, g x ∂μ ≤ ∫ x in s, (1 : ℝ) ∂μ := by
    intro s hs hμs
    have : (∫ x in s, (1 : ℝ) ∂μ) = (μ s).toReal := by
      simp [MeasureTheory.integral_const, MeasureTheory.Measure.real]
    simpa [this] using hbound s hs
  exact MeasureTheory.ae_le_of_forall_setIntegral_le hg hone h

/-- On a finite measure space, an a.e. strongly measurable real function with `|g| ≤ C` a.e. is
integrable. -/
theorem integrable_of_ae_abs_le_const {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} {C : ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_bound : ∀ᵐ x ∂μ, |g x| ≤ C) :
    Integrable g μ := by
  -- Reduce to `‖g x‖ ≤ max C 0` and use `Integrable.mono'` with a constant bound.
  have hg_norm_le : ∀ᵐ x ∂μ, ‖g x‖ ≤ max C 0 := by
    refine hg_bound.mono ?_
    intro x hx
    -- `‖g x‖ = |g x|` and `|g x| ≤ C ≤ max C 0`.
    have : |g x| ≤ max C 0 := le_trans hx (le_max_left _ _)
    simpa [Real.norm_eq_abs] using this
  refine Integrable.mono' (g := fun _ => max C 0) (integrable_const (max C 0)) hg_meas ?_
  exact hg_norm_le

/-- On a finite measure space, an a.e. strongly measurable function with `‖g‖ ≤ C` a.e. is
integrable. -/
theorem integrable_of_ae_norm_le_const {μ : Measure α} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : α → E} {C : ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_bound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    Integrable g μ := by
  -- Reduce to `‖g x‖ ≤ max C 0` and use `Integrable.mono'` with a constant bound.
  have hg_norm_le : ∀ᵐ x ∂μ, ‖g x‖ ≤ max C 0 := by
    refine hg_bound.mono ?_
    intro x hx
    exact le_trans hx (le_max_left _ _)
  refine Integrable.mono' (g := fun _ => max C 0) (integrable_const (max C 0)) hg_meas ?_
  exact hg_norm_le

end MeasureTheory

end

end ForMathlib
