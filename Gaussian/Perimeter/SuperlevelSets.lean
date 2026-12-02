import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Superlevel sets

The superlevel sets `{x | u x ≥ t}` and `{x | u x > t}` of a real function, with their
measurability and monotonicity in `t`. They are the level sets in the coarea formula for
functions of bounded variation.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

variable {α : Type*}

/-- Superlevel set `{x | u x ≥ t}`. -/
def superlevelSetGE (u : α → ℝ) (t : ℝ) : Set α :=
  {x | u x ≥ t}

/-- Strict superlevel set `{x | u x > t}`. -/
def superlevelSetGT (u : α → ℝ) (t : ℝ) : Set α :=
  {x | u x > t}

@[simp] lemma mem_superlevelSetGE {u : α → ℝ} {t : ℝ} {x : α} :
    x ∈ superlevelSetGE u t ↔ u x ≥ t := Iff.rfl

@[simp] lemma mem_superlevelSetGT {u : α → ℝ} {t : ℝ} {x : α} :
    x ∈ superlevelSetGT u t ↔ u x > t := Iff.rfl

lemma superlevelSetGE_measurable [MeasurableSpace α] (u : α → ℝ) (hu : Measurable u) (t : ℝ) :
    MeasurableSet (superlevelSetGE u t) := by
  simpa [superlevelSetGE, ge_iff_le] using (measurableSet_le measurable_const hu)

lemma superlevelSetGT_measurable  [MeasurableSpace α] (u : α → ℝ) (hu : Measurable u) (t : ℝ) :
    MeasurableSet (superlevelSetGT u t) := by
  simpa [superlevelSetGT] using (measurableSet_lt measurable_const hu)

lemma superlevelSetGE_anti (u : α → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    superlevelSetGE u t₂ ⊆ superlevelSetGE u t₁ := by
  intro x hx
  exact le_trans ht hx

lemma superlevelSetGT_anti (u : α → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    superlevelSetGT u t₂ ⊆ superlevelSetGT u t₁ := by
  intro x hx
  exact lt_of_le_of_lt ht hx

lemma superlevelSetGT_subset_superlevelSetGE (u : α → ℝ) (t : ℝ) :
    superlevelSetGT u t ⊆ superlevelSetGE u t := by
  intro x hx
  have hx' : u x > t := by
    simpa [superlevelSetGT] using hx
  exact le_of_lt hx'

end

end Gaussian
