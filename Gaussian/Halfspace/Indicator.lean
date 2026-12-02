import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Gaussian halfspace indicators

The indicator `gaussianHalfspaceIndicator n hn t` of `{x ∈ ℝⁿ | x₁ ≥ t}`, with its basic
properties (values in `{0, 1}`, measurability).
-/

namespace Gaussian
/-- The indicator of the coordinate halfspace `{x ∈ ℝⁿ | x₁ ≥ t}`. Using the first coordinate
loses no generality for Gaussian questions, by rotational invariance of the Gaussian measure.

It is the Gaussian analogue of `Boolean.halfspaceIndicator` on the Boolean cube, with normal
vector `(1,0,...,0)`. -/
noncomputable def gaussianHalfspaceIndicator (n : ℕ) (hn : 0 < n) (t : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => if x ⟨0, hn⟩ ≥ t then 1 else 0

/-- Gaussian halfspace indicator is bounded in [0,1]. -/
lemma gaussianHalfspaceIndicator_bounded (n : ℕ) (hn : 0 < n) (t : ℝ) (x : Fin n → ℝ) :
    0 ≤ gaussianHalfspaceIndicator n hn t x ∧ gaussianHalfspaceIndicator n hn t x ≤ 1 := by
  unfold gaussianHalfspaceIndicator
  split_ifs <;> norm_num

/-- Gaussian halfspace indicator is {0,1}-valued. -/
lemma gaussianHalfspaceIndicator_indicator (n : ℕ) (hn : 0 < n) (t : ℝ) (x : Fin n → ℝ) :
    gaussianHalfspaceIndicator n hn t x = 0 ∨ gaussianHalfspaceIndicator n hn t x = 1 := by
  unfold gaussianHalfspaceIndicator
  split_ifs <;> simp

/-- Gaussian halfspace indicator is measurable. -/
lemma gaussianHalfspaceIndicator_measurable (n : ℕ) (hn : 0 < n) (t : ℝ) :
    Measurable (gaussianHalfspaceIndicator n hn t) := by
  unfold gaussianHalfspaceIndicator
  apply Measurable.ite
  · have : (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ := rfl
    exact measurableSet_Ici.preimage (measurable_pi_apply (⟨0, hn⟩ : Fin n))
  · exact measurable_const
  · exact measurable_const
end Gaussian
