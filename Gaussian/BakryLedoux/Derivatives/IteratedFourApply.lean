import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.MonoidLocalization.Basic

/-!
# Peeling one layer off a fourth iterated derivative

`iteratedFDeriv_four_apply_right`: the fourth iterated derivative applied to four vectors, as the
third iterated derivative of `fderiv`.
-/

open Finset

namespace Gaussian

open BigOperators Real Asymptotics

/-- The fourth iterated derivative applied to `![v₀, v₁, v₂, v₃]` equals the third iterated
derivative of `fderiv ℝ g` applied to `![v₀, v₁, v₂]` and then to `v₃`.

The proof peels off the outermost layer with `iteratedFDeriv_succ_apply_right`. -/
lemma iteratedFDeriv_four_apply_right {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (v₀ v₁ v₂ v₃ : Fin n → ℝ) :
    iteratedFDeriv ℝ 4 g x ![v₀, v₁, v₂, v₃] =
      iteratedFDeriv ℝ 3 (fderiv ℝ g) x ![v₀, v₁, v₂] v₃ := by
  rw [iteratedFDeriv_succ_apply_right]
  have h_init : Fin.init ![v₀, v₁, v₂, v₃] = ![v₀, v₁, v₂] := by ext i; fin_cases i <;> rfl
  have h_last : ![v₀, v₁, v₂, v₃] (Fin.last 3) = v₃ := rfl
  rw [h_init, h_last]

end Gaussian
