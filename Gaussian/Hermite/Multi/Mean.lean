import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.Orthogonal
import Gaussian.Measure.Basic
import Gaussian.Measure.Mean

/-!
# Gaussian mean of multivariate Hermite polynomials

`𝔼_{γⁿ}[H_α] = 1` if `α = 0` and `0` otherwise, by orthogonality against `H_0 = 1`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory

/-- The Gaussian mean of `H_α` is `1` for `α = 0` and `0` otherwise. -/
theorem gaussianMean_hermiteMulti (α : Fin n → ℕ) :
    _root_.gaussianMean n (hermiteMulti (n := n) α) = if α = 0 then 1 else 0 := by
  -- Use orthogonality against the constant basis element `α = 0`.
  have h0 : hermiteMulti (n := n) (0 : Fin n → ℕ) = fun _ => (1 : ℝ) := by
    funext x
    simp [hermiteMulti_zero]
  have h :=
    hermiteMulti_orthogonal (n := n) α (0 : Fin n → ℕ)
  simp [_root_.gaussianMean, _root_.gaussianPi, h0] at h ⊢
  by_cases hα : α = 0
  · subst hα
    simpa using h
  · simpa [hα] using h
end Gaussian
