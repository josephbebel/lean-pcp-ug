import Invariance.FKMW.SimilarSlices.Cube.BoolFourthMoment
open Finset

/-!
# Coarse cube `2 → 4` and `2 → 3` bounds

Moment bounds on the biased cube `cubeBool n p`, for `0 < p < 1` and every `h`:
`∫ |h|⁴ ≤ ((p(1-p))ⁿ)⁻¹ ‖h‖₂⁴`, `(∫ |h|³)² ≤ ((p(1-p))ⁿ)⁻¹ ‖h‖₂⁶` and
`∫ |h|³ ≤ √(((p(1-p))ⁿ)⁻¹ ‖h‖₂⁶)`, where `‖h‖₂² = cubeL2Sq n p h`.

They are direct corollaries of `Invariance.FKMW.SimilarSlices.Cube.BoolFourthMoment`. The
constants depend on the dimension; they are not the Bonami–Beckner constants (for the sharp
`2 → 4` bound at `p = 1/2` see `Invariance.FKMW.SimilarSlices.Cube.Hypercontractive24Sharp`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace SimilarSlices
open Boolean

variable {n : ℕ}

/-- `∫ |h|⁴ d(cubeBool n p) ≤ ((p(1-p))ⁿ)⁻¹ · (cubeL2Sq n p h)²` for `0 < p < 1`. -/
lemma integral_cubeBool_abs_pow_four_le_const_mul_cubeL2Sq_sq
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    (∫ x, |h x| ^ (4 : ℕ) ∂(CubeMeasure.cubeBool n p))
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeL2Sq n p h) ^ 2 := by
  simpa using
    (integral_cubeBool_abs_pow_four_le_inv_pow_mul_cubeL2Sq_sq
      (n := n) (p := p) hp0 hp1 h)

/-- `(∫ |h|³ d(cubeBool n p))² ≤ ((p(1-p))ⁿ)⁻¹ · (cubeL2Sq n p h)³` for `0 < p < 1`. -/
lemma integral_cubeBool_abs_pow_three_sq_le_const_mul_cubeL2Sq_cubed
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    ((∫ x, |h x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)) ^ 2)
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeL2Sq n p h) ^ 3 := by
  simpa using
    (integral_cubeBool_abs_pow_three_sq_le_inv_pow_mul_cubeL2Sq_cubed
      (n := n) (p := p) hp0 hp1 h)

/-- `∫ |h|³ d(cubeBool n p) ≤ √(((p(1-p))ⁿ)⁻¹ · (cubeL2Sq n p h)³)` for `0 < p < 1`. -/
lemma integral_cubeBool_abs_pow_three_le_const_mul_cubeL2Sq_three_halves
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    ∫ x, |h x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)
      ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * (cubeL2Sq n p h) ^ 3) := by
  have hsq :=
    integral_cubeBool_abs_pow_three_sq_le_const_mul_cubeL2Sq_cubed
      (n := n) (p := p) hp0 hp1 h
  have hnonneg_lhs :
      0 ≤ ∫ x, |h x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p) := by
    refine integral_nonneg ?_
    intro x
    positivity
  exact Real.le_sqrt_of_sq_le (by simpa [pow_two] using hsq)

end SimilarSlices

end Invariance.FKMW
