import Invariance.Mossel.MIST.Replacement.GaussianHypercontractivity

/-!
# Summed Gaussian coordinate cubic budget for MIST

This file sums the target-side Gaussian coordinate-active cubic estimate over the components of a
vector-valued coefficient model, in the form needed by the Lindeberg replacement step (Theorem 4.1)
in the proof of Theorem 6.3 (Majority is Stablest, MIST) of Mossel, *Gaussian bounds for noise
correlation of functions*.

The componentwise Gaussian hypercontractive bound can be summed without losing a full
vector-dimension factor: the component low-degree influences add to the vector low-degree
influence, and `x ^ (3 / 2) = x * sqrt x`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory


noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

lemma rpow_three_halves_eq_mul_sqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  by_cases hx_zero : x = 0
  · simp [hx_zero]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx_zero)
    calc
      x ^ (3 / 2 : ℝ)
          = x ^ ((1 : ℝ) + 1 / 2) := by
            congr 1
            norm_num
      _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_add hx_pos]
      _ = x * Real.sqrt x := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]

/--
The component low-degree `3/2` powers are summable against the vector
low-degree influence at the same coordinate.

This is what keeps the summed Gaussian cubic budget free of an extra vector-dimension factor.
-/
theorem sum_coord_lowDegreeInfluence_rpow_three_halves_le
    (d : ℕ) (i : Fin n) :
    (∑ j : Fin k, ((Q.coord j).lowDegreeInfluence d i) ^ (3 / 2 : ℝ))
      ≤
    Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i) := by
  have hsum_mul :
      (∑ j : Fin k,
          (Q.coord j).lowDegreeInfluence d i *
            Real.sqrt ((Q.coord j).lowDegreeInfluence d i))
        ≤
      Real.sqrt (Q.lowDegreeInfluence d i) *
        ∑ j : Fin k, (Q.coord j).lowDegreeInfluence d i :=
    sum_mul_sqrt_le_sqrt_bound_mul_sum
      (a := fun j : Fin k => (Q.coord j).lowDegreeInfluence d i)
      (τ := Q.lowDegreeInfluence d i)
      (fun j => (Q.coord j).lowDegreeInfluence_nonneg d i)
      (fun j => Q.coord_lowDegreeInfluence_le_lowDegreeInfluence j d i)
  calc
    (∑ j : Fin k, ((Q.coord j).lowDegreeInfluence d i) ^ (3 / 2 : ℝ))
        =
      ∑ j : Fin k,
        (Q.coord j).lowDegreeInfluence d i *
          Real.sqrt ((Q.coord j).lowDegreeInfluence d i) := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact rpow_three_halves_eq_mul_sqrt_of_nonneg
          ((Q.coord j).lowDegreeInfluence_nonneg d i)
    _ ≤
      Real.sqrt (Q.lowDegreeInfluence d i) *
        ∑ j : Fin k, (Q.coord j).lowDegreeInfluence d i := hsum_mul
    _ =
      Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i) := by
        simp [lowDegreeInfluence]
        ring

/--
Summed target-side Gaussian cubic moment for the low-degree
coordinate-active increments.

For each replacement coordinate `i`, the total `L^3` mass of the vector
increment is controlled by the vector low-degree influence budget.  This is the
Gaussian analogue of the finite active-increment hypercontractive input in
the proof of Theorem 4.1 of Mossel's paper.
-/
theorem sum_gaussianMean_abs_gaussianCoordinateActiveIncrement_lowDegreePart_pow_three_le
    (d : ℕ) (i : Fin n) :
    (∑ j : Fin k,
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.lowDegreePart d).gaussianCoordinateActiveIncrement i j z| ^ (3 : ℕ)))
      ≤
    (2 * Real.sqrt 2) ^ d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  have hC : 0 ≤ (2 * Real.sqrt 2) ^ d := by
    positivity
  calc
    (∑ j : Fin k,
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.lowDegreePart d).gaussianCoordinateActiveIncrement i j z| ^ (3 : ℕ)))
        ≤
      ∑ j : Fin k,
        (2 * Real.sqrt 2) ^ d *
          ((Q.coord j).lowDegreeInfluence d i) ^ (3 / 2 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro j _hj
        exact
          Q.gaussianMean_abs_gaussianCoordinateActiveIncrement_lowDegreePart_pow_three_le_coord_lowDegreeInfluence
            d i j
    _ =
      (2 * Real.sqrt 2) ^ d *
        ∑ j : Fin k, ((Q.coord j).lowDegreeInfluence d i) ^ (3 / 2 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤
      (2 * Real.sqrt 2) ^ d *
        (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) :=
        mul_le_mul_of_nonneg_left
          (Q.sum_coord_lowDegreeInfluence_rpow_three_halves_le d i) hC

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
