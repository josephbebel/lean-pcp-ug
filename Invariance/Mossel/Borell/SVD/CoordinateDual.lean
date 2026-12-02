import Mathlib.LinearAlgebra.Pi
import Invariance.Mossel.Borell.Orthogonal.BilinearCovariance

/-!
# Continuous duals of finite coordinate spaces

This file identifies continuous linear functionals on `Fin n -> ℝ` with the Euclidean linear
forms `x ↦ ∑ᵢ uᵢ xᵢ` used in the Gaussian covariance calculations for Corollary 5.2 of Mossel,
*Gaussian bounds for noise correlation of functions*.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The linear map underlying `euclideanLinearForm`. -/
def euclideanLinearFormLinearMap (u : EuclideanSpace ℝ (Fin n)) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := euclideanLinearForm u
  map_add' x y := by
    unfold euclideanLinearForm
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    unfold euclideanLinearForm
    simp [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    ring

/-- The continuous dual functional associated to a Euclidean coefficient vector. -/
def euclideanLinearFormDual (u : EuclideanSpace ℝ (Fin n)) :
    StrongDual ℝ (Fin n → ℝ) where
  toLinearMap := euclideanLinearFormLinearMap (n := n) u
  cont := (euclideanLinearFormLinearMap (n := n) u).continuous_of_finiteDimensional

@[simp]
lemma euclideanLinearFormDual_apply
    (u : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanLinearFormDual u x = euclideanLinearForm u x := rfl

/-- Coefficient vector representing a continuous dual functional on `Fin n -> ℝ`. -/
def coordinateDualVector (L : StrongDual ℝ (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => L (Pi.single i (1 : ℝ)))

lemma coordinate_eq_sum_single (x : Fin n → ℝ) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
  classical
  calc
    x = ∑ i : Fin n, Pi.single i (x i) :=
      (LinearMap.sum_single_apply (v := x)).symm
    _ = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      ext j
      by_cases hij : i = j
      · subst j
        simp
      · rw [Pi.single_eq_of_ne (Ne.symm hij)]
        simp [Pi.single_eq_of_ne (Ne.symm hij)]

lemma euclideanLinearForm_coordinateDualVector
    (L : StrongDual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    euclideanLinearForm (coordinateDualVector L) x = L x := by
  calc
    euclideanLinearForm (coordinateDualVector L) x
        = ∑ i : Fin n, x i * L (Pi.single i (1 : ℝ)) := by
          unfold euclideanLinearForm coordinateDualVector
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
    _ = L (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) := by
          simp [map_sum, map_smul]
    _ = L x := by
          rw [← coordinate_eq_sum_single x]

/--
Every continuous linear functional on the finite coordinate space is the
Euclidean linear form associated to its coordinate vector.
-/
theorem euclideanLinearFormDual_coordinateDualVector
    (L : StrongDual ℝ (Fin n → ℝ)) :
    euclideanLinearFormDual (coordinateDualVector L) = L := by
  ext x
  simp [euclideanLinearForm_coordinateDualVector]

end

end Invariance.Mossel
