import Invariance.Mossel.MIST.Replacement.Coordinate

/-!
# Replacing one Gaussian coordinate block

The Gaussian coefficient target of a multilinear polynomial on `n` coordinates takes one block of
Gaussian inputs per coordinate. This file studies the vector obtained from `tail` by replacing the
block of coordinate `i` with the corresponding block of `active` (`gaussianCoordBlockReplace`).
Monomials not involving coordinate `i` are unchanged, and the part of the polynomial involving
coordinate `i` becomes a linear form in the new block whose coefficients depend only on `tail`
(`gaussianTargetEval_coord_blockReplace_eq_inactive_add_basisLinearEval`). This is the form
needed to apply the one-coordinate replacement theorem with a Gaussian outer space in the proof
of Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory


noncomputable section

namespace GaussianCoordinateReplacement

variable {n m : ℕ}

/--
The vector of Gaussian inputs equal to `active` on the block of coordinate `i` and to `tail` on
the blocks of all other coordinates.
-/
def gaussianCoordBlockReplace
    (i : Fin n)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Fin (gaussianCoeffTargetDim n m) → ℝ :=
  fun r =>
    let p := (finProdFinEquiv (m := n) (n := m + 1)).symm r
    if p.1 = i then active r else tail r

@[simp] theorem gaussianCoordBlockReplace_flatIndex_self
    (i : Fin n) (a : Fin (m + 1))
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianCoordBlockReplace i tail active (gaussianCoeffFlatIndex i a) =
      active (gaussianCoeffFlatIndex i a) := by
  simp [gaussianCoordBlockReplace, gaussianCoeffFlatIndex]

theorem gaussianCoordBlockReplace_flatIndex_of_ne
    {i j : Fin n} (hji : j ≠ i) (a : Fin (m + 1))
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianCoordBlockReplace i tail active (gaussianCoeffFlatIndex j a) =
      tail (gaussianCoeffFlatIndex j a) := by
  simp [gaussianCoordBlockReplace, gaussianCoeffFlatIndex, hji]

@[simp] theorem gaussianCoordBasisValue_blockReplace_self
    (i : Fin n) (a : Fin (m + 1))
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianCoordBasisValue (gaussianCoordBlockReplace i tail active) i a =
      gaussianCoordBasisValue active i a := by
  by_cases ha : a = 0
  · simp [gaussianCoordBasisValue, ha]
  · simp [gaussianCoordBasisValue, ha]

theorem gaussianCoordBasisValue_blockReplace_of_ne
    {i j : Fin n} (hji : j ≠ i) (a : Fin (m + 1))
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianCoordBasisValue (gaussianCoordBlockReplace i tail active) j a =
      gaussianCoordBasisValue tail j a := by
  by_cases ha : a = 0
  · simp [gaussianCoordBasisValue, ha]
  · simp [gaussianCoordBasisValue, ha,
      gaussianCoordBlockReplace_flatIndex_of_ne hji a tail active]

theorem gaussianCoordinateTailMonomial_blockReplace
    (i : Fin n) (σ : MultiIndex n m)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    MultilinearCoefficientModel.gaussianCoordinateTailMonomial
        i σ (gaussianCoordBlockReplace i tail active)
      =
    MultilinearCoefficientModel.gaussianCoordinateTailMonomial
        i σ tail := by
  unfold MultilinearCoefficientModel.gaussianCoordinateTailMonomial
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    simp at hj
  exact gaussianCoordBasisValue_blockReplace_of_ne hji (σ j) tail active

theorem gaussianMonomialEval_blockReplace_of_coord_zero
    (i : Fin n) {σ : MultiIndex n m} (hσi : σ i = 0)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianMonomialEval σ (gaussianCoordBlockReplace i tail active) =
      gaussianMonomialEval σ tail := by
  unfold gaussianMonomialEval
  refine Finset.prod_congr rfl ?_
  intro j _hj
  by_cases hji : j = i
  · subst j
    simp [hσi]
  · exact gaussianCoordBasisValue_blockReplace_of_ne hji (σ j) tail active

end GaussianCoordinateReplacement

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

theorem gaussianCoordinateActiveFiberCoeffTerm_blockReplace
    (i : Fin n) (a : Fin (m + 1)) (σ : MultiIndex n m)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianCoordinateActiveFiberCoeffTerm i a σ
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
      =
    Q.gaussianCoordinateActiveFiberCoeffTerm i a σ tail := by
  unfold gaussianCoordinateActiveFiberCoeffTerm
  by_cases h : σ i = a ∧ a ≠ 0
  · simp [h, GaussianCoordinateReplacement.gaussianCoordinateTailMonomial_blockReplace]
  · simp [h]

theorem gaussianCoordinateActiveFiberCoeff_blockReplace
    (i : Fin n) (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ)
    (a : Fin (m + 1)) :
    Q.gaussianCoordinateActiveFiberCoeff i
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active) a
      =
    Q.gaussianCoordinateActiveFiberCoeff i tail a := by
  unfold gaussianCoordinateActiveFiberCoeff
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  exact Q.gaussianCoordinateActiveFiberCoeffTerm_blockReplace i a σ tail active

theorem gaussianTargetEval_coordinateInactivePart_blockReplace
    (i : Fin n)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    (Q.coordinateInactivePart i).gaussianTargetEval
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
      =
    (Q.coordinateInactivePart i).gaussianTargetEval tail := by
  unfold gaussianTargetEval
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hσi : σ i = 0
  · simp [coordinateInactivePart, hσi,
      GaussianCoordinateReplacement.gaussianMonomialEval_blockReplace_of_coord_zero
        i hσi tail active]
  · simp [coordinateInactivePart, hσi]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

theorem gaussianCoordinateInactiveValue_blockReplace
    (i : Fin n) (j : Fin k)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianCoordinateInactiveValue i j
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
      =
    Q.gaussianCoordinateInactiveValue i j tail := by
  exact
    (Q.coord j).gaussianTargetEval_coordinateInactivePart_blockReplace
      i tail active

/--
After replacing the block of coordinate `i`, the part of output coordinate `j` that involves
coordinate `i` is the linear form in the `active` block with coefficients
`gaussianCoordinateActiveFiberCoeff i tail` computed from `tail`.
-/
theorem gaussianCoordinateActiveIncrement_blockReplace_eq_basisLinearEval
    (i : Fin n) (j : Fin k)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianCoordinateActiveIncrement i j
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
      =
    basisLinearEval
      (fun a x => gaussianCoordBasisValue x i a)
      ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
      active := by
  rw [Q.gaussianCoordinateActiveIncrement_eq_basisLinearEval_fiberCoeff]
  have hcoeff :
      (Q.coord j).gaussianCoordinateActiveFiberCoeff i
          (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
        =
      (Q.coord j).gaussianCoordinateActiveFiberCoeff i tail := by
    funext a
    exact (Q.coord j).gaussianCoordinateActiveFiberCoeff_blockReplace i tail active a
  rw [hcoeff]
  unfold basisLinearEval
  refine Finset.sum_congr rfl ?_
  intro a _ha
  simp [GaussianCoordinateReplacement.gaussianCoordBasisValue_blockReplace_self]

/--
After replacing the block of coordinate `i`, output coordinate `j` of the Gaussian target is the
value at `tail` of the part not involving coordinate `i`, plus the linear form in the `active`
block with coefficients computed from `tail`.
-/
theorem gaussianTargetEval_coord_blockReplace_eq_inactive_add_basisLinearEval
    (i : Fin n) (j : Fin k)
    (tail active : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianTargetEval
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active) j
      =
    Q.gaussianCoordinateInactiveValue i j tail +
      basisLinearEval
        (fun a x => gaussianCoordBasisValue x i a)
        ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
        active := by
  rw [Q.gaussianTargetEval_coord_eq_inactive_add_active]
  rw [Q.gaussianCoordinateInactiveValue_blockReplace]
  rw [Q.gaussianCoordinateActiveIncrement_blockReplace_eq_basisLinearEval]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
