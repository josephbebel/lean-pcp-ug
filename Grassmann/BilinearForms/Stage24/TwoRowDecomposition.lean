import Grassmann.BilinearForms.ProjectionFromTail
import Grassmann.BilinearForms.Stage24.TwoRowRealization

/-!
# The additive model in two row dimensions

The rank-at-most-one Fourier projection has one ruling summand for each nonzero
row direction.  In row width two these are exactly the first row, second row,
and their sum.  This gives the additive model `m + A(x) + B(y) + C(x+y)`
(`stage24TwoRowAdditiveModel`) and identifies its squared approximation error with the
high-rank Fourier tail. The file also provides the linear changes of variables `(x, z) ↦ (x, x+z)`
and `(y, z) ↦ (y+z, y)` that make the diagonal readout a coordinate.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- A sum over the nonzero vectors of `F2^2` is the sum over the three named
directions. -/
theorem sum_nonzeroVector_two_eq (F : NonzeroVector 2 → ℝ) :
    ∑ r, F r = F twoRowFirst + F twoRowSecond + F twoRowDiagonal := by
  have huniv : (Finset.univ : Finset (NonzeroVector 2)) =
      {twoRowFirst, twoRowSecond, twoRowDiagonal} := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact twoRow_nonzeroVector_classification r
  rw [huniv]
  simp [show twoRowFirst ≠ twoRowSecond by decide,
    show twoRowFirst ≠ twoRowDiagonal by decide,
    show twoRowSecond ≠ twoRowDiagonal by decide]
  ring

/-- The diagonal ruling reads the sum of the two matrix rows. -/
@[simp] theorem rowReadout_twoRowDiagonal_eq {q : ℕ} (T : MatrixSpace 2 q) :
    rowReadout twoRowDiagonal.1 T = T 0 + T 1 := by
  funext j
  simp [rowReadout, Matrix.vecMul, twoRowDiagonal]

/-- In row width two, the rank-at-most-one projection is exactly the
three-ruling additive model `m + A(x) + B(y) + C(x+y)`. -/
theorem rankAtMostOneProjection_twoRow_eq_threeRulings {q : ℕ}
    (f : MatrixSpace 2 q → ℝ) (T : MatrixSpace 2 q) :
    rankAtMostOneProjection f T =
      Probability.avg f +
        rowRulingMarginal f twoRowFirst (rowReadout twoRowFirst.1 T) +
        rowRulingMarginal f twoRowSecond (rowReadout twoRowSecond.1 T) +
        rowRulingMarginal f twoRowDiagonal (rowReadout twoRowDiagonal.1 T) := by
  rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal]
  have hsum := sum_nonzeroVector_two_eq
    (fun u ↦ rowRulingMarginal f u (rowReadout u.1 T))
  calc
    Probability.avg f + ∑ u, rowRulingMarginal f u (rowReadout u.1 T) =
        Probability.avg f +
          (rowRulingMarginal f twoRowFirst (rowReadout twoRowFirst.1 T) +
            rowRulingMarginal f twoRowSecond (rowReadout twoRowSecond.1 T) +
            rowRulingMarginal f twoRowDiagonal
              (rowReadout twoRowDiagonal.1 T)) :=
      congrArg (fun x : ℝ ↦ Probability.avg f + x) hsum
    _ = Probability.avg f +
        rowRulingMarginal f twoRowFirst (rowReadout twoRowFirst.1 T) +
        rowRulingMarginal f twoRowSecond (rowReadout twoRowSecond.1 T) +
        rowRulingMarginal f twoRowDiagonal (rowReadout twoRowDiagonal.1 T) := by
      ring

/-- The mean-square error of the two-row additive model is exactly the
Fourier mass on matrices of rank at least two. -/
theorem avg_sq_sub_twoRow_threeRulingModel_eq_highRankTail {q : ℕ}
    (f : MatrixSpace 2 q → ℝ) :
    Probability.avg (fun T ↦
      (f T -
        (Probability.avg f +
          rowRulingMarginal f twoRowFirst (rowReadout twoRowFirst.1 T) +
          rowRulingMarginal f twoRowSecond (rowReadout twoRowSecond.1 T) +
          rowRulingMarginal f twoRowDiagonal (rowReadout twoRowDiagonal.1 T))) ^ 2) =
      highRankTail f := by
  rw [← avg_sq_sub_rankAtMostOneProjection_eq_highRankTail f]
  apply congrArg Probability.avg
  funext T
  rw [rankAtMostOneProjection_twoRow_eq_threeRulings]

/-- The additive model `m + A(x) + B(y) + C(x+y)` on an ordered pair of rows. -/
def stage24TwoRowAdditiveModel {q : ℕ} (f : MatrixSpace 2 q → ℝ)
    (rows : (Fin q → F2) × (Fin q → F2)) : ℝ :=
  Probability.avg f +
    rowRulingMarginal f twoRowFirst rows.1 +
    rowRulingMarginal f twoRowSecond rows.2 +
    rowRulingMarginal f twoRowDiagonal
      (fun j ↦ rows.1 j + rows.2 j)

/-- The change of variables `(x, z) ↦ (x, x + z)` from (first row, diagonal readout)
coordinates to the pair of rows; it is its own inverse. -/
def twoRowFirstDiagonalEquiv (q : ℕ) :
    ((Fin q → F2) × (Fin q → F2)) ≃
      ((Fin q → F2) × (Fin q → F2)) where
  toFun coordinates :=
    (coordinates.1, fun j ↦ coordinates.1 j + coordinates.2 j)
  invFun rows := (rows.1, fun j ↦ rows.1 j + rows.2 j)
  left_inv coordinates := by
    apply Prod.ext
    · rfl
    funext j
    simp [← add_assoc, f2_add_self]
  right_inv rows := by
    apply Prod.ext
    · rfl
    funext j
    simp [← add_assoc, f2_add_self]

/-- The change of variables `(y, z) ↦ (y + z, y)` from (second row, diagonal readout)
coordinates to the pair of rows, with inverse `(x, y) ↦ (y, x + y)`. -/
def twoRowSecondDiagonalEquiv (q : ℕ) :
    ((Fin q → F2) × (Fin q → F2)) ≃
      ((Fin q → F2) × (Fin q → F2)) where
  toFun coordinates :=
    ((fun j ↦ coordinates.1 j + coordinates.2 j), coordinates.1)
  invFun rows := (rows.2, fun j ↦ rows.1 j + rows.2 j)
  left_inv coordinates := by
    apply Prod.ext
    · rfl
    funext j
    change coordinates.1 j + coordinates.2 j + coordinates.1 j = coordinates.2 j
    rw [show coordinates.1 j + coordinates.2 j + coordinates.1 j =
      coordinates.1 j + coordinates.1 j + coordinates.2 j by abel]
    rw [f2_add_self, zero_add]
  right_inv rows := by
    apply Prod.ext
    · funext j
      change rows.2 j + (rows.1 j + rows.2 j) = rows.1 j
      rw [show rows.2 j + (rows.1 j + rows.2 j) =
        rows.2 j + rows.2 j + rows.1 j by abel]
      rw [f2_add_self, zero_add]
    rfl

/-- In first-row/diagonal coordinates the three-ruling model has variables
`x`, `x+z`, and `z`. -/
theorem stage24TwoRowAdditiveModel_firstDiagonal {q : ℕ}
    (f : MatrixSpace 2 q → ℝ) (coordinates : (Fin q → F2) × (Fin q → F2)) :
    stage24TwoRowAdditiveModel f (twoRowFirstDiagonalEquiv q coordinates) =
      Probability.avg f +
        rowRulingMarginal f twoRowFirst coordinates.1 +
        rowRulingMarginal f twoRowSecond
          (fun j ↦ coordinates.1 j + coordinates.2 j) +
        rowRulingMarginal f twoRowDiagonal coordinates.2 := by
  unfold stage24TwoRowAdditiveModel twoRowFirstDiagonalEquiv
  congr 1
  apply congrArg (rowRulingMarginal f twoRowDiagonal)
  funext j
  change coordinates.1 j +
    (coordinates.1 j + coordinates.2 j) = coordinates.2 j
  rw [← add_assoc, f2_add_self, zero_add]

/-- In second-row/diagonal coordinates the three-ruling model has variables
`y+z`, `y`, and `z`. -/
theorem stage24TwoRowAdditiveModel_secondDiagonal {q : ℕ}
    (f : MatrixSpace 2 q → ℝ) (coordinates : (Fin q → F2) × (Fin q → F2)) :
    stage24TwoRowAdditiveModel f (twoRowSecondDiagonalEquiv q coordinates) =
      Probability.avg f +
        rowRulingMarginal f twoRowFirst
          (fun j ↦ coordinates.1 j + coordinates.2 j) +
        rowRulingMarginal f twoRowSecond coordinates.1 +
        rowRulingMarginal f twoRowDiagonal coordinates.2 := by
  unfold stage24TwoRowAdditiveModel twoRowSecondDiagonalEquiv
  congr 1
  apply congrArg (rowRulingMarginal f twoRowDiagonal)
  funext j
  change coordinates.1 j + coordinates.2 j + coordinates.1 j = coordinates.2 j
  rw [show coordinates.1 j + coordinates.2 j + coordinates.1 j =
      coordinates.1 j + coordinates.1 j + coordinates.2 j by abel]
  rw [f2_add_self, zero_add]

/-- Under the matrix–pair equivalence `twoRowMatrixEquiv`, the rank-at-most-one Fourier
projection is `m + A(x) + B(y) + C(x+y)`. -/
theorem stage24TwoRowAdditiveModel_eq_rankAtMostOneProjection {q : ℕ}
    (f : MatrixSpace 2 q → ℝ) (rows : (Fin q → F2) × (Fin q → F2)) :
    stage24TwoRowAdditiveModel f rows =
      rankAtMostOneProjection f ((twoRowMatrixEquiv q).symm rows) := by
  rw [rankAtMostOneProjection_twoRow_eq_threeRulings]
  have hfirst : (twoRowMatrixEquiv q).symm rows 0 = rows.1 := by
    rfl
  have hsecond : (twoRowMatrixEquiv q).symm rows 1 = rows.2 := by
    rfl
  simp only [stage24TwoRowAdditiveModel, rowReadout_twoRowFirst_eq,
    rowReadout_twoRowSecond_eq, rowReadout_twoRowDiagonal_eq, hfirst, hsecond]
  rfl

/-- The product-coordinate model has exactly the high-rank Fourier
tail as its mean-square approximation error. -/
theorem avg_sq_sub_stage24TwoRowAdditiveModel_eq_highRankTail {q : ℕ}
    (f : MatrixSpace 2 q → ℝ) :
    Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
      (f ((twoRowMatrixEquiv q).symm rows) -
        stage24TwoRowAdditiveModel f rows) ^ 2) = highRankTail f := by
  calc
    Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
        (f ((twoRowMatrixEquiv q).symm rows) -
          stage24TwoRowAdditiveModel f rows) ^ 2) =
        Probability.avg (fun rows ↦
          (f ((twoRowMatrixEquiv q).symm rows) -
            rankAtMostOneProjection f ((twoRowMatrixEquiv q).symm rows)) ^ 2) := by
      apply congrArg Probability.avg
      funext rows
      rw [stage24TwoRowAdditiveModel_eq_rankAtMostOneProjection]
    _ = Probability.avg (fun T : MatrixSpace 2 q ↦
        (f T - rankAtMostOneProjection f T) ^ 2) := by
      exact Probability.avg_equiv (twoRowMatrixEquiv q).symm
        (fun T : MatrixSpace 2 q ↦
          (f T - rankAtMostOneProjection f T) ^ 2)
    _ = highRankTail f :=
      avg_sq_sub_rankAtMostOneProjection_eq_highRankTail f

end
end Grassmann.BilinearForms
