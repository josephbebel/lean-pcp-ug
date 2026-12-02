import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Grassmann.BilinearForms.Characters
import Grassmann.BilinearForms.Graph.LinearMapRankOrbit

/-!
# Rank-orbit reindexing for bilinear forms

If a left-right coordinate change carries one frequency matrix to another, the transposed
coordinate change acting on the input matrices `T` preserves rank and transports the Frobenius
character exactly (`matrixCharacter_matrixLeftRightDualEquiv`).  This is the reindexing used to
show that the eigenvalues of the bilinear-forms association scheme depend only on the rank of the
frequency.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The matrix of an automorphism of a finite coordinate space. -/
def coordinateEquivMatrix {n : ℕ}
    (e : (Fin n → F2) ≃ₗ[F2] (Fin n → F2)) : Matrix (Fin n) (Fin n) F2 :=
  LinearMap.toMatrix' e.toLinearMap

/-- The coordinate matrix of a linear automorphism has invertible determinant. -/
theorem coordinateEquivMatrix_isUnit_det {n : ℕ}
    (e : (Fin n → F2) ≃ₗ[F2] (Fin n → F2)) :
    IsUnit (coordinateEquivMatrix e).det := by
  unfold coordinateEquivMatrix
  rw [LinearMap.det_toMatrix']
  exact e.isUnit_det'

/-- Transposing the coordinate matrix of an automorphism again gives an automorphism. -/
def coordinateTransposeEquiv {n : ℕ}
    (e : (Fin n → F2) ≃ₗ[F2] (Fin n → F2)) :
    (Fin n → F2) ≃ₗ[F2] (Fin n → F2) :=
  Matrix.toLinearEquiv (Pi.basisFun F2 (Fin n)) (coordinateEquivMatrix e).transpose
    (Matrix.isUnit_det_transpose _ (coordinateEquivMatrix_isUnit_det e))

@[simp] theorem coordinateTransposeEquiv_toLinearMap {n : ℕ}
    (e : (Fin n → F2) ≃ₗ[F2] (Fin n → F2)) :
    (coordinateTransposeEquiv e).toLinearMap =
      Matrix.toLin' (coordinateEquivMatrix e).transpose := by
  unfold coordinateTransposeEquiv
  change Matrix.toLin (Pi.basisFun F2 (Fin n)) (Pi.basisFun F2 (Fin n))
      (coordinateEquivMatrix e).transpose =
    Matrix.toLin' (coordinateEquivMatrix e).transpose
  rw [Matrix.toLin_eq_toLin']

/-- A left-right action is ordinary multiplication by the two coordinate matrices. -/
theorem matrixLeftRightEquiv_eq_mul {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2))
    (A : MatrixSpace p q) :
    matrixLeftRightEquiv eDom eCod A =
      coordinateEquivMatrix eCod * A * coordinateEquivMatrix eDom.symm := by
  have hmaps : (matrixLeftRightEquiv eDom eCod A).mulVecLin =
      (coordinateEquivMatrix eCod * A * coordinateEquivMatrix eDom.symm).mulVecLin := by
    rw [matrixLeftRightEquiv_apply_mulVecLin]
    simp only [Matrix.mulVecLin_mul]
    have hcod : (coordinateEquivMatrix eCod).mulVecLin = eCod.toLinearMap := by
      change Matrix.toLin' (LinearMap.toMatrix' eCod.toLinearMap) = eCod.toLinearMap
      exact Matrix.toLin'_toMatrix' _
    have hdom : (coordinateEquivMatrix eDom.symm).mulVecLin =
        eDom.symm.toLinearMap := by
      change Matrix.toLin' (LinearMap.toMatrix' eDom.symm.toLinearMap) =
        eDom.symm.toLinearMap
      exact Matrix.toLin'_toMatrix' _
    rw [hcod, hdom, LinearMap.comp_assoc]
  exact (Matrix.toLin' : MatrixSpace p q ≃ₗ[F2]
    ((Fin q → F2) →ₗ[F2] (Fin p → F2))).injective hmaps

/-- The rank-preserving reindexing of input matrices dual to a left-right action on
frequencies. -/
def matrixLeftRightDualEquiv {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2)) :
    MatrixSpace p q ≃ₗ[F2] MatrixSpace p q :=
  matrixLeftRightEquiv (coordinateTransposeEquiv eDom.symm).symm
    (coordinateTransposeEquiv eCod)

/-- The dual reindexing is multiplication by the transposed coordinate matrices. -/
theorem matrixLeftRightDualEquiv_eq_mul {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2))
    (R : MatrixSpace p q) :
    matrixLeftRightDualEquiv eDom eCod R =
      (coordinateEquivMatrix eCod).transpose * R *
        (coordinateEquivMatrix eDom.symm).transpose := by
  unfold matrixLeftRightDualEquiv
  have hmaps :
      (matrixLeftRightEquiv (coordinateTransposeEquiv eDom.symm).symm
        (coordinateTransposeEquiv eCod) R).mulVecLin =
      ((coordinateEquivMatrix eCod).transpose * R *
        (coordinateEquivMatrix eDom.symm).transpose).mulVecLin := by
    rw [matrixLeftRightEquiv_apply_mulVecLin]
    simp only [coordinateTransposeEquiv_toLinearMap, LinearEquiv.symm_symm,
      Matrix.mulVecLin_mul]
    rfl
  exact (Matrix.toLin' : MatrixSpace p q ≃ₗ[F2]
    ((Fin q → F2) →ₗ[F2] (Fin p → F2))).injective hmaps

/-- The dual reindexing of input matrices preserves every rank class. -/
theorem rank_matrixLeftRightDualEquiv {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2))
    (R : MatrixSpace p q) :
    (matrixLeftRightDualEquiv eDom eCod R).rank = R.rank := by
  exact rank_matrixLeftRightEquiv _ _ R

/-- The dual left-right reindexing restricts to a permutation of each fixed-rank
matrix class. -/
def matrixRankClassDualEquiv {p q : ℕ} (j : ℕ)
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2)) :
    {R : MatrixSpace p q // R.rank = j} ≃ {R : MatrixSpace p q // R.rank = j} where
  toFun R := ⟨matrixLeftRightDualEquiv eDom eCod R.1, by
    rw [rank_matrixLeftRightDualEquiv, R.2]⟩
  invFun R := ⟨(matrixLeftRightDualEquiv eDom eCod).symm R.1, by
    have hrank := rank_matrixLeftRightDualEquiv eDom eCod
      ((matrixLeftRightDualEquiv eDom eCod).symm R.1)
    rw [LinearEquiv.apply_symm_apply] at hrank
    exact hrank.symm.trans R.2⟩
  left_inv R := by
    apply Subtype.ext
    exact LinearEquiv.symm_apply_apply _ _
  right_inv R := by
    apply Subtype.ext
    exact LinearEquiv.apply_symm_apply _ _

/-- Left multiplication and transposition are adjoint for the Frobenius pairing. -/
theorem frobeniusPairing_mul_left_rankOrbit {p q d : ℕ} (A : MatrixSpace p q)
    (U : MatrixSpace p d) (X : MatrixSpace d q) :
    frobeniusPairing A (U * X) = frobeniusPairing (U.transpose * A) X := by
  simp only [frobeniusPairing, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, A i j * (U i k * X k j)) =
        ∑ j, ∑ i, ∑ k, A i j * (U i k * X k j) := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, A i j * (U i k * X k j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, A i j * (U i k * X k j) := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, (U i k * A i j) * X k j := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Right multiplication and transposition are adjoint for the Frobenius pairing. -/
theorem frobeniusPairing_mul_right {p q d : ℕ} (A : MatrixSpace p q)
    (X : MatrixSpace p d) (V : MatrixSpace d q) :
    frobeniusPairing A (X * V) = frobeniusPairing (A * V.transpose) X := by
  simp only [frobeniusPairing, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    (∑ i, ∑ j, A i j * ∑ k, X i k * V k j) =
        ∑ i, ∑ j, ∑ k, A i j * (X i k * V k j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, A i j * (X i k * V k j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, ∑ k, (∑ j, A i j * V k j) * X i k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The dual reindexing of input matrices transports the Frobenius pairing to the corresponding
left-right frequency action. -/
theorem frobeniusPairing_matrixLeftRightDualEquiv {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2))
    (A R : MatrixSpace p q) :
    frobeniusPairing A (matrixLeftRightDualEquiv eDom eCod R) =
      frobeniusPairing (matrixLeftRightEquiv eDom eCod A) R := by
  rw [matrixLeftRightDualEquiv_eq_mul, matrixLeftRightEquiv_eq_mul]
  rw [frobeniusPairing_mul_right, Matrix.transpose_transpose]
  rw [frobeniusPairing_mul_left_rankOrbit]
  simp [Matrix.mul_assoc]

/-- The dual reindexing transports real matrix characters exactly. -/
theorem matrixCharacter_matrixLeftRightDualEquiv {p q : ℕ}
    (eDom : (Fin q → F2) ≃ₗ[F2] (Fin q → F2))
    (eCod : (Fin p → F2) ≃ₗ[F2] (Fin p → F2))
    (A R : MatrixSpace p q) :
    matrixCharacter A (matrixLeftRightDualEquiv eDom eCod R) =
      matrixCharacter (matrixLeftRightEquiv eDom eCod A) R := by
  simp [matrixCharacter, frobeniusPairing_matrixLeftRightDualEquiv]

end
end Grassmann.BilinearForms
