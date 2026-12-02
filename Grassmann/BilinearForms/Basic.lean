import Boolean.FiniteGroup.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Matrix infrastructure for generalized crosses

This file sets up the matrix operations used throughout the study of Boolean functions on the
binary bilinear forms graph. Matrices are over `F₂`; row and column readouts are ordinary
vector-matrix products, while the Frobenius pairing is the entrywise sum. The main identities
identify the character indexed by an outer product `u vᵀ` with the bit `v ⬝ (uᵀ T) = u ⬝ (T v)`
that selects between the row branch and the column branch of a mixed cross.
-/

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The two-element field `F₂`, as used throughout the bilinear-forms development. -/
abbrev F2 := Boolean.F2

/-- Every element of `F₂` is zero or one. -/
theorem f2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over `F₂`, adding one selects the unique bit different from the original bit. -/
theorem f2_eq_add_one_iff_ne (a b : F2) : a = b + 1 ↔ a ≠ b := by
  have hone : (1 : F2) + 1 = 0 := by decide
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> simp [hone]

/-- The bit different from `b + 1` is `b` itself. -/
theorem f2_ne_add_one_iff_eq (a b : F2) : a ≠ b + 1 ↔ a = b := by
  have hone : (1 : F2) + 1 = 0 := by decide
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> simp [hone]

/-- Every element of `F₂` is its own additive inverse. -/
theorem f2_add_self (a : F2) : a + a = 0 := by
  have hone : (1 : F2) + 1 = 0 := by decide
  rcases f2_eq_zero_or_one a with rfl | rfl <;> simp [hone]

/-- Two `F₂` elements have zero sum exactly when they are equal. -/
theorem f2_add_eq_zero_iff_eq (a b : F2) : a + b = 0 ↔ a = b := by
  have hone : (1 : F2) + 1 = 0 := by decide
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> simp [hone]

/-- The space of `p × q` matrices over `F₂`. -/
abbrev MatrixSpace (p q : ℕ) := Matrix (Fin p) (Fin q) F2

/-- Matrix transposition as an equivalence between rectangular matrix spaces. -/
def matrixTransposeEquiv (p q : ℕ) : MatrixSpace p q ≃ MatrixSpace q p where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv T := by
    rfl
  right_inv T := by
    rfl

/-- The row readout `uᵀ T`. -/
def rowReadout {p q : ℕ} (u : Fin p → F2) (T : MatrixSpace p q) : Fin q → F2 :=
  Matrix.vecMul u T

/-- The column readout `T v`. -/
def columnReadout {p q : ℕ} (T : MatrixSpace p q) (v : Fin q → F2) : Fin p → F2 :=
  Matrix.mulVec T v

/-- The rank-one matrix `u vᵀ`. -/
def outerProduct {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) : MatrixSpace p q :=
  fun i j => u i * v j

/-- The Frobenius pairing `⟨A, T⟩ = ∑ i, j, Aᵢⱼ Tᵢⱼ` over `F₂`. -/
def frobeniusPairing {p q : ℕ} (A T : MatrixSpace p q) : F2 :=
  ∑ i, ∑ j, A i j * T i j

@[simp] theorem rowReadout_apply {p q : ℕ} (u : Fin p → F2) (T : MatrixSpace p q)
    (j : Fin q) :
    rowReadout u T j = ∑ i, u i * T i j := by
  rfl

@[simp] theorem columnReadout_apply {p q : ℕ} (T : MatrixSpace p q) (v : Fin q → F2)
    (i : Fin p) :
    columnReadout T v i = ∑ j, T i j * v j := by
  rfl

@[simp] theorem rowReadout_transpose {p q : ℕ} (v : Fin q → F2) (T : MatrixSpace p q) :
    rowReadout v T.transpose = columnReadout T v := by
  funext i
  simp [rowReadout, columnReadout, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

@[simp] theorem columnReadout_transpose {p q : ℕ} (T : MatrixSpace p q)
    (u : Fin p → F2) :
    columnReadout T.transpose u = rowReadout u T := by
  funext j
  simp [rowReadout, columnReadout, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

@[simp] theorem outerProduct_transpose {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) :
    (outerProduct u v).transpose = outerProduct v u := by
  ext j i
  simp [outerProduct, mul_comm]

@[simp] theorem frobeniusPairing_zero_left {p q : ℕ} (T : MatrixSpace p q) :
    frobeniusPairing 0 T = 0 := by
  simp [frobeniusPairing]

@[simp] theorem frobeniusPairing_zero_right {p q : ℕ} (A : MatrixSpace p q) :
    frobeniusPairing A 0 = 0 := by
  simp [frobeniusPairing]

theorem frobeniusPairing_add_left {p q : ℕ} (A B T : MatrixSpace p q) :
    frobeniusPairing (A + B) T = frobeniusPairing A T + frobeniusPairing B T := by
  simp only [frobeniusPairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobeniusPairing_smul_left {p q : ℕ} (c : F2) (A T : MatrixSpace p q) :
    frobeniusPairing (c • A) T = c * frobeniusPairing A T := by
  simp [frobeniusPairing, Finset.mul_sum, mul_assoc]

theorem frobeniusPairing_add_right {p q : ℕ} (A T S : MatrixSpace p q) :
    frobeniusPairing A (T + S) = frobeniusPairing A T + frobeniusPairing A S := by
  simp only [frobeniusPairing, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem frobeniusPairing_smul_right {p q : ℕ} (c : F2) (A T : MatrixSpace p q) :
    frobeniusPairing A (c • T) = c * frobeniusPairing A T := by
  simp [frobeniusPairing, Finset.mul_sum, mul_left_comm]

theorem frobeniusPairing_comm {p q : ℕ} (A T : MatrixSpace p q) :
    frobeniusPairing A T = frobeniusPairing T A := by
  unfold frobeniusPairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

/-- Pairing an outer product with `T` is the branch bit read from `uᵀ T`. -/
theorem frobeniusPairing_outerProduct_eq_dotProduct_rowReadout {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (T : MatrixSpace p q) :
    frobeniusPairing (outerProduct u v) T = dotProduct v (rowReadout u T) := by
  simp only [frobeniusPairing, outerProduct, rowReadout_apply, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Pairing an outer product with `T` is also the branch bit read from `T v`. -/
theorem frobeniusPairing_outerProduct_eq_dotProduct_columnReadout {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (T : MatrixSpace p q) :
    frobeniusPairing (outerProduct u v) T = dotProduct u (columnReadout T v) := by
  simp only [frobeniusPairing, outerProduct, columnReadout_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The row and column descriptions of the mixed-cross branch bit agree. -/
theorem dotProduct_rowReadout_eq_dotProduct_columnReadout {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (T : MatrixSpace p q) :
    dotProduct v (rowReadout u T) = dotProduct u (columnReadout T v) := by
  rw [← frobeniusPairing_outerProduct_eq_dotProduct_rowReadout]
  rw [frobeniusPairing_outerProduct_eq_dotProduct_columnReadout]

@[simp] theorem frobeniusPairing_transpose {p q : ℕ} (A T : MatrixSpace p q) :
    frobeniusPairing A.transpose T.transpose = frobeniusPairing A T := by
  simp only [frobeniusPairing, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- The mixed-cross branch bit is unchanged when both the matrix and directions transpose. -/
theorem dotProduct_rowReadout_transpose {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2)
    (T : MatrixSpace q p) :
    dotProduct v (rowReadout u T.transpose) = dotProduct u (rowReadout v T) := by
  rw [← frobeniusPairing_outerProduct_eq_dotProduct_rowReadout u v T.transpose]
  rw [← frobeniusPairing_outerProduct_eq_dotProduct_rowReadout v u T]
  rw [← outerProduct_transpose, frobeniusPairing_transpose]

end
end Grassmann.BilinearForms
