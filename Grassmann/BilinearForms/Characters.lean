import Boolean.FiniteGroup.Cayley
import Grassmann.HGraph.TupleAction
import Grassmann.BilinearForms.Basic

/-!
# Fourier characters on binary matrix spaces

This file defines the Walsh characters `T ↦ (-1)^⟨A, T⟩` on `F₂^{p×q}`, indexed by binary
matrices `A` through the Frobenius pairing, and the normalized Fourier coefficients. It proves
orthonormality of the characters (for `A ≠ 0` the functional `T ↦ ⟨A, T⟩` is a surjective linear
map to `F₂`, so the character averages to zero), Fourier inversion and Parseval's identity, and
the formula for the character of a rank-one matrix `u vᵀ`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators


/-- The matrix with a single one in entry `(i, j)`. -/
def matrixUnit {p q : ℕ} (i : Fin p) (j : Fin q) : MatrixSpace p q :=
  fun i' j' => if i' = i ∧ j' = j then 1 else 0

@[simp] theorem frobeniusPairing_matrixUnit {p q : ℕ} (A : MatrixSpace p q)
    (i : Fin p) (j : Fin q) :
    frobeniusPairing A (matrixUnit i j) = A i j := by
  classical
  unfold frobeniusPairing
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [matrixUnit]
    · intro j' _ hj'
      simp [matrixUnit, hj']
    · simp
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro j' _
    simp [matrixUnit, hi']
  · simp

/-- The linear functional `T ↦ ⟨A, T⟩`. -/
def frobeniusFunctional {p q : ℕ} (A : MatrixSpace p q) : MatrixSpace p q →ₗ[F2] F2 where
  toFun := frobeniusPairing A
  map_add' := frobeniusPairing_add_right A
  map_smul' := by
    intro c T
    simpa [smul_eq_mul] using frobeniusPairing_smul_right c A T

@[simp] theorem frobeniusFunctional_apply {p q : ℕ} (A T : MatrixSpace p q) :
    frobeniusFunctional A T = frobeniusPairing A T := by
  rfl

/-- A nonzero matrix frequency gives a surjective Frobenius functional. -/
theorem frobeniusFunctional_surjective_of_ne_zero {p q : ℕ} {A : MatrixSpace p q}
    (hA : A ≠ 0) :
    Function.Surjective (frobeniusFunctional A) := by
  classical
  have hentry : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    ext i j
    exact h i j
  rcases hentry with ⟨i, j, hij⟩
  have hij_one : A i j = 1 := by
    rcases f2_eq_zero_or_one (A i j) with hzero | hone
    · exact False.elim (hij hzero)
    · exact hone
  intro y
  rcases f2_eq_zero_or_one y with rfl | rfl
  · exact ⟨0, by simp [frobeniusFunctional]⟩
  · refine ⟨matrixUnit i j, ?_⟩
    simp [frobeniusFunctional, hij_one]

/-- The Frobenius pairing as an `F₂`-bilinear form on matrix space. -/
def matrixPairing (p q : ℕ) : Boolean.Pairing (MatrixSpace p q) :=
  LinearMap.mk₂ F2 frobeniusPairing
    frobeniusPairing_add_left
    (by
      intro c A T
      simpa [smul_eq_mul] using frobeniusPairing_smul_left c A T)
    frobeniusPairing_add_right
    (by
      intro c A T
      simpa [smul_eq_mul] using frobeniusPairing_smul_right c A T)

@[simp] theorem matrixPairing_apply {p q : ℕ} (A T : MatrixSpace p q) :
    matrixPairing p q A T = frobeniusPairing A T := by
  rfl

/-- The Frobenius pairing separates matrix frequencies in both arguments. -/
theorem matrixPairing_flip_nondegenerate (p q : ℕ) :
    (matrixPairing p q).flip.Nondegenerate := by
  classical
  refine ⟨?_, ?_⟩
  · intro A hA
    ext i j
    have h := hA (matrixUnit i j)
    change frobeniusPairing (matrixUnit i j) A = 0 at h
    rw [frobeniusPairing_comm, frobeniusPairing_matrixUnit] at h
    exact h
  · intro A hA
    ext i j
    have h := hA (matrixUnit i j)
    change frobeniusPairing A (matrixUnit i j) = 0 at h
    rw [frobeniusPairing_matrixUnit] at h
    exact h

/-- The real Walsh character indexed by a binary matrix frequency. -/
def matrixCharacter {p q : ℕ} (A : MatrixSpace p q) (T : MatrixSpace p q) : ℝ :=
  f2Sign (frobeniusPairing A T)

@[simp] theorem matrixCharacter_zero {p q : ℕ} (T : MatrixSpace p q) :
    matrixCharacter 0 T = 1 := by
  simp [matrixCharacter]

theorem matrixCharacter_add {p q : ℕ} (A B T : MatrixSpace p q) :
    matrixCharacter (A + B) T = matrixCharacter A T * matrixCharacter B T := by
  simp [matrixCharacter, frobeniusPairing_add_left, f2Sign_add]

theorem matrixCharacter_add_right {p q : ℕ} (A T S : MatrixSpace p q) :
    matrixCharacter A (T + S) = matrixCharacter A T * matrixCharacter A S := by
  simp [matrixCharacter, frobeniusPairing_add_right, f2Sign_add]

@[simp] theorem matrixCharacter_sq {p q : ℕ} (A T : MatrixSpace p q) :
    matrixCharacter A T ^ 2 = 1 := by
  exact f2Sign_sq _

@[simp] theorem matrixCharacter_transpose {p q : ℕ} (A T : MatrixSpace p q) :
    matrixCharacter A.transpose T.transpose = matrixCharacter A T := by
  simp [matrixCharacter]

/-- The character of the rank-one matrix `u vᵀ` at `T` is `(-1)^{v · (uᵀ T)}`. -/
theorem matrixCharacter_outerProduct {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2)
    (T : MatrixSpace p q) :
    matrixCharacter (outerProduct u v) T = f2Sign (dotProduct v (rowReadout u T)) := by
  simp [matrixCharacter, frobeniusPairing_outerProduct_eq_dotProduct_rowReadout]

theorem matrixCharacter_outerProduct_column {p q : ℕ} (u : Fin p → F2)
    (v : Fin q → F2) (T : MatrixSpace p q) :
    matrixCharacter (outerProduct u v) T = f2Sign (dotProduct u (columnReadout T v)) := by
  simp [matrixCharacter, frobeniusPairing_outerProduct_eq_dotProduct_columnReadout]

/-- The uniform average of a nontrivial matrix character is zero. -/
theorem avg_matrixCharacter_eq_zero_of_ne_zero {p q : ℕ} {A : MatrixSpace p q}
    (hA : A ≠ 0) :
    Probability.avg (matrixCharacter A) = 0 := by
  rw [show matrixCharacter A = fun T => f2Sign (frobeniusFunctional A T) by
    funext T
    rfl]
  rw [avg_comp_surjective_linearMap (frobeniusFunctional A)
    (frobeniusFunctional_surjective_of_ne_zero hA)]
  unfold Probability.avg
  rw [show (Finset.univ : Finset F2) = {0, 1} by
    ext x
    rcases f2_eq_zero_or_one x with rfl | rfl <;> simp]
  norm_num [f2Sign]

/-- Matrix Walsh characters are orthonormal for the normalized uniform inner product. -/
theorem avg_matrixCharacter_mul_matrixCharacter {p q : ℕ} (A B : MatrixSpace p q) :
    Probability.avg (fun T => matrixCharacter A T * matrixCharacter B T) =
      if A = B then 1 else 0 := by
  have hpoint : (fun T => matrixCharacter A T * matrixCharacter B T) =
      matrixCharacter (A + B) := by
    funext T
    exact (matrixCharacter_add A B T).symm
  rw [hpoint]
  by_cases hAB : A = B
  · subst B
    have hAA : A + A = 0 := by
      ext i j
      exact f2_add_self (A i j)
    rw [hAA, ite_eq_left rfl]
    rw [show matrixCharacter (0 : MatrixSpace p q) = fun _ => 1 by
      funext T
      simp]
    exact Probability.avg_const 1
  · have hsum : A + B ≠ 0 := by
      intro hzero
      apply hAB
      ext i j
      have hij : A i j + B i j = 0 := by
        exact congrFun (congrFun hzero i) j
      exact (f2_add_eq_zero_iff_eq (A i j) (B i j)).mp hij
    rw [ite_eq_right hAB]
    exact avg_matrixCharacter_eq_zero_of_ne_zero hsum

/-- The normalized Fourier coefficient of a real function on matrix space. -/
def matrixFourierCoeff {p q : ℕ} (f : MatrixSpace p q → ℝ) (A : MatrixSpace p q) : ℝ :=
  Probability.avg (fun T => f T * matrixCharacter A T)

theorem matrixFourierCoeff_add {p q : ℕ} (f g : MatrixSpace p q → ℝ)
    (A : MatrixSpace p q) :
    matrixFourierCoeff (fun T => f T + g T) A =
      matrixFourierCoeff f A + matrixFourierCoeff g A := by
  unfold matrixFourierCoeff
  rw [show (fun T => (f T + g T) * matrixCharacter A T) =
      fun T => f T * matrixCharacter A T + g T * matrixCharacter A T by
    funext T
    ring]
  exact Probability.avg_add _ _

theorem matrixFourierCoeff_sum {ι : Type*} [Fintype ι] {p q : ℕ}
    (f : ι → MatrixSpace p q → ℝ) (A : MatrixSpace p q) :
    matrixFourierCoeff (fun T => ∑ i, f i T) A =
      ∑ i, matrixFourierCoeff (f i) A := by
  unfold matrixFourierCoeff
  rw [show (fun T => (∑ i, f i T) * matrixCharacter A T) =
      fun T => ∑ i, f i T * matrixCharacter A T by
    funext T
    rw [Finset.sum_mul]]
  exact Probability.avg_sum_comm _

theorem matrixFourierCoeff_const_mul {p q : ℕ} (c : ℝ) (f : MatrixSpace p q → ℝ)
    (A : MatrixSpace p q) :
    matrixFourierCoeff (fun T => c * f T) A = c * matrixFourierCoeff f A := by
  unfold matrixFourierCoeff
  rw [show (fun T => c * f T * matrixCharacter A T) =
      fun T => c * (f T * matrixCharacter A T) by
    funext T
    ring]
  exact Probability.avg_mul_left c _

@[simp] theorem matrixFourierCoeff_character {p q : ℕ} (A B : MatrixSpace p q) :
    matrixFourierCoeff (matrixCharacter A) B = if A = B then 1 else 0 := by
  exact avg_matrixCharacter_mul_matrixCharacter A B

theorem matrixCharacter_eq_chi {p q : ℕ} (A T : MatrixSpace p q) :
    matrixCharacter A T = Boolean.chi (matrixPairing p q) A T := by
  rfl

theorem matrixFourierCoeff_eq_fourierCoeff {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (A : MatrixSpace p q) :
    matrixFourierCoeff f A =
      Boolean.fourierCoeff (B := matrixPairing p q) f A := by
  unfold matrixFourierCoeff Boolean.fourierCoeff
  apply Probability.avg_eq_of_const
  intro T
  rw [matrixCharacter_eq_chi]

/-- Fourier inversion on binary matrix space. -/
theorem matrixFourier_inversion {p q : ℕ} (f : MatrixSpace p q → ℝ) (T : MatrixSpace p q) :
    f T = ∑ A : MatrixSpace p q, matrixFourierCoeff f A * matrixCharacter A T := by
  simpa only [matrixFourierCoeff_eq_fourierCoeff, matrixCharacter_eq_chi] using
      (Boolean.fourierInversion (B := matrixPairing p q)
        (matrixPairing_flip_nondegenerate p q) f T)

/-- Parseval's identity on binary matrix space. -/
theorem matrixFourier_parseval {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun T => f T ^ 2) =
      ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 := by
  calc
    Probability.avg (fun T => f T ^ 2) = Boolean.l2sq f := by
      unfold Boolean.l2sq Boolean.ip
      apply Probability.avg_eq_of_const
      intro T
      rw [pow_two]
    _ = ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 := by
      simpa only [matrixFourierCoeff_eq_fourierCoeff] using
        (Boolean.parseval (B := matrixPairing p q)
          (matrixPairing_flip_nondegenerate p q) f)

end
end Grassmann.BilinearForms
