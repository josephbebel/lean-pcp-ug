import UniqueGames.Walk.SumChiDotPairing
import Grassmann.BilinearForms.Characters
import Grassmann.BilinearForms.Cross.Defs

/-!
# Exact Fourier expansion of generalized crosses

This file proves the easy direction of the exact classification at the character-expansion level.
Every row readout function expands only in the ruling `u wᵀ`, every column readout function expands
only in the ruling `x vᵀ`, and a mixed cross is the sum of one gated function from each ruling.
Consequently every generalized cross has an explicit Fourier expansion using only the union of one
row ruling and one column ruling.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators


/-- Fourier coefficients for a real function on a binary vector space. -/
def vectorFourierCoeff {n : ℕ} (f : (Fin n → F2) → ℝ) (w : Fin n → F2) : ℝ :=
  Boolean.fourierCoeff (B := UniqueGames.dotPairing (ι := Fin n)) f w

/-- Fourier inversion after pulling a vector-space function back along a row readout. -/
theorem rowReadout_fourierExpansion {p q : ℕ} (u : Fin p → F2)
    (f : (Fin q → F2) → ℝ) (T : MatrixSpace p q) :
    f (rowReadout u T) =
      ∑ w : Fin q → F2, vectorFourierCoeff f w * matrixCharacter (outerProduct u w) T := by
  calc
    f (rowReadout u T) =
        ∑ w : Fin q → F2, vectorFourierCoeff f w *
          Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) w
            (rowReadout u T) := by
      exact Boolean.fourierInversion
        (B := UniqueGames.dotPairing (ι := Fin q))
        UniqueGames.dotPairing_flip_nondegenerate f (rowReadout u T)
    _ = ∑ w : Fin q → F2,
        vectorFourierCoeff f w * matrixCharacter (outerProduct u w) T := by
      apply Finset.sum_congr rfl
      intro w _
      rw [matrixCharacter_outerProduct]
      rfl

/-- Fourier inversion after pulling a vector-space function back along a column readout. -/
theorem columnReadout_fourierExpansion {p q : ℕ} (v : Fin q → F2)
    (f : (Fin p → F2) → ℝ) (T : MatrixSpace p q) :
    f (columnReadout T v) =
      ∑ x : Fin p → F2, vectorFourierCoeff f x * matrixCharacter (outerProduct x v) T := by
  calc
    f (columnReadout T v) =
        ∑ x : Fin p → F2, vectorFourierCoeff f x *
          Boolean.chi (UniqueGames.dotPairing (ι := Fin p)) x
            (columnReadout T v) := by
      exact Boolean.fourierInversion
        (B := UniqueGames.dotPairing (ι := Fin p))
        UniqueGames.dotPairing_flip_nondegenerate f (columnReadout T v)
    _ = ∑ x : Fin p → F2,
        vectorFourierCoeff f x * matrixCharacter (outerProduct x v) T := by
      apply Finset.sum_congr rfl
      intro x _
      rw [matrixCharacter_outerProduct_column]
      rfl

/-- The row branch of a mixed cross, extended by zero: `f z` on the half-space `v · z = σ`, and `0`
off it. -/
def rowBranchGate {q : ℕ} (v : Fin q → F2) (σ : F2) (f : (Fin q → F2) → ℝ)
    (z : Fin q → F2) : ℝ :=
  if dotProduct v z = σ then f z else 0

/-- The column branch of a mixed cross, extended by zero: `f z` on the half-space `u · z ≠ σ`, and
`0` on `u · z = σ`. -/
def columnBranchGate {p : ℕ} (u : Fin p → F2) (σ : F2) (f : (Fin p → F2) → ℝ)
    (z : Fin p → F2) : ℝ :=
  if dotProduct u z = σ then 0 else f z

/-- A mixed cross is the sum of its zero-extended row and column branches. -/
theorem mixedCross_eq_rowBranchGate_add_columnBranchGate {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0) (σ : F2)
    (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign) (T : MatrixSpace p q) :
    ((Cross.mixedCross u v hu hv σ φ ψ T : Sign) : ℝ) =
      rowBranchGate v σ (fun z => ((φ z : Sign) : ℝ)) (rowReadout u T) +
      columnBranchGate u σ (fun z => ((ψ z : Sign) : ℝ)) (columnReadout T v) := by
  have hbit := dotProduct_rowReadout_eq_dotProduct_columnReadout u v T
  by_cases hbranch : dotProduct v (rowReadout u T) = σ
  · have hcolumn : dotProduct u (columnReadout T v) = σ := by
      rw [← hbit]
      exact hbranch
    simp [Cross.eval, rowBranchGate, columnBranchGate, hbranch, hcolumn]
  · have hcolumn : dotProduct u (columnReadout T v) ≠ σ := by
      rw [← hbit]
      exact hbranch
    simp [Cross.eval, rowBranchGate, columnBranchGate, hbranch, hcolumn]

/-- Exact two-ruling Fourier expansion of a mixed generalized cross. -/
theorem mixedCross_fourierExpansion {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (σ : F2) (φ : (Fin q → F2) → Sign)
    (ψ : (Fin p → F2) → Sign) (T : MatrixSpace p q) :
    ((Cross.mixedCross u v hu hv σ φ ψ T : Sign) : ℝ) =
      (∑ w : Fin q → F2,
        vectorFourierCoeff (rowBranchGate v σ (fun z => ((φ z : Sign) : ℝ))) w *
          matrixCharacter (outerProduct u w) T) +
      ∑ x : Fin p → F2,
        vectorFourierCoeff (columnBranchGate u σ (fun z => ((ψ z : Sign) : ℝ))) x *
          matrixCharacter (outerProduct x v) T := by
  rw [mixedCross_eq_rowBranchGate_add_columnBranchGate]
  rw [rowReadout_fourierExpansion u
    (rowBranchGate v σ (fun z => ((φ z : Sign) : ℝ))) T]
  rw [columnReadout_fourierExpansion v
    (columnBranchGate u σ (fun z => ((ψ z : Sign) : ℝ))) T]

/-- Every generalized cross has an explicit Fourier expansion on one row and one column ruling. -/
theorem Cross.exists_twoRuling_fourierExpansion {p q : ℕ} (G : Cross p q) :
    ∃ (u : Fin p → F2) (v : Fin q → F2)
        (rowCoeff : (Fin q → F2) → ℝ) (columnCoeff : (Fin p → F2) → ℝ),
      ∀ T : MatrixSpace p q,
        ((G T : Sign) : ℝ) =
          (∑ w : Fin q → F2, rowCoeff w * matrixCharacter (outerProduct u w) T) +
          ∑ x : Fin p → F2, columnCoeff x * matrixCharacter (outerProduct x v) T := by
  cases G with
  | rowSketch u φ =>
      refine ⟨u, 0, vectorFourierCoeff (fun z => ((φ z : Sign) : ℝ)), 0, ?_⟩
      intro T
      rw [Cross.rowSketch_apply]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact rowReadout_fourierExpansion u (fun z => ((φ z : Sign) : ℝ)) T
  | columnSketch v ψ =>
      refine ⟨0, v, 0, vectorFourierCoeff (fun z => ((ψ z : Sign) : ℝ)), ?_⟩
      intro T
      rw [Cross.columnSketch_apply]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      exact columnReadout_fourierExpansion v (fun z => ((ψ z : Sign) : ℝ)) T
  | mixedCross u v hu hv σ φ ψ =>
      refine ⟨u, v,
        vectorFourierCoeff (rowBranchGate v σ (fun z => ((φ z : Sign) : ℝ))),
        vectorFourierCoeff (columnBranchGate u σ (fun z => ((ψ z : Sign) : ℝ))), ?_⟩
      exact mixedCross_fourierExpansion u v hu hv σ φ ψ

/-- A two-ruling expansion has zero coefficient away from both rulings. -/
theorem matrixFourierCoeff_eq_zero_of_twoRuling_expansion {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u : Fin p → F2) (v : Fin q → F2)
    (rowCoeff : (Fin q → F2) → ℝ) (columnCoeff : (Fin p → F2) → ℝ)
    (hexp : ∀ T : MatrixSpace p q,
      f T =
        (∑ w : Fin q → F2, rowCoeff w * matrixCharacter (outerProduct u w) T) +
        ∑ x : Fin p → F2, columnCoeff x * matrixCharacter (outerProduct x v) T)
    (A : MatrixSpace p q) (hrow : ∀ w, A ≠ outerProduct u w)
    (hcolumn : ∀ x, A ≠ outerProduct x v) :
    matrixFourierCoeff f A = 0 := by
  have hfun : f = fun T =>
      (∑ w : Fin q → F2, rowCoeff w * matrixCharacter (outerProduct u w) T) +
      ∑ x : Fin p → F2, columnCoeff x * matrixCharacter (outerProduct x v) T := by
    funext T
    exact hexp T
  rw [hfun, matrixFourierCoeff_add, matrixFourierCoeff_sum, matrixFourierCoeff_sum]
  have hrowzero :
      (∑ w : Fin q → F2,
        matrixFourierCoeff (fun T => rowCoeff w * matrixCharacter (outerProduct u w) T) A) =
        0 := by
    apply Finset.sum_eq_zero
    intro w _
    rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
    rw [ite_eq_right (Ne.symm (hrow w))]
    ring
  have hcolumnzero :
      (∑ x : Fin p → F2,
        matrixFourierCoeff (fun T => columnCoeff x * matrixCharacter (outerProduct x v) T) A) =
        0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
    rw [ite_eq_right (Ne.symm (hcolumn x))]
    ring
  rw [hrowzero, hcolumnzero, add_zero]

/-- Every generalized cross has no Fourier coefficient outside one row and one column ruling. -/
theorem Cross.exists_rulings_fourierCoeff_eq_zero {p q : ℕ} (G : Cross p q) :
    ∃ (u : Fin p → F2) (v : Fin q → F2),
      ∀ A : MatrixSpace p q,
        (∀ w, A ≠ outerProduct u w) →
        (∀ x, A ≠ outerProduct x v) →
        matrixFourierCoeff (fun T => ((G T : Sign) : ℝ)) A = 0 := by
  rcases G.exists_twoRuling_fourierExpansion with ⟨u, v, rowCoeff, columnCoeff, hexp⟩
  refine ⟨u, v, ?_⟩
  intro A hrow hcolumn
  exact matrixFourierCoeff_eq_zero_of_twoRuling_expansion
    (fun T => ((G T : Sign) : ℝ)) u v rowCoeff columnCoeff hexp A hrow hcolumn

end
end Grassmann.BilinearForms
