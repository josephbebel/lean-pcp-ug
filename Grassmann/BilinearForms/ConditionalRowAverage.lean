import UniqueGames.Walk.SumChiDotPairing
import Grassmann.BilinearForms.RulingMarginals
import Probability.Average.Lemmas

/-!
# Conditional averages on row-readout fibers

First facts for identifying row rulings by conditional expectation. For a nonzero row direction
`u`, the row readout `T ↦ uᵀ T` is a surjective linear map `F₂^{p×q} → F₂^q`. The characters of
the `u`-ruling (the rank-one frequencies `u wᵀ`) are constant on each fiber `uᵀ T = z`, with value
`(-1)^{w · z}`, and every centered row-ruling marginal `rowRulingMarginal f u` has uniform mean
zero.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators


/-- The row readout as a linear map on matrix space. -/
def rowReadoutLinear {p q : ℕ} (u : Fin p → F2) :
    MatrixSpace p q →ₗ[F2] (Fin q → F2) where
  toFun := rowReadout u
  map_add' T S := by
    ext j
    simp [rowReadout, Matrix.vecMul, dotProduct, Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    ext j
    simp [rowReadout, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]

@[simp] theorem rowReadoutLinear_apply {p q : ℕ} (u : Fin p → F2)
    (T : MatrixSpace p q) :
    rowReadoutLinear u T = rowReadout u T := by
  rfl

/-- A matrix supported on one row. -/
def singleRowMatrix {p q : ℕ} (i : Fin p) (z : Fin q → F2) : MatrixSpace p q :=
  fun i' j => if i' = i then z j else 0

theorem rowReadout_singleRowMatrix {p q : ℕ} (u : Fin p → F2) (i : Fin p)
    (hi : u i = 1) (z : Fin q → F2) :
    rowReadout u (singleRowMatrix i z) = z := by
  funext j
  simp only [rowReadout_apply, singleRowMatrix, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp [hi]

/-- Every nonzero row direction gives a surjective readout map. -/
theorem rowReadoutLinear_surjective {p q : ℕ} {u : Fin p → F2} (hu : u ≠ 0) :
    Function.Surjective (rowReadoutLinear (q := q) u) := by
  rcases exists_apply_eq_one_of_ne_zero hu with ⟨i, hi⟩
  intro z
  exact ⟨singleRowMatrix i z, rowReadout_singleRowMatrix u i hi z⟩

/-- Uniform conditional average over the finite fiber `uᵀ T = z`. -/
def conditionalRowAverage {p q : ℕ} (u : Fin p → F2) (f : MatrixSpace p q → ℝ)
    (z : Fin q → F2) : ℝ :=
  Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u T = z} => f T.1)

/-- The character of `u wᵀ` is constant on every fiber `uᵀ T = z`: its conditional average there
is `(-1)^{w · z}`. -/
theorem conditionalRowAverage_matrixCharacter_outerProduct {p q : ℕ}
    (u : Fin p → F2) (hu : u ≠ 0) (w : Fin q → F2) (z : Fin q → F2) :
    conditionalRowAverage u (matrixCharacter (outerProduct u w)) z =
      f2Sign (dotProduct w z) := by
  let T₀ : MatrixSpace p q := Classical.choose (rowReadoutLinear_surjective (q := q) hu z)
  have hT₀ : rowReadout u T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) hu z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout u T = z} := ⟨T₀, hT₀⟩
  have : Nonempty {T : MatrixSpace p q // rowReadout u T = z} := ⟨fiberPoint⟩
  unfold conditionalRowAverage
  calc
    Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u T = z} =>
        matrixCharacter (outerProduct u w) T.1) =
        Probability.avg (fun _ : {T : MatrixSpace p q // rowReadout u T = z} =>
          f2Sign (dotProduct w z)) := by
      apply Probability.avg_eq_of_const
      intro T
      rw [matrixCharacter_outerProduct, T.2]
    _ = f2Sign (dotProduct w z) := Probability.avg_const _

/-- Every nontrivial Walsh character on a binary vector space has mean zero. -/
theorem avg_f2Sign_dotProduct_eq_zero {q : ℕ} (w : Fin q → F2) (hw : w ≠ 0) :
    Probability.avg (fun z : Fin q → F2 => f2Sign (dotProduct w z)) = 0 := by
  unfold Probability.avg
  have hsum := Boolean.sum_chi_eq_zero_of_ne_zero
    (B := UniqueGames.dotPairing (ι := Fin q))
    UniqueGames.dotPairing_flip_nondegenerate hw
  have hsum' : (∑ z : Fin q → F2, f2Sign (dotProduct w z)) = 0 := by
    calc
      (∑ z : Fin q → F2, f2Sign (dotProduct w z)) =
          ∑ z : Fin q → F2,
            Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) z w := by
        apply Finset.sum_congr rfl
        intro z _
        change f2Sign (UniqueGames.dot w z) = f2Sign (UniqueGames.dot z w)
        rw [UniqueGames.dot_comm]
      _ = 0 := hsum
  rw [hsum']
  simp

/-- Each centered row-ruling marginal has uniform mean zero. -/
theorem avg_rowRulingMarginal_eq_zero {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (u : NonzeroVector p) :
    Probability.avg (rowRulingMarginal f u) = 0 := by
  unfold rowRulingMarginal
  rw [Probability.avg_sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  calc
    Probability.avg (fun z : Fin q → F2 =>
        matrixFourierCoeff f (outerProduct u.1 w.1) * f2Sign (dotProduct w.1 z)) =
        matrixFourierCoeff f (outerProduct u.1 w.1) *
          Probability.avg (fun z : Fin q → F2 => f2Sign (dotProduct w.1 z)) := by
      rw [Probability.avg_mul_left]
    _ = 0 := by
      rw [avg_f2Sign_dotProduct_eq_zero w.1 w.2]
      ring

end
end Grassmann.BilinearForms
