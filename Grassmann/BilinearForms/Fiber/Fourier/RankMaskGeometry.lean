import ForMathlib.LinearAlgebra.MatrixRowUpdate
import Grassmann.BilinearForms.Fiber.Fourier.TensorProjectionEnergy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Exact low-rank exceptional fibers of injective binary row perturbations. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- All rows except the row allowed to change in a gauge perturbation. -/
def matrixOtherRowSpan {m n : ℕ} (M : Matrix (Fin m) (Fin n) F2) (i : Fin m) :
    Submodule F2 (Fin n → F2) :=
  Submodule.span F2 {v | ∃ j, j ≠ i ∧ M j = v}

/-- The updated row space is the fixed row space plus its one actual new row. -/
theorem matrix_update_rowSpan {m n : ℕ} (M : Matrix (Fin m) (Fin n) F2) (i : Fin m)
    (v : Fin n → F2) :
    Submodule.span F2 (Set.range (Matrix.row (Matrix.updateRow M i v))) =
      matrixOtherRowSpan M i ⊔ Submodule.span F2 {v} := by
  exact M.rowSpan_updateRow i v

/-- A high-rank binary matrix has at most `2^d` low-rank parameters in any
injective affine perturbation of one row. -/
theorem matrix_rowUpdate_bad_card_le {m n r d : ℕ} (M : Matrix (Fin m) (Fin n) F2)
    (i : Fin m) (L : (Fin r → F2) →ₗ[F2] (Fin n → F2))
    (hL : Function.Injective L) (hM : d < M.rank) :
    Fintype.card {z : Fin r → F2 //
      Matrix.rank (Matrix.updateRow M i (M i + L z)) ≤ d} ≤ 2 ^ d := by
  simpa [F2, Nat.card_eq_fintype_card] using M.natCard_rankUpdateFiber_le i hM (M i) L hL

/-- At most `2^d` coordinate-gauge parameters lower the first flattening
below a threshold that the original tensor strictly exceeds. -/
theorem tensor_coordinateGauge_badU_card_le {p q r d : ℕ}
    (T : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hT : d < (tensorFlattenU p q r T).rank) :
    (Finset.univ.filter (fun z : Fin r → F2 =>
      (tensorFlattenU p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z)).rank ≤ d)).card
        ≤ 2 ^ d := by
  let L : (Fin r → F2) →ₗ[F2] (Fin (q * r) → F2) :=
    { toFun := fun z n => if (finProdFinEquiv.symm n).1 = j then
        z (finProdFinEquiv.symm n).2 else 0
      map_add' := by intros; ext n; simp; split <;> rfl
      map_smul' := by intros; ext n; simp }
  have hL : Function.Injective L := by
    intro z w h
    funext k
    have hv := congrFun h (finProdFinEquiv (j, k))
    change (if (finProdFinEquiv.symm (finProdFinEquiv (_, k))).1 = _ then
      z (finProdFinEquiv.symm (finProdFinEquiv (_, k))).2 else 0) =
      (if (finProdFinEquiv.symm (finProdFinEquiv (_, k))).1 = _ then
      w (finProdFinEquiv.symm (finProdFinEquiv (_, k))).2 else 0) at hv
    simp only [Equiv.symm_apply_apply, ite_true] at hv
    exact hv
  have heq (z : Fin r → F2) :
      tensorFlattenU p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z) =
        Matrix.updateRow (tensorFlattenU p q r T) i
          ((tensorFlattenU p q r T) i + L z) := by
    ext u n
    rw [Matrix.updateRow_apply]
    change T u (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 +
      (Pi.single i (1 : F2) : Fin p → F2) u * (Pi.single j (1 : F2) : Fin q → F2) (finProdFinEquiv.symm n).1 *
        z (finProdFinEquiv.symm n).2 =
      if u = i then T i (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 +
        (if (finProdFinEquiv.symm n).1 = j then z (finProdFinEquiv.symm n).2 else 0)
      else T u (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
    by_cases hu : u = i <;> simp [hu, Pi.single_apply, eq_comm]
  have hc := matrix_rowUpdate_bad_card_le (tensorFlattenU p q r T) i L hL hT
  rw [Fintype.card_subtype] at hc
  simp_rw [heq]
  exact hc

/-- The same coordinate gauge has at most `2^d` exceptional second cuts. -/
theorem tensor_coordinateGauge_badV_card_le {p q r d : ℕ}
    (T : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hT : d < (tensorFlattenV p q r T).rank) :
    (Finset.univ.filter (fun z : Fin r → F2 =>
      (tensorFlattenV p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z)).rank ≤ d)).card
        ≤ 2 ^ d := by
  let L : (Fin r → F2) →ₗ[F2] (Fin (p * r) → F2) :=
    { toFun := fun z n => if (finProdFinEquiv.symm n).1 = i then
        z (finProdFinEquiv.symm n).2 else 0
      map_add' := by intros; ext n; simp; split <;> rfl
      map_smul' := by intros; ext n; simp }
  have hL : Function.Injective L := by
    intro z w h
    funext k
    have hv := congrFun h (finProdFinEquiv (i, k))
    change (if (finProdFinEquiv.symm (finProdFinEquiv (_, k))).1 = _ then
      z (finProdFinEquiv.symm (finProdFinEquiv (_, k))).2 else 0) =
      (if (finProdFinEquiv.symm (finProdFinEquiv (_, k))).1 = _ then
      w (finProdFinEquiv.symm (finProdFinEquiv (_, k))).2 else 0) at hv
    simp only [Equiv.symm_apply_apply, ite_true] at hv
    exact hv
  have heq (z : Fin r → F2) :
      tensorFlattenV p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z) =
        Matrix.updateRow (tensorFlattenV p q r T) j
          ((tensorFlattenV p q r T) j + L z) := by
    ext u n
    rw [Matrix.updateRow_apply]
    change T (finProdFinEquiv.symm n).1 u (finProdFinEquiv.symm n).2 +
      (Pi.single i (1 : F2) : Fin p → F2) (finProdFinEquiv.symm n).1 * (Pi.single j (1 : F2) : Fin q → F2) u *
        z (finProdFinEquiv.symm n).2 =
      if u = j then T (finProdFinEquiv.symm n).1 j (finProdFinEquiv.symm n).2 +
        (if (finProdFinEquiv.symm n).1 = i then z (finProdFinEquiv.symm n).2 else 0)
      else T (finProdFinEquiv.symm n).1 u (finProdFinEquiv.symm n).2
    by_cases hu : u = j <;> simp [hu, Pi.single_apply, eq_comm]
  have hc := matrix_rowUpdate_bad_card_le (tensorFlattenV p q r T) j L hL hT
  rw [Fintype.card_subtype] at hc
  simp_rw [heq]
  exact hc

/-- The third cut is an injective update of the actual `(i,j)` tensor row. -/
theorem tensor_coordinateGauge_badUV_card_le {p q r d : ℕ}
    (T : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hT : d < (tensorFlattenUV p q r T).rank) :
    (Finset.univ.filter (fun z : Fin r → F2 =>
      (tensorFlattenUV p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z)).rank ≤ d)).card
        ≤ 2 ^ d := by
  have heq (z : Fin r → F2) :
      tensorFlattenUV p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z) =
        Matrix.updateRow (tensorFlattenUV p q r T) (finProdFinEquiv (i, j))
          ((tensorFlattenUV p q r T) (finProdFinEquiv (i, j)) + z) := by
    ext u k
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective u
    simp only [tensorFlattenUV_apply, Matrix.updateRow_apply,
      Equiv.symm_apply_apply, Pi.add_apply, pureTensor,
      Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp [ha, hb]
  have hc := matrix_rowUpdate_bad_card_le (tensorFlattenUV p q r T)
    (finProdFinEquiv (i, j)) LinearMap.id Function.injective_id hT
  rw [Fintype.card_subtype] at hc
  simp_rw [heq]
  exact hc

/-- The actual simultaneous high-flattening mask has at most `3*2^d` holes
along a coordinate tensor gauge through any tensor starting above the threshold. -/
theorem tensor_coordinateGauge_bad_card_le {p q r d : ℕ}
    (T : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hU : d < (tensorFlattenU p q r T).rank)
    (hV : d < (tensorFlattenV p q r T).rank)
    (hUV : d < (tensorFlattenUV p q r T).rank) :
    (Finset.univ.filter (fun z : Fin r → F2 =>
      (tensorFlattenU p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z)).rank ≤ d ∨
      (tensorFlattenV p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z)).rank ≤ d ∨
      (tensorFlattenUV p q r (T + pureTensor (Pi.single i 1) (Pi.single j 1) z)).rank ≤ d)).card
        ≤ 3 * 2 ^ d := by
  have hcU := tensor_coordinateGauge_badU_card_le T i j hU
  have hcV := tensor_coordinateGauge_badV_card_le T i j hV
  have hcUV := tensor_coordinateGauge_badUV_card_le T i j hUV
  rw [Finset.filter_or, Finset.filter_or]
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add hcU ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hcV hcUV))).trans_eq (by omega))

end Grassmann.BilinearForms
