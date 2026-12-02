import Mathlib.LinearAlgebra.StdBasis

/-!
# Counting duals of finite coordinate spaces

The dual of a finite coordinate vector space `ι → F` is canonically equivalent
to the coordinate space itself by the standard basis.  This file records that
equivalence and the resulting count `|F|^m` of linear functionals on `F^m`.
-/

namespace PCP.FiniteLinearAlgebra

open scoped BigOperators

noncomputable section

variable {ι F : Type*} [Fintype ι] [Field F]

/--
The coefficient vector/linear-functional equivalence for a finite coordinate
space.  A vector `a : ι → F` represents the functional `x ↦ ∑ i, x_i a_i`.
-/
def piDualEquiv (ι F : Type*) [Fintype ι] [Field F] :
    (ι → F) ≃ₗ[F] ((ι → F) →ₗ[F] F) :=
  Module.piEquiv ι F F

@[simp]
theorem piDualEquiv_apply_apply
    (a x : ι → F) :
    piDualEquiv ι F a x = ∑ i : ι, x i * a i := by
  simpa [piDualEquiv] using
    (Module.piEquiv_apply_apply ι F F a x)

/-- The dual of a finite coordinate space has the same cardinality as the space. -/
theorem card_linearMap_eq_card_fun
    [Fintype F] [Fintype (ι → F)] [Fintype ((ι → F) →ₗ[F] F)] :
    Fintype.card ((ι → F) →ₗ[F] F) =
      Fintype.card (ι → F) := by
  exact (Fintype.card_congr (piDualEquiv ι F).toEquiv).symm

omit [Field F] in
/-- The coordinate space `F^m` has cardinality `|F|^m`. -/
theorem card_fin_fun [Fintype F] {m : ℕ} :
    Fintype.card (Fin m → F) = Fintype.card F ^ m := by
  simp

/-- There are exactly `|F|^m` linear functionals on `F^m`. -/
theorem card_linearMap_fin_fun_eq_field_pow
    [Fintype F] [Fintype ((Fin m → F) →ₗ[F] F)] :
    Fintype.card ((Fin m → F) →ₗ[F] F) = Fintype.card F ^ m := by
  rw [card_linearMap_eq_card_fun, card_fin_fun]

end

end PCP.FiniteLinearAlgebra
