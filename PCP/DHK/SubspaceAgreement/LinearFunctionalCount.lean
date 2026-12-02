import PCP.DHK.HadLintest.Linearity
import PCP.LinearAlgebra.DualCounting

/-!
# Counting linear functionals on `F^m`

The linear functionals on the Hadamard ambient space `F^m` are in canonical bijection with their
coefficient vectors, so there are exactly `|F|^m` of them. This count is used in the random-filler
argument for the Hadamard linearity test of Dinur–Harsha–Kindler.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest

variable {F : Type*} [Field F] {m : ℕ}

/--
The linear equivalence between coefficient vectors and linear functionals on `F^m`: a vector
`a : F^m` represents the functional `x ↦ ∑ i, x_i a_i`.
-/
def hadAmbientDualEquiv (F : Type*) [Field F] (m : ℕ) :
    HadAmbient F m ≃ₗ[F] (HadAmbient F m →ₗ[F] F) :=
  PCP.FiniteLinearAlgebra.piDualEquiv (Fin m) F

@[simp]
theorem hadAmbientDualEquiv_apply_apply
    (a x : HadAmbient F m) :
    hadAmbientDualEquiv F m a x = ∑ i : Fin m, x i * a i := by
  exact PCP.FiniteLinearAlgebra.piDualEquiv_apply_apply (ι := Fin m) (F := F) a x

/-- The dual of `F^m` has the same finite cardinality as `F^m`. -/
theorem card_linearFunctional_eq_card_hadAmbient
    [Fintype F] [Fintype (HadAmbient F m →ₗ[F] F)] :
    Fintype.card (HadAmbient F m →ₗ[F] F) =
      Fintype.card (HadAmbient F m) := by
  exact PCP.FiniteLinearAlgebra.card_linearMap_eq_card_fun (ι := Fin m) (F := F)

omit [Field F] in
/-- The ambient Hadamard space `F^m` has cardinality `|F|^m`. -/
theorem card_hadAmbient [Fintype F] :
    Fintype.card (HadAmbient F m) = Fintype.card F ^ m := by
  exact PCP.FiniteLinearAlgebra.card_fin_fun (F := F) (m := m)

/-- There are exactly `|F|^m` linear functionals on `F^m`. -/
theorem card_linearFunctional_eq_field_pow
    [Fintype F] [Fintype (HadAmbient F m →ₗ[F] F)] :
    Fintype.card (HadAmbient F m →ₗ[F] F) = Fintype.card F ^ m := by
  exact PCP.FiniteLinearAlgebra.card_linearMap_fin_fun_eq_field_pow (F := F) (m := m)

end HadLintest

end

end PCP.DHK
