import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projection

/-!
# Counting complements of a submodule

A complement of a fixed submodule determines a projection onto it.
Relative to one chosen complement, such a projection is specified by
an arbitrary linear map from that complement to the fixed submodule.
-/

namespace ForMathlib

/-- Restrict the projection of a complement to a fixed reference complement. -/
noncomputable def complementsEquivLinearMaps
    {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (P Q : Submodule R E) (h : IsCompl P Q) :
    {T : Submodule R E // IsCompl P T} ≃ (Q →ₗ[R] P) :=
  P.isComplEquivProj.trans
    { toFun := fun f => f.1.comp Q.subtype
      invFun := fun g => ⟨LinearMap.ofIsCompl h LinearMap.id g, by intro p; simp⟩
      left_inv := fun f => Subtype.ext (LinearMap.ofIsCompl_eq h
        (fun p => (f.2 p).symm) (fun _ => rfl))
      right_inv := fun g => LinearMap.ext fun q => LinearMap.ofIsCompl_apply_right h q }

/-- A subspace of dimension `k` in a finite vector space of dimension
`n` has exactly `q ^ ((n - k) * k)` complements. -/
theorem natCard_complements
    {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [Module.Finite K E] (P : Submodule K E) :
    Nat.card {T : Submodule K E // IsCompl P T} =
      Nat.card K ^ ((Module.finrank K E - Module.finrank K P) * Module.finrank K P) := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  rw [Nat.card_congr (complementsEquivLinearMaps P Q hQ),
    Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]
  have hdim : Module.finrank K P + Module.finrank K Q = Module.finrank K E := by
    rw [← Module.finrank_prod]
    exact (P.prodEquivOfIsCompl Q hQ).finrank_eq
  have hQdim : Module.finrank K Q = Module.finrank K E - Module.finrank K P := by omega
  rw [hQdim]

end ForMathlib
