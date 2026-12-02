import Mathlib.LinearAlgebra.Prod

/-!
# The sum of disjoint submodules

Addition identifies the product of two disjoint submodules with their
join in the ambient module.
-/

namespace ForMathlib

/-- The internal sum of disjoint submodules is linearly equivalent to their product. -/
noncomputable def prodEquivSupOfDisjoint
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S T : Submodule R M) (h : Disjoint S T) : (S × T) ≃ₗ[R] (S ⊔ T : Submodule R M) := by
  let add := S.subtype.coprod T.subtype
  have hdis : Disjoint (LinearMap.range S.subtype) (LinearMap.range T.subtype) := by
    simpa only [Submodule.range_subtype] using h
  have hinj : Function.Injective add := by
    change Function.Injective (S.subtype.coprod T.subtype)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ hdis,
      Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
  have hrange : LinearMap.range add = S ⊔ T := by
    change LinearMap.range (S.subtype.coprod T.subtype) = S ⊔ T
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  exact (LinearEquiv.ofInjective add hinj).trans (LinearEquiv.ofEq _ _ hrange)

end ForMathlib
