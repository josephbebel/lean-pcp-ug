import UniqueGames.LinearAlgebraF2.GeneratorSplit.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Injectivity on the rest span from linear independence of images

For generators `ys : Fin K → V`, a distinguished index `i0` and an `F2`-linear map `L`, this file
shows that if the images `L (ys j)`, `j ≠ i0`, are linearly independent, then `L` is injective on
the span `restSpan ys i0` of those generators
(`injective_restrict_restSpan_of_linearIndependent`).
-/

namespace UniqueGames
section
namespace GeneratorSplit
open Boolean

/-- The indices other than the distinguished index `i0`. -/
abbrev restIndex {K : ℕ} (i0 : Fin K) := {j : Fin K // j ≠ i0}

/-- The generators `ys j` with `j ≠ i0`. -/
abbrev restFamily
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (i0 : Fin K) : restIndex i0 → V :=
  fun j => ys j.1

/-- The images `L (ys j)` of the generators with `j ≠ i0`. -/
abbrev restImageFamily
    {V W : Type*} [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ} (L : V →ₗ[F2] W) (ys : Fin K → V) (i0 : Fin K) : restIndex i0 → W :=
  fun j => L (ys j.1)

/-- The generators `ys j`, `j ≠ i0`, viewed as elements of their span `restSpan ys i0`. -/
noncomputable def restSubtypeFamily
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (i0 : Fin K) : restIndex i0 → restSpan ys i0 :=
  fun j => ⟨ys j.1, Submodule.subset_span ⟨j, rfl⟩⟩

/-- The restriction of `L` to the span `restSpan ys i0`. -/
noncomputable def restRestrictMap
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ} (L : V →ₗ[F2] W) (ys : Fin K → V) (i0 : Fin K) :
    restSpan ys i0 →ₗ[F2] W :=
  L.comp (restSpan ys i0).subtype

theorem span_restSubtypeFamily_eq_top
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (i0 : Fin K) :
    Submodule.span F2 (Set.range (restSubtypeFamily ys i0)) = ⊤ := by
  apply (Submodule.map_injective_of_injective
    (f := (restSpan ys i0).subtype) (show Function.Injective (restSpan ys i0).subtype from
      Subtype.coe_injective))
  rw [Submodule.map_span, Submodule.map_subtype_top]
  congr 1
  ext x
  constructor
  · intro hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases hy with ⟨j, rfl⟩
    exact ⟨j, rfl⟩
  · intro hx
    rcases hx with ⟨j, rfl⟩
    exact ⟨restSubtypeFamily ys i0 j, ⟨j, rfl⟩, rfl⟩

theorem linearIndependent_restRestrictMap_restSubtypeFamily
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ} (L : V →ₗ[F2] W) (ys : Fin K → V) (i0 : Fin K)
    (hLI : LinearIndependent F2 (restImageFamily L ys i0)) :
    LinearIndependent F2 (restRestrictMap L ys i0 ∘ restSubtypeFamily ys i0) := by
  exact hLI

/-- If the images `L (ys j)`, `j ≠ i0`, are linearly independent, then `L` is injective on
`restSpan ys i0`. -/
theorem injective_restrict_restSpan_of_linearIndependent
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (i0 : Fin K)
    (hLI : LinearIndependent F2 (restImageFamily L ys i0)) :
    Function.Injective (restRestrictMap L ys i0) := by
  exact LinearMap.injective_of_linearIndependent
    (span_restSubtypeFamily_eq_top (ys := ys) (i0 := i0))
    (linearIndependent_restRestrictMap_restSubtypeFamily (L := L) (ys := ys) (i0 := i0) hLI)

end GeneratorSplit
end
end UniqueGames
