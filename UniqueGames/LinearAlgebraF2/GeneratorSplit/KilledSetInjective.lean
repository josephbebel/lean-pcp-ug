import UniqueGames.LinearAlgebraF2.GeneratorSplit.KilledSet
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Injectivity on the surviving span for a finite killed set

This file is the finite killed-set analogue of
`UniqueGames.LinearAlgebraF2.GeneratorSplit.Injective`. If the images under `L` of the generators
outside `S` are linearly independent, then `L` is injective on their span; combined with
`inter_ker_le_of_le_sup_of_le_ker_of_injective_restrict` this gives `T ⊓ ker L ≤ killedSpan ys S`
(`inter_ker_le_span_killed_of_generator_split_of_linearIndependent`).
-/

namespace UniqueGames
section
namespace GeneratorSplit
open Boolean

/-- The images `L (ys j)` of the generators with `j ∉ S`. -/
abbrev restImageFamilyFinset
    {V W : Type*} [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ} (L : V →ₗ[F2] W) (ys : Fin K → V) (S : Finset (Fin K)) :
    restFinsetIndex S → W :=
  fun j => L (ys j.1)

/-- The generators `ys j`, `j ∉ S`, viewed as elements of their span `restSpanFinset ys S`. -/
noncomputable def restSubtypeFamilyFinset
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    restFinsetIndex S → restSpanFinset ys S :=
  fun j => ⟨ys j.1, Submodule.subset_span ⟨j, rfl⟩⟩

/-- The restriction of `L` to the span `restSpanFinset ys S`. -/
noncomputable def restRestrictMapFinset
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ} (L : V →ₗ[F2] W) (ys : Fin K → V) (S : Finset (Fin K)) :
    restSpanFinset ys S →ₗ[F2] W :=
  L.comp (restSpanFinset ys S).subtype

theorem span_restSubtypeFamilyFinset_eq_top
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    Submodule.span F2 (Set.range (restSubtypeFamilyFinset ys S)) = ⊤ := by
  apply (Submodule.map_injective_of_injective
    (f := (restSpanFinset ys S).subtype)
    (show Function.Injective (restSpanFinset ys S).subtype from Subtype.coe_injective))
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
    exact ⟨restSubtypeFamilyFinset ys S j, ⟨j, rfl⟩, rfl⟩

theorem linearIndependent_restRestrictMapFinset_restSubtypeFamily
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ} (L : V →ₗ[F2] W) (ys : Fin K → V) (S : Finset (Fin K))
    (hLI : LinearIndependent F2 (restImageFamilyFinset L ys S)) :
    LinearIndependent F2 (restRestrictMapFinset L ys S ∘ restSubtypeFamilyFinset ys S) := by
  change LinearIndependent F2 (restImageFamilyFinset L ys S)
  exact hLI

theorem injective_restrict_restSpanFinset_of_linearIndependent
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (S : Finset (Fin K))
    (hLI : LinearIndependent F2 (restImageFamilyFinset L ys S)) :
    Function.Injective (restRestrictMapFinset L ys S) := by
  exact LinearMap.injective_of_linearIndependent
    (span_restSubtypeFamilyFinset_eq_top (ys := ys) (S := S))
    (linearIndependent_restRestrictMapFinset_restSubtypeFamily
      (L := L) (ys := ys) (S := S) hLI)

/-- If `T` lies in the span of `ys`, `L` kills every `ys i` with `i ∈ S`, and the images
`L (ys j)`, `j ∉ S`, are linearly independent, then `T ⊓ ker L ≤ killedSpan ys S`. -/
theorem inter_ker_le_span_killed_of_generator_split_of_linearIndependent
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (T : Submodule F2 V)
    (L : V →ₗ[F2] W)
    (ys : Fin K → V)
    (S : Finset (Fin K))
    (hT : T ≤ Submodule.span F2 (Set.range ys))
    (hKill : ∀ i : Fin K, i ∈ S → L (ys i) = 0)
    (hLI : LinearIndependent F2 (restImageFamilyFinset L ys S)) :
    T ⊓ LinearMap.ker L ≤ killedSpan ys S := by
  have hsplit :
      Submodule.span F2 (Set.range ys) ≤
        killedSpan ys S ⊔ restSpanFinset ys S :=
    span_range_le_sup_span_killed_span_rest (ys := ys) (S := S)
  have hT' : T ≤ killedSpan ys S ⊔ restSpanFinset ys S :=
    le_trans hT hsplit
  have hKill' : killedSpan ys S ≤ LinearMap.ker L :=
    killedSpan_le_ker_of_forall (L := L) (ys := ys) (S := S) hKill
  have hInj :
      Function.Injective (fun x : restSpanFinset ys S => L x) := by
    change Function.Injective (restRestrictMapFinset L ys S)
    exact injective_restrict_restSpanFinset_of_linearIndependent
      (L := L) (ys := ys) (S := S) hLI
  exact inter_ker_le_of_le_sup_of_le_ker_of_injective_restrict
    T (killedSpan ys S) (restSpanFinset ys S) L hT' hKill' hInj

end GeneratorSplit
end
end UniqueGames
