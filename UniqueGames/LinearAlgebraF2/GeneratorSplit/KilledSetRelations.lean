import UniqueGames.LinearAlgebraF2.GeneratorSplit.KilledSetInjective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite killed-set relations

Lemmas for describing the kernel through linear relations among the surviving generators: the
linear-combination map `(restFinsetIndex S → F2) → V` of the generators outside `S` has range
`restSpanFinset ys S`, the span of `ys` is the join of the killed and surviving spans, and for
linear maps `f`, `g` the image of `ker (g ∘ f)` under `f` is `range f ⊓ ker g`.
-/

namespace UniqueGames
section
namespace GeneratorSplit
open Boolean

/-- The linear map `c ↦ ∑_{j ∉ S} c j • ys j` sending coefficient vectors on the surviving
indices to the corresponding combination of generators. -/
noncomputable def restGeneratorLinearCombination
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    (restFinsetIndex S → F2) →ₗ[F2] V :=
  Fintype.linearCombination F2 (fun j : restFinsetIndex S => ys j.1)

@[simp] theorem range_restGeneratorLinearCombination
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    LinearMap.range (restGeneratorLinearCombination ys S) = restSpanFinset ys S := by
  rw [restGeneratorLinearCombination, restSpanFinset]
  exact Fintype.range_linearCombination F2 (fun j : restFinsetIndex S => ys j.1)

theorem killedSpan_le_span_range
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    killedSpan ys S ≤ Submodule.span F2 (Set.range ys) := by
  refine Submodule.span_mono ?_
  intro x hx
  rcases hx with ⟨i, -, rfl⟩
  exact ⟨i, rfl⟩

theorem restSpanFinset_le_span_range
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    restSpanFinset ys S ≤ Submodule.span F2 (Set.range ys) := by
  refine Submodule.span_mono ?_
  intro x hx
  rcases hx with ⟨i, rfl⟩
  exact ⟨i.1, rfl⟩

theorem span_range_eq_sup_span_killed_span_rest
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    Submodule.span F2 (Set.range ys) = killedSpan ys S ⊔ restSpanFinset ys S := by
  refine le_antisymm (span_range_le_sup_span_killed_span_rest (ys := ys) (S := S)) ?_
  rw [sup_le_iff]
  exact ⟨killedSpan_le_span_range (ys := ys) (S := S),
    restSpanFinset_le_span_range (ys := ys) (S := S)⟩

theorem map_ker_comp_eq_range_inf_ker
    {V W X : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    [AddCommGroup X] [Module F2 X]
    (f : V →ₗ[F2] W)
    (g : W →ₗ[F2] X) :
    (LinearMap.ker (g.comp f)).map f = LinearMap.range f ⊓ LinearMap.ker g := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, by
      simpa [LinearMap.mem_ker] using hy⟩
  · intro hx
    rcases hx.1 with ⟨y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    simpa [LinearMap.mem_ker] using hx.2

end GeneratorSplit
end
end UniqueGames
