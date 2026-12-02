import UniqueGames.LinearAlgebraF2.SubmoduleLineIntersection
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Splitting off one distinguished generator

For generators `ys : Fin K → V` of an `F2`-vector space and a distinguished index `i0`,
`span (range ys)` is contained in the join of the line `span {ys i0}` and the span `restSpan ys i0`
of the remaining generators.  Consequently, if a linear map `L` kills `ys i0` and is injective on
`restSpan ys i0`, then the kernel of `L` meets any subspace of `span (range ys)` inside the line
`span {ys i0}` (`inter_ker_le_span_singleton_of_generator_split`).
-/

namespace UniqueGames
section
namespace GeneratorSplit
open Boolean

/-- The span of all generators except the distinguished index `i0`. -/
def restSpan
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (i0 : Fin K) : Submodule F2 V :=
  Submodule.span F2 (Set.range fun j : {j : Fin K // j ≠ i0} => ys j.1)

/-- The span of all generators lies in the join of the distinguished line and the span of the
others. -/
theorem span_range_le_sup_span_singleton_span_rest
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (i0 : Fin K) :
    Submodule.span F2 (Set.range ys)
      ≤
    Submodule.span F2 ({ys i0} : Set V) ⊔
      restSpan ys i0 := by
  refine Submodule.span_le.mpr ?_
  intro x hx
  rcases hx with ⟨i, rfl⟩
  by_cases hi : i = i0
  · exact Submodule.mem_sup.mpr
      ⟨ys i, Submodule.subset_span (by simp [hi]), 0, by simp [restSpan], by simp⟩
  · have hrest : ys i ∈ restSpan ys i0 := by
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨0, by simp, ys i, hrest, by simp⟩

/-- **Generator splitting.**  If `T ≤ span (range ys)`, `L (ys i0) = 0` and `L` is injective on
`restSpan ys i0`, then `T ⊓ ker L ≤ span {ys i0}`. -/
theorem inter_ker_le_span_singleton_of_generator_split
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (T : Submodule F2 V)
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (i0 : Fin K)
    (hT : T ≤ Submodule.span F2 (Set.range ys))
    (hy0 : L (ys i0) = 0)
    (hInj :
      Function.Injective
        (fun x : restSpan ys i0 => L x)) :
    T ⊓ LinearMap.ker L ≤ Submodule.span F2 ({ys i0} : Set V) := by
  have hsplit :
      Submodule.span F2 (Set.range ys) ≤
        Submodule.span F2 ({ys i0} : Set V) ⊔ restSpan ys i0 :=
    span_range_le_sup_span_singleton_span_rest (ys := ys) (i0 := i0)
  have hT' : T ≤ Submodule.span F2 ({ys i0} : Set V) ⊔ restSpan ys i0 := le_trans hT hsplit
  exact UniqueGames.inter_ker_le_span_singleton_of_le_sup_and_injective_restrict
    T (restSpan ys i0) L (ys i0) hT' hy0 hInj

end GeneratorSplit
end
end UniqueGames
