import UniqueGames.LinearAlgebraF2.GeneratorSplit.Injective

/-!
# Generator splitting from a left inverse on the remaining generators

A linear map `R` with `R (L (ys j)) = ys j` for every generator `j ≠ i0` is a left inverse of `L` on
`restSpan ys i0`, so `L` is injective there.  This gives a variant of the generator-split kernel
bound `inter_ker_le_span_singleton_of_generator_split` with the left-inverse hypothesis in place of
injectivity.
-/

namespace UniqueGames
section
namespace GeneratorSplit
open Boolean

/-- A left inverse of `L` on the generators `ys j`, `j ≠ i0`, is a left inverse on their span. -/
theorem leftInverse_on_restSpan_of_eq_on_generators
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W) (R : W →ₗ[F2] V)
    (ys : Fin K → V) (i0 : Fin K)
    (hgen : ∀ j : restIndex i0, R (L (ys j.1)) = ys j.1) :
    ∀ x ∈ restSpan ys i0, R (L x) = x := by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases hz with ⟨j, rfl⟩
    exact hgen j
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro a x _ hx
    simp [map_smul, hx]

/-- A left inverse of `L` on the generators `ys j`, `j ≠ i0`, makes `L` injective on their span. -/
theorem injective_restrict_of_leftInverse_on_generators
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W) (R : W →ₗ[F2] V)
    (ys : Fin K → V) (i0 : Fin K)
    (hgen : ∀ j : restIndex i0, R (L (ys j.1)) = ys j.1) :
    Function.Injective (fun x : restSpan ys i0 => L x) := by
  intro x y hxy
  have hxid := leftInverse_on_restSpan_of_eq_on_generators
    (L := L) (R := R) (ys := ys) (i0 := i0) hgen x.1 x.2
  have hyid := leftInverse_on_restSpan_of_eq_on_generators
    (L := L) (R := R) (ys := ys) (i0 := i0) hgen y.1 y.2
  change L x.1 = L y.1 at hxy
  have hR : R (L x.1) = R (L y.1) := congrArg R hxy
  apply Subtype.ext
  simpa using hxid.symm.trans (hR.trans hyid)

/-- **Generator splitting via a left inverse.**  If `T ≤ span (range ys)`, `L (ys i0) = 0` and
`R (L (ys j)) = ys j` for every `j ≠ i0`, then `T ⊓ ker L ≤ span {ys i0}`. -/
theorem inter_ker_le_span_singleton_of_generator_split_of_leftInverse
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (T : Submodule F2 V)
    (L : V →ₗ[F2] W) (R : W →ₗ[F2] V)
    (ys : Fin K → V) (i0 : Fin K)
    (hT : T ≤ Submodule.span F2 (Set.range ys))
    (hy0 : L (ys i0) = 0)
    (hgen : ∀ j : restIndex i0, R (L (ys j.1)) = ys j.1) :
    T ⊓ LinearMap.ker L ≤ Submodule.span F2 ({ys i0} : Set V) := by
  exact inter_ker_le_span_singleton_of_generator_split
    (T := T) (L := L) (ys := ys) (i0 := i0) hT hy0
    (injective_restrict_of_leftInverse_on_generators
      (L := L) (R := R) (ys := ys) (i0 := i0) hgen)

end GeneratorSplit
end
end UniqueGames
