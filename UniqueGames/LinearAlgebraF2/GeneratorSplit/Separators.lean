import UniqueGames.LinearAlgebraF2.GeneratorSplit.LeftInverse

/-!
# Generator-split theorems from separator functionals

Given functionals `φ j` on `W` that separate the images `L (ys k)` of the generators other than
`i0` (`φ j (L (ys k)) = δ_{jk}`), the map `z ↦ ∑ j, φ j z • ys j` is a left inverse of `L` on
those generators. Combined with
`inter_ker_le_span_singleton_of_generator_split_of_leftInverse` this bounds `T ⊓ ker L` by the
line spanned by `ys i0`.
-/

namespace UniqueGames
section
namespace GeneratorSplit
open Boolean

/-- The linear map `z ↦ ∑_{j ≠ i0} φ j z • ys j` from `W` to `V`, built from functionals `φ j`.
Under the separation hypothesis of `separatorLeftInverse_apply_restGenerator` it inverts `L`
on the generators `ys j`, `j ≠ i0`. -/
def separatorLeftInverse
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (ys : Fin K → V) (i0 : Fin K)
    (φ : restIndex i0 → (W →ₗ[F2] F2)) :
    W →ₗ[F2] V where
  toFun z := ∑ j : restIndex i0, (φ j z) • ys j.1
  map_add' z z' := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' a z := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [mul_smul]

theorem separatorLeftInverse_apply_restGenerator
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (i0 : Fin K)
    (φ : restIndex i0 → (W →ₗ[F2] F2))
    (hSep :
      ∀ j k : restIndex i0,
        φ j (L (ys k.1)) = if j.1 = k.1 then 1 else 0)
    (k : restIndex i0) :
    separatorLeftInverse (ys := ys) (i0 := i0) φ (L (ys k.1)) = ys k.1 := by
  classical
  change (∑ j : restIndex i0, (φ j (L (ys k.1))) • ys j.1) = ys k.1
  have hSep' : ∀ j : restIndex i0, φ j (L (ys k.1)) = if j = k then 1 else 0 := by
    intro j
    by_cases h : j = k
    · simpa [h] using hSep k k
    · have hne : j.1 ≠ k.1 := by
        intro hval
        apply h
        exact Subtype.ext hval
      simp [hSep, h, hne]
  rw [Finset.sum_eq_single k]
  · simp [hSep']
  · intro j _ hj
    simp [hSep', hj]
  · intro hk
    simp at hk

/-- If `T` lies in the span of the generators `ys`, `L` kills `ys i0`, and functionals `φ j`
separate the images of the other generators, then `T ⊓ ker L ≤ span {ys i0}`. -/
theorem inter_ker_le_span_singleton_of_generator_split_of_separators
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (T : Submodule F2 V)
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (i0 : Fin K)
    (hT : T ≤ Submodule.span F2 (Set.range ys))
    (hy0 : L (ys i0) = 0)
    (φ : restIndex i0 → (W →ₗ[F2] F2))
    (hSep :
      ∀ j k : restIndex i0,
        φ j (L (ys k.1)) = if j.1 = k.1 then 1 else 0) :
    T ⊓ LinearMap.ker L ≤ Submodule.span F2 ({ys i0} : Set V) := by
  let R : W →ₗ[F2] V := separatorLeftInverse (ys := ys) (i0 := i0) φ
  have hgen : ∀ j : restIndex i0, R (L (ys j.1)) = ys j.1 := by
    intro j
    exact separatorLeftInverse_apply_restGenerator
      (L := L) (ys := ys) (i0 := i0) (φ := φ) hSep j
  exact inter_ker_le_span_singleton_of_generator_split_of_leftInverse
    (T := T) (L := L) (R := R) (ys := ys) (i0 := i0) hT hy0 hgen

end GeneratorSplit
end
end UniqueGames
