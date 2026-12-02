import UniqueGames.LinearAlgebraF2.GeneratorSplit.LeftInverse

/-!
# Generator-split theorems with a finite killed set

This file generalizes the single-generator splitting theorems of the modules
`UniqueGames.LinearAlgebraF2.GeneratorSplit.Basic`, `...GeneratorSplit.LeftInverse` and
`...GeneratorSplit.Separators`. Instead of isolating one generator killed by `L`, a finite set
`S` of generators is killed, and `T ⊓ ker L` is bounded by the span of `ys` on `S`, provided `L`
has a left inverse (or a separating family of functionals) on the remaining generators.

## Main results
* `inter_ker_le_span_killed_of_generator_split_of_leftInverse`
* `inter_ker_le_span_killed_of_generator_split_of_separators`
-/

namespace UniqueGames
section
namespace GeneratorSplit
open Boolean

/-- The indices in the killed set `S`. -/
abbrev killedIndex {K : ℕ} (S : Finset (Fin K)) := {i : Fin K // i ∈ S}

/-- The indices outside the killed set `S`. -/
abbrev restFinsetIndex {K : ℕ} (S : Finset (Fin K)) := {i : Fin K // i ∉ S}

/-- The span of the killed generators `ys i`, `i ∈ S`. -/
def killedSpan
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) : Submodule F2 V :=
  Submodule.span F2 ((↑S : Set (Fin K)).image ys)

/-- The span of the remaining generators `ys j`, `j ∉ S`. -/
def restSpanFinset
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) : Submodule F2 V :=
  Submodule.span F2 (Set.range fun j : restFinsetIndex S => ys j.1)

/-- If `T ≤ Ukill ⊔ Urest`, `L` kills `Ukill`, and `L` is injective on `Urest`, then
`T ⊓ ker L ≤ Ukill`. -/
theorem inter_ker_le_of_le_sup_of_le_ker_of_injective_restrict
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    (T Ukill Urest : Submodule F2 V)
    (L : V →ₗ[F2] W)
    (hT : T ≤ Ukill ⊔ Urest)
    (hKill : Ukill ≤ LinearMap.ker L)
    (hInj : Function.Injective fun x : Urest => L x) :
    T ⊓ LinearMap.ker L ≤ Ukill := by
  intro x hx
  rcases Submodule.mem_sup.mp (hT hx.1) with ⟨a, ha, b, hb, hab⟩
  have hLa : L a = 0 := by
    simpa [LinearMap.mem_ker] using hKill ha
  have hLx : L x = 0 := by
    simpa [LinearMap.mem_ker] using hx.2
  have hLb : L b = 0 := by
    rw [← hab, LinearMap.map_add, hLa, zero_add] at hLx
    exact hLx
  have hb0 : b = 0 := by
    have hEq : (fun x : Urest => L x) ⟨b, hb⟩ = (fun x : Urest => L x) 0 := by
      simpa using hLb
    exact congrArg Subtype.val (hInj hEq)
  rw [← hab, hb0, add_zero]
  exact ha

theorem span_range_le_sup_span_killed_span_rest
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (S : Finset (Fin K)) :
    Submodule.span F2 (Set.range ys) ≤
      killedSpan ys S ⊔ restSpanFinset ys S := by
  refine Submodule.span_le.mpr ?_
  intro x hx
  rcases hx with ⟨i, rfl⟩
  by_cases hi : i ∈ S
  · exact Submodule.mem_sup.mpr
      ⟨ys i, Submodule.subset_span ⟨i, hi, rfl⟩, 0, by simp [restSpanFinset], by simp⟩
  · have hrest : ys i ∈ restSpanFinset ys S := by
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨0, by simp, ys i, hrest, by simp⟩

theorem killedSpan_le_ker_of_forall
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (S : Finset (Fin K))
    (hKill : ∀ i : Fin K, i ∈ S → L (ys i) = 0) :
    killedSpan ys S ≤ LinearMap.ker L := by
  refine Submodule.span_le.mpr ?_
  intro x hx
  rcases hx with ⟨i, hiS, rfl⟩
  simpa [LinearMap.mem_ker] using hKill i hiS

theorem leftInverse_on_restSpanFinset_of_eq_on_generators
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W) (R : W →ₗ[F2] V)
    (ys : Fin K → V) (S : Finset (Fin K))
    (hgen : ∀ j : restFinsetIndex S, R (L (ys j.1)) = ys j.1) :
    ∀ x ∈ restSpanFinset ys S, R (L x) = x := by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases hz with ⟨j, rfl⟩
    exact hgen j
  · simp
  · intro x y _ _ hx hy
    simp [LinearMap.map_add, hx, hy]
  · intro a x _ hx
    simp [hx]

theorem injective_restrict_restSpanFinset_of_leftInverse_on_generators
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W) (R : W →ₗ[F2] V)
    (ys : Fin K → V) (S : Finset (Fin K))
    (hgen : ∀ j : restFinsetIndex S, R (L (ys j.1)) = ys j.1) :
    Function.Injective (fun x : restSpanFinset ys S => L x) := by
  intro x y hxy
  have hxid := leftInverse_on_restSpanFinset_of_eq_on_generators
    (L := L) (R := R) (ys := ys) (S := S) hgen x.1 x.2
  have hyid := leftInverse_on_restSpanFinset_of_eq_on_generators
    (L := L) (R := R) (ys := ys) (S := S) hgen y.1 y.2
  change L x.1 = L y.1 at hxy
  have hR : R (L x.1) = R (L y.1) := congrArg R hxy
  apply Subtype.ext
  simpa using hxid.symm.trans (hR.trans hyid)

/-- The linear map `z ↦ ∑_{j ∉ S} φ j z • ys j` from `W` to `V`, built from functionals `φ j`.
Under the separation hypothesis of `separatorLeftInverseFinset_apply_restGenerator` it inverts
`L` on the generators outside `S`. -/
def separatorLeftInverseFinset
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (ys : Fin K → V) (S : Finset (Fin K))
    (φ : restFinsetIndex S → (W →ₗ[F2] F2)) :
    W →ₗ[F2] V where
  toFun z := ∑ j : restFinsetIndex S, (φ j z) • ys j.1
  map_add' z z' := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' a z := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [mul_smul]

theorem separatorLeftInverseFinset_apply_restGenerator
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (S : Finset (Fin K))
    (φ : restFinsetIndex S → (W →ₗ[F2] F2))
    (hSep :
      ∀ j k : restFinsetIndex S,
        φ j (L (ys k.1)) = if j.1 = k.1 then 1 else 0)
    (k : restFinsetIndex S) :
    separatorLeftInverseFinset (ys := ys) (S := S) φ (L (ys k.1)) = ys k.1 := by
  classical
  change (∑ j : restFinsetIndex S, (φ j (L (ys k.1))) • ys j.1) = ys k.1
  have hSep' : ∀ j : restFinsetIndex S, φ j (L (ys k.1)) = if j = k then 1 else 0 := by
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

/-- If `T` lies in the span of `ys`, `L` kills every `ys i` with `i ∈ S`, and `R ∘ L` fixes every
`ys j` with `j ∉ S`, then `T ⊓ ker L ≤ killedSpan ys S`. -/
theorem inter_ker_le_span_killed_of_generator_split_of_leftInverse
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
    (R : W →ₗ[F2] V)
    (hgen : ∀ j : restFinsetIndex S, R (L (ys j.1)) = ys j.1) :
    T ⊓ LinearMap.ker L ≤ killedSpan ys S := by
  have hsplit :
      Submodule.span F2 (Set.range ys) ≤
        killedSpan ys S ⊔ restSpanFinset ys S :=
    span_range_le_sup_span_killed_span_rest (ys := ys) (S := S)
  have hT' : T ≤ killedSpan ys S ⊔ restSpanFinset ys S := le_trans hT hsplit
  have hKill' : killedSpan ys S ≤ LinearMap.ker L :=
    killedSpan_le_ker_of_forall (L := L) (ys := ys) (S := S) hKill
  have hInj :
      Function.Injective (fun x : restSpanFinset ys S => L x) :=
    injective_restrict_restSpanFinset_of_leftInverse_on_generators
      (L := L) (R := R) (ys := ys) (S := S) hgen
  exact inter_ker_le_of_le_sup_of_le_ker_of_injective_restrict
    T (killedSpan ys S) (restSpanFinset ys S) L hT' hKill' hInj

/-- Version of `inter_ker_le_span_killed_of_generator_split_of_leftInverse` in which the left
inverse is built from functionals `φ j` with `φ j (L (ys k)) = δ_{jk}` for `j, k ∉ S`. -/
theorem inter_ker_le_span_killed_of_generator_split_of_separators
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
    (φ : restFinsetIndex S → (W →ₗ[F2] F2))
    (hSep :
      ∀ j k : restFinsetIndex S,
        φ j (L (ys k.1)) = if j.1 = k.1 then 1 else 0) :
    T ⊓ LinearMap.ker L ≤ killedSpan ys S := by
  let R : W →ₗ[F2] V := separatorLeftInverseFinset (ys := ys) (S := S) φ
  have hgen : ∀ j : restFinsetIndex S, R (L (ys j.1)) = ys j.1 := by
    intro j
    exact separatorLeftInverseFinset_apply_restGenerator
      (L := L) (ys := ys) (S := S) (φ := φ) hSep j
  exact inter_ker_le_span_killed_of_generator_split_of_leftInverse
    (T := T) (L := L) (ys := ys) (S := S) hT hKill R hgen

end GeneratorSplit
end
end UniqueGames
