import Boolean.FiniteGroup.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Intersecting with a complementary kernel

This file proves small linear-algebra lemmas over `F2`.  The basic one,
`inter_le_span_singleton_of_le_sup_and_inf_eq_bot`, says: if `T ≤ span {y} ⊔ U`, `y ∈ K` and
`U ⊓ K = ⊥`, then `T ⊓ K ≤ span {y}`.  It is specialized to `K = ker L` for a linear map `L`
injective on `U`, and to `U` the span of all but one generator `ys i0` of a space containing `T`
(`inter_ker_le_span_singleton_of_generator_split`).

Since a line over `F2` has at most two elements (`card_span_singleton_le_two`), each statement has
a cardinality corollary `Nat.card (T ⊓ K) ≤ 2`.
-/

namespace UniqueGames
section
open Boolean

/-- An element of the `F2`-line spanned by `y` is `0` or `y`. -/
lemma mem_span_singleton_F2_eq_zero_or_eq
    {V : Type*} [AddCommGroup V] [Module F2 V] {x y : V}
    (hx : x ∈ Submodule.span F2 ({y} : Set V)) :
    x = 0 ∨ x = y := by
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  have hcval : c.val = 0 ∨ c.val = 1 := by
    have hc : c.val < 2 := ZMod.val_lt c
    omega
  rcases hcval with h0 | h1
  · left
    rw [← ZMod.natCast_zmod_val c, h0]
    simp
  · right
    rw [← ZMod.natCast_zmod_val c, h1]
    simp

/-- If `T ≤ span {y} ⊔ U`, `y ∈ K` and `U ⊓ K = ⊥`, then `T ⊓ K ≤ span {y}`. -/
theorem inter_le_span_singleton_of_le_sup_and_inf_eq_bot
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (T U K : Submodule F2 V) (y : V)
    (hT : T ≤ Submodule.span F2 ({y} : Set V) ⊔ U)
    (hyK : y ∈ K)
    (hUK : U ⊓ K = ⊥) :
    T ⊓ K ≤ Submodule.span F2 ({y} : Set V) := by
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨hxT, hxK⟩
  rcases Submodule.mem_sup.mp (hT hxT) with ⟨a, ha, u, hu, hau⟩
  have hspanK : Submodule.span F2 ({y} : Set V) ≤ K := by
    refine Submodule.span_le.mpr ?_
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    simpa [hz] using hyK
  have haK : a ∈ K := hspanK ha
  have huK : u ∈ K := by
    have hxsub : x - a ∈ K := K.sub_mem hxK haK
    have hux : u = x - a := by
      have hsub := congrArg (fun z => z - a) hau
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    simpa [hux] using hxsub
  have hu0 : u = 0 := by
    have huBot : u ∈ (⊥ : Submodule F2 V) := by
      rw [← hUK]
      exact Submodule.mem_inf.mpr ⟨hu, huK⟩
    simpa using huBot
  have hxa : x = a := by
    simpa [hu0] using hau.symm
  simpa [hxa] using ha

/-- A linear map injective on `U` has kernel meeting `U` trivially. -/
theorem inf_ker_eq_bot_of_injective_restrict
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    (L : V →ₗ[F2] W) (U : Submodule F2 V)
    (hInj : Function.Injective fun x : U => L x) :
    U ⊓ LinearMap.ker L = ⊥ := by
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxU, hxK⟩
    have hx0 : (x : V) = 0 := by
      have hEq : L (⟨x, hxU⟩ : U) = L (0 : U) := by
        simp [show L x = 0 from hxK]
      exact congrArg Subtype.val (hInj hEq)
    simp [hx0]
  · exact bot_le

/-- If `T ≤ span {y} ⊔ U`, `L y = 0` and `L` is injective on `U`, then `T ⊓ ker L ≤ span {y}`. -/
theorem inter_ker_le_span_singleton_of_le_sup_and_injective_restrict
    {V W : Type*}
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    (T U : Submodule F2 V) (L : V →ₗ[F2] W) (y : V)
    (hT : T ≤ Submodule.span F2 ({y} : Set V) ⊔ U)
    (hyK : L y = 0)
    (hInj : Function.Injective fun x : U => L x) :
    T ⊓ LinearMap.ker L ≤ Submodule.span F2 ({y} : Set V) := by
  apply inter_le_span_singleton_of_le_sup_and_inf_eq_bot T U (LinearMap.ker L) y hT
  · exact hyK
  · exact inf_ker_eq_bot_of_injective_restrict L U hInj

/-- A line over `F2` has at most two elements. -/
theorem card_span_singleton_le_two
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (y : V) :
    Nat.card (↥(Submodule.span F2 ({y} : Set V))) ≤ 2 := by
  have hcov :
      (Submodule.span F2 ({y} : Set V) : Set V) ⊆ Set.insert 0 ({y} : Set V) := by
    intro x hx
    rcases mem_span_singleton_F2_eq_zero_or_eq hx with rfl | rfl
    · exact Set.mem_insert 0 ({y} : Set V)
    · exact Set.mem_insert_of_mem 0 (by simp)
  have : Finite ↑(Set.insert 0 ({y} : Set V)) := ((Set.finite_singleton y).insert 0).to_subtype
  let f : ↥(Submodule.span F2 ({y} : Set V)) → ↥(Set.insert 0 ({y} : Set V)) := fun x =>
    ⟨x.1, hcov x.2⟩
  have hf : Function.Injective f := by
    intro x x' h
    cases x
    cases x'
    cases h
    rfl
  calc
    Nat.card (↥(Submodule.span F2 ({y} : Set V))) ≤ Nat.card (↥(Set.insert 0 ({y} : Set V))) :=
      Nat.card_le_card_of_injective f hf
    _ = Set.ncard (Set.insert 0 ({y} : Set V)) := Nat.card_coe_set_eq _
    _ ≤ Set.ncard ({y} : Set V) + 1 := Set.ncard_insert_le 0 ({y} : Set V)
    _ = 2 := by simp

/-- Under the hypotheses of `inter_le_span_singleton_of_le_sup_and_inf_eq_bot`, `T ⊓ K` has at most
two elements. -/
theorem card_inter_le_two_of_le_sup_and_inf_eq_bot
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (T U K : Submodule F2 V) (y : V)
    (hT : T ≤ Submodule.span F2 ({y} : Set V) ⊔ U)
    (hyK : y ∈ K)
    (hUK : U ⊓ K = ⊥) :
    Nat.card (↥(T ⊓ K)) ≤ 2 := by
  have hinter :
      T ⊓ K ≤ Submodule.span F2 ({y} : Set V) :=
    inter_le_span_singleton_of_le_sup_and_inf_eq_bot T U K y hT hyK hUK
  let f : ↥(T ⊓ K) → ↥(Submodule.span F2 ({y} : Set V)) := fun x => ⟨x.1, hinter x.2⟩
  have hf : Function.Injective f := by
    intro x x' h
    cases x
    cases x'
    cases h
    rfl
  calc
    Nat.card (↥(T ⊓ K)) ≤ Nat.card (↥(Submodule.span F2 ({y} : Set V))) :=
      Nat.card_le_card_of_injective f hf
    _ ≤ 2 := card_span_singleton_le_two y

/-- Under the hypotheses of `inter_ker_le_span_singleton_of_le_sup_and_injective_restrict`,
`T ⊓ ker L` has at most two elements. -/
theorem card_inter_ker_le_two_of_le_sup_and_injective_restrict
    {V W : Type*}
    [AddCommGroup V] [Module F2 V] [Fintype V]
    [AddCommGroup W] [Module F2 W]
    (T U : Submodule F2 V) (L : V →ₗ[F2] W) (y : V)
    (hT : T ≤ Submodule.span F2 ({y} : Set V) ⊔ U)
    (hyK : L y = 0)
    (hInj : Function.Injective fun x : U => L x) :
    Nat.card (↥(T ⊓ LinearMap.ker L)) ≤ 2 := by
  exact card_inter_le_two_of_le_sup_and_inf_eq_bot T U (LinearMap.ker L) y hT hyK
    (inf_ker_eq_bot_of_injective_restrict L U hInj)

/-- The span of all generators lies in the join of the line `span {ys i0}` and the span of the
other generators. -/
theorem span_range_le_sup_span_singleton_span_rest
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K : ℕ} (ys : Fin K → V) (i0 : Fin K) :
    Submodule.span F2 (Set.range ys) ≤
      Submodule.span F2 ({ys i0} : Set V) ⊔
        Submodule.span F2 (Set.range fun j : {j : Fin K // j ≠ i0} => ys j.1) := by
  refine Submodule.span_le.mpr ?_
  intro x hx
  rcases hx with ⟨i, rfl⟩
  by_cases hi : i = i0
  · exact Submodule.mem_sup.mpr
      ⟨ys i, Submodule.subset_span (by simp [hi]), 0, by simp, by simp⟩
  · have hrest :
        ys i ∈ Submodule.span F2 (Set.range fun j : {j : Fin K // j ≠ i0} => ys j.1) := by
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨0, by simp, ys i, hrest, by simp⟩

/-- **Generator splitting.**  If `T ≤ span (range ys)`, `L (ys i0) = 0` and `L` is injective on the
span of the generators `ys j`, `j ≠ i0`, then `T ⊓ ker L ≤ span {ys i0}`. -/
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
        (fun x :
          Submodule.span F2 (Set.range fun j : {j : Fin K // j ≠ i0} => ys j.1) =>
            L x)) :
    T ⊓ LinearMap.ker L ≤ Submodule.span F2 ({ys i0} : Set V) := by
  let U :
      Submodule F2 V :=
    Submodule.span F2 (Set.range fun j : {j : Fin K // j ≠ i0} => ys j.1)
  have hsplit :
      Submodule.span F2 (Set.range ys) ≤ Submodule.span F2 ({ys i0} : Set V) ⊔ U := by
    simpa [U] using span_range_le_sup_span_singleton_span_rest (ys := ys) (i0 := i0)
  have hT' : T ≤ Submodule.span F2 ({ys i0} : Set V) ⊔ U := le_trans hT hsplit
  exact inter_ker_le_span_singleton_of_le_sup_and_injective_restrict T U L (ys i0) hT' hy0 hInj

/-- Under the hypotheses of `inter_ker_le_span_singleton_of_generator_split`, `T ⊓ ker L` has at
most two elements. -/
theorem card_inter_ker_le_two_of_generator_split
    {V W : Type*}
    [AddCommGroup V] [Module F2 V] [Fintype V]
    [AddCommGroup W] [Module F2 W]
    {K : ℕ}
    (T : Submodule F2 V)
    (L : V →ₗ[F2] W)
    (ys : Fin K → V) (i0 : Fin K)
    (hT : T ≤ Submodule.span F2 (Set.range ys))
    (hy0 : L (ys i0) = 0)
    (hInj :
      Function.Injective
        (fun x :
          Submodule.span F2 (Set.range fun j : {j : Fin K // j ≠ i0} => ys j.1) =>
            L x)) :
    Nat.card (↥(T ⊓ LinearMap.ker L)) ≤ 2 := by
  let U :
      Submodule F2 V :=
    Submodule.span F2 (Set.range fun j : {j : Fin K // j ≠ i0} => ys j.1)
  have hsplit :
      Submodule.span F2 (Set.range ys) ≤ Submodule.span F2 ({ys i0} : Set V) ⊔ U := by
    simpa [U] using span_range_le_sup_span_singleton_span_rest (ys := ys) (i0 := i0)
  have hT' : T ≤ Submodule.span F2 ({ys i0} : Set V) ⊔ U := le_trans hT hsplit
  exact card_inter_ker_le_two_of_le_sup_and_injective_restrict T U L (ys i0) hT' hy0 hInj

end
end UniqueGames
