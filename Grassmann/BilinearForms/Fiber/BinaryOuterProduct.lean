import Grassmann.BilinearForms.RankOne.Reindex
import Mathlib

/-! Binary factor-lift counts used by the three cuts in Lemma 5.1. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms
open Classical

variable {P Q T : Type*} [AddCommGroup P] [Module F2 P]
  [AddCommGroup Q] [Module F2 Q] [Fintype P] [Fintype Q] [Fintype T]
  {I J : Type*} [Fintype I] [Fintype J]

/-- Binary nonzero factor uniqueness on arbitrary finite coordinate sets. -/
theorem binary_vecMulVec_factors
    {u u' : I → F2} {v v' : J → F2}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h : Matrix.vecMulVec u v = Matrix.vecMulVec u' v') :
    u = u' ∧ v = v' := by
  let ei := Fintype.equivFin I
  let ej := Fintype.equivFin J
  have hi : Function.Injective (fun f : I → F2 => f ∘ ei.symm) := by
    intro f g hfg
    funext i
    have h := congrFun hfg (ei i)
    simp at h
    exact h
  have hj : Function.Injective (fun f : J → F2 => f ∘ ej.symm) := by
    intro f g hfg
    funext j
    have h := congrFun hfg (ej j)
    simp at h
    exact h
  have heq : outerProduct (u ∘ ei.symm) (v ∘ ej.symm) =
      outerProduct (u' ∘ ei.symm) (v' ∘ ej.symm) := by
    ext a b
    exact congrFun (congrFun h (ei.symm a)) (ej.symm b)
  have hf := (outerProduct_eq_outerProduct_iff
    (fun hz => hu (hi hz)) (fun hz => hu' (hi hz))
    (fun hz => hv (hj hz)) (fun hz => hv' (hj hz))).mp heq
  exact ⟨hi hf.1, hj hf.2⟩

/-- A nonzero binary quotient target determines both quotient factors;
its actual output fiber injects into the product of the two kernels. -/
theorem outerFiber_card_le_of_ne_zero
    (L : P →ₗ[F2] (I → F2)) (M : Q →ₗ[F2] (J → F2))
    (combine : P → Q → T) (C : Matrix I J F2) (hC : C ≠ 0) :
    Fintype.card {z : T // ∃ u v,
      z = combine u v ∧ Matrix.vecMulVec (L u) (M v) = C} ≤
      Fintype.card L.ker * Fintype.card M.ker := by
  classical
  by_cases hrep : ∃ u v, Matrix.vecMulVec (L u) (M v) = C
  · obtain ⟨u0, v0, hbase⟩ := hrep
    have hleft (u : P) (v : Q) (h : Matrix.vecMulVec (L u) (M v) = C) : L u ≠ 0 := by
      intro hu
      apply hC
      rw [← h, hu]
      simp
    have hright (u : P) (v : Q) (h : Matrix.vecMulVec (L u) (M v) = C) : M v ≠ 0 := by
      intro hv
      apply hC
      rw [← h, hv]
      ext i j
      simp [Matrix.vecMulVec]
    have hfac (u : P) (v : Q) (h : Matrix.vecMulVec (L u) (M v) = C) :
        L u = L u0 ∧ M v = M v0 :=
      binary_vecMulVec_factors (hleft u v h) (hleft u0 v0 hbase)
        (hright u v h) (hright u0 v0 hbase) (h.trans hbase.symm)
    let Z := {z : T // ∃ u v, z = combine u v ∧ Matrix.vecMulVec (L u) (M v) = C}
    choose u v hz hp using fun z : Z => z.property
    let embed : Z → L.ker × M.ker := fun z =>
      (⟨u z - u0, by
        rw [LinearMap.mem_ker, map_sub, (hfac (u z) (v z) (hp z)).1, sub_self]⟩,
       ⟨v z - v0, by
        rw [LinearMap.mem_ker, map_sub, (hfac (u z) (v z) (hp z)).2, sub_self]⟩)
    have hinj : Function.Injective embed := by
      intro x y hxy
      have hu := congrArg (fun z : L.ker × M.ker => z.1.val) hxy
      have hv := congrArg (fun z : L.ker × M.ker => z.2.val) hxy
      change u x - u0 = u y - u0 at hu
      change v x - v0 = v y - v0 at hv
      have hu' : u x = u y := sub_left_inj.mp hu
      have hv' : v x = v y := sub_left_inj.mp hv
      apply Subtype.ext
      rw [hz x, hz y, hu', hv']
    have hc := Fintype.card_le_of_injective embed hinj
    rw [Fintype.card_prod] at hc
    exact hc
  · have hempty : IsEmpty {z : T // ∃ u v,
        z = combine u v ∧ Matrix.vecMulVec (L u) (M v) = C} := by
      constructor
      rintro ⟨z, u, v, _, hp⟩
      exact hrep ⟨u, v, hp⟩
    simp

omit [Fintype I] [Fintype J] in
/-- A rectangular binary outer product vanishes exactly when a factor vanishes. -/
theorem binary_vecMulVec_eq_zero {u : I → F2} {v : J → F2} :
    Matrix.vecMulVec u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    right
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hu (funext hzero)
    funext j
    have hij := congrFun (congrFun h i) j
    change u i * v j = 0 at hij
    exact (mul_eq_zero.mp hij).resolve_left hi
  · rintro (rfl | rfl) <;> ext i j <;> simp [Matrix.vecMulVec]

/-- In the zero quotient fiber, the zero left factor is already covered by
the right-kernel branch. This saves the factor needed in the first two cuts. -/
theorem outerFiber_zero_card_le
    (L : P →ₗ[F2] (I → F2)) (M : Q →ₗ[F2] (J → F2))
    (combine : P → Q → T) (hzero : ∀ v, combine 0 v = combine 0 0) :
    Fintype.card {z : T // ∃ u v,
      z = combine u v ∧ Matrix.vecMulVec (L u) (M v) = 0} ≤
      (Fintype.card L.ker - 1) * Fintype.card Q +
        Fintype.card P * Fintype.card M.ker := by
  classical
  let Z := {z : T // ∃ u v, z = combine u v ∧ Matrix.vecMulVec (L u) (M v) = 0}
  let K := {u : L.ker // u ≠ 0}
  let cover : (K × Q) ⊕ (P × M.ker) → Z
    | .inl x => ⟨combine x.1.1.1 x.2, x.1.1.1, x.2, rfl, by
        apply binary_vecMulVec_eq_zero.mpr
        exact Or.inl x.1.1.2⟩
    | .inr x => ⟨combine x.1 x.2.1, x.1, x.2.1, rfl, by
        apply binary_vecMulVec_eq_zero.mpr
        exact Or.inr x.2.2⟩
  have hsurj : Function.Surjective cover := by
    rintro ⟨z, u, v, hz, hp⟩
    rcases binary_vecMulVec_eq_zero.mp hp with hu | hv
    · by_cases hu0 : u = 0
      · refine ⟨.inr (0, 0), ?_⟩
        apply Subtype.ext
        change combine 0 0 = z
        rw [hz, hu0, hzero v]
      · refine ⟨.inl (⟨⟨u, hu⟩, ?_⟩, v), ?_⟩
        · intro h
          exact hu0 (congrArg Subtype.val h)
        · apply Subtype.ext
          exact hz.symm
    · refine ⟨.inr (u, ⟨v, hv⟩), ?_⟩
      apply Subtype.ext
      exact hz.symm
  have hc := Fintype.card_le_of_surjective cover hsurj
  have hk : Fintype.card K = Fintype.card L.ker - 1 := by
    change Fintype.card {u : L.ker // ¬u = 0} = _
    rw [Fintype.card_subtype_compl]
    simp
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hk] at hc
  exact hc

/-- If the second quotient is injective, its zero factor produces only
the output already counted by the first kernel. This is the third cut. -/
theorem outerFiber_zero_card_le_of_injective
    (L : P →ₗ[F2] (I → F2)) (M : Q →ₗ[F2] (J → F2))
    (hM : Function.Injective M) (combine : P → Q → T)
    (hzero : ∀ u, combine u 0 = combine 0 0) :
    Fintype.card {z : T // ∃ u v,
      z = combine u v ∧ Matrix.vecMulVec (L u) (M v) = 0} ≤
      Fintype.card L.ker * Fintype.card Q := by
  classical
  let Z := {z : T // ∃ u v, z = combine u v ∧ Matrix.vecMulVec (L u) (M v) = 0}
  let cover : L.ker × Q → Z := fun x =>
    ⟨combine x.1.1 x.2, x.1.1, x.2, rfl,
      binary_vecMulVec_eq_zero.mpr (Or.inl x.1.2)⟩
  have hsurj : Function.Surjective cover := by
    rintro ⟨z, u, v, hz, hp⟩
    rcases binary_vecMulVec_eq_zero.mp hp with hu | hv
    · refine ⟨(⟨u, hu⟩, v), ?_⟩
      apply Subtype.ext
      exact hz.symm
    · have hv0 : v = 0 := hM (hv.trans M.map_zero.symm)
      refine ⟨(0, 0), ?_⟩
      apply Subtype.ext
      change combine 0 0 = z
      rw [hz, hv0, hzero u]
  have hc := Fintype.card_le_of_surjective cover hsurj
  rw [Fintype.card_prod] at hc
  exact hc

end Grassmann.BilinearForms
