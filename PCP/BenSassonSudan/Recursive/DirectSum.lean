import PCP.BenSassonSudan.Recursive.Linearized
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Direct-sum fibers of a linearized vanishing polynomial

The direct-sum part of Proposition 6.4 of Ben-Sasson–Sudan (full version) for the vanishing
polynomial `Z_{L0}` of an additive subgroup `L0`. Additivity and the kernel `L0` are proved in
`PCP.BenSassonSudan.Recursive.Linearized`. This file shows that `Z_{L0}` has the same image on
`L0 ⊔ L1` as on `L1`, is injective on a subgroup `L1` with `L0 ⊓ L1 = ⊥`, and that each of its
fibers in `L0 ⊔ L1` is a coset `L0 + β`, so all fibers have `|L0|` elements.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- The linearized polynomial `Z_{L0}` is injective on a subgroup `L1` with `L0 ⊓ L1 = ⊥`. -/
theorem additiveVanishingPolynomial_eval_injective_of_inf_eq_bot
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0]
    (hdisj : L0 ⊓ L1 = ⊥) :
    Function.Injective
      (fun x : L1 => (additiveVanishingPolynomial L0).eval (x : F)) := by
  intro x y hxy
  apply Subtype.ext
  change (additiveVanishingPolynomial L0).eval (x : F) =
    (additiveVanishingPolynomial L0).eval (y : F) at hxy
  have hzero :
      (additiveVanishingPolynomial L0).eval ((x : F) + (y : F)) = 0 := by
    rw [additiveVanishingPolynomial_eval_add]
    rw [hxy]
    exact CharTwo.add_self_eq_zero _
  have hmem0 : (x : F) + (y : F) ∈ L0 :=
    (additiveVanishingPolynomial_eval_eq_zero_iff L0 _).mp hzero
  have hmem1 : (x : F) + (y : F) ∈ L1 :=
    L1.add_mem x.property y.property
  have hmem_bot : (x : F) + (y : F) ∈ (⊥ : AddSubgroup F) := by
    rw [← hdisj]
    exact ⟨hmem0, hmem1⟩
  exact CharTwo.add_eq_zero.mp (by simpa using hmem_bot)

/-- On `L0 ⊔ L1`, the linearized polynomial has the same image as on `L1`.
The `L0` component disappears because it lies in the kernel. -/
theorem additiveVanishingPolynomial_range_sup_eq_range_right
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0] :
    Set.range
        (fun x : ↥(L0 ⊔ L1) => (additiveVanishingPolynomial L0).eval (x : F)) =
      Set.range
        (fun x : L1 => (additiveVanishingPolynomial L0).eval (x : F)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rcases AddSubgroup.mem_sup.mp x.property with ⟨a, ha, b, hb, hab⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    change (additiveVanishingPolynomial L0).eval b =
      (additiveVanishingPolynomial L0).eval (x : F)
    rw [← hab, additiveVanishingPolynomial_eval_add,
      additiveVanishingPolynomial_eval_mem L0 ha, zero_add]
  · rintro ⟨b, rfl⟩
    refine ⟨⟨(b : F), AddSubgroup.mem_sup_right b.property⟩, rfl⟩

/-- The bijection `a ↦ a + β` from `L0` onto the fiber of `Z_{L0}` over `Z_{L0}(β)` in
`L0 ⊔ L1`. -/
def additiveVanishingPolynomial_fiber_equiv_of_mem_right
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0] (β : L1) :
    L0 ≃ {x : ↥(L0 ⊔ L1) //
      (additiveVanishingPolynomial L0).eval (x : F) =
        (additiveVanishingPolynomial L0).eval (β : F)} := by
  let q : Polynomial F := additiveVanishingPolynomial L0
  let toFun : L0 → {x : ↥(L0 ⊔ L1) // q.eval (x : F) = q.eval (β : F)} :=
    fun a =>
      ⟨⟨(a : F) + (β : F),
          (L0 ⊔ L1).add_mem (AddSubgroup.mem_sup_left a.property)
            (AddSubgroup.mem_sup_right β.property)⟩, by
        dsimp [q]
        rw [additiveVanishingPolynomial_eval_add,
          additiveVanishingPolynomial_eval_mem L0 a.property, zero_add]⟩
  let invFun : {x : ↥(L0 ⊔ L1) // q.eval (x : F) = q.eval (β : F)} → L0 :=
    fun x =>
      ⟨(x : F) + (β : F), by
        have hzero : q.eval ((x : F) + (β : F)) = 0 := by
          rw [additiveVanishingPolynomial_eval_add, x.property]
          exact CharTwo.add_self_eq_zero _
        dsimp [q] at hzero
        exact (additiveVanishingPolynomial_eval_eq_zero_iff L0 _).mp hzero⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro a
        apply Subtype.ext
        dsimp [toFun, invFun]
        simp [add_assoc, CharTwo.add_self_eq_zero]
      right_inv := by
        intro x
        apply Subtype.ext
        dsimp [toFun, invFun]
        simp [add_assoc, CharTwo.add_self_eq_zero] }

/-- The fiber of `Z_{L0}` in `L0 ⊔ L1` over `Z_{L0}(β)`, for `β ∈ L1`, has `|L0|` elements. -/
theorem additiveVanishingPolynomial_fiber_card_of_mem_right
    {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    (L0 L1 : AddSubgroup F) [Fintype L0]
    [Fintype (↥(L0 ⊔ L1))] (β : L1) :
    Fintype.card {x : ↥(L0 ⊔ L1) //
      (additiveVanishingPolynomial L0).eval (x : F) =
        (additiveVanishingPolynomial L0).eval (β : F)} = Fintype.card L0 := by
  exact Fintype.card_congr
    (additiveVanishingPolynomial_fiber_equiv_of_mem_right L0 L1 β).symm

end

end
end PCP.BenSassonSudan
