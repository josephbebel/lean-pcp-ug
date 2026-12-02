import PCP.BenSassonSudan.Recursive.DirectSum

/-!
# The image of a subgroup under the linearized vanishing polynomial

The image-space statement of Proposition 6.4 of Ben-Sasson–Sudan (full version). In
characteristic two, evaluation of `Z_{L0}` is an additive homomorphism; its image
`additiveVanishingPolynomialImage L0 L1 = Z_{L0}(L₁)` is an additive subgroup, the coordinate set
of the recursive column test, and it has `|L₁|` elements when `L0 ⊓ L1 = ⊥`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- Evaluation of the linearized vanishing polynomial `Z_{L0}`, as an additive homomorphism
`F →+ F` (characteristic two). -/
def additiveVanishingPolynomialAddHom {F : Type*} [Field F] [CharP F 2]
    (L0 : AddSubgroup F) [Fintype L0] : F →+ F :=
  { toFun := fun x => (additiveVanishingPolynomial L0).eval x
    map_zero' := additiveVanishingPolynomial_eval_mem L0 L0.zero_mem
    map_add' := by
      intro x y
      exact additiveVanishingPolynomial_eval_add L0 x y }

/-- The restriction of `x ↦ Z_{L0}(x)` to `L₁`. -/
def additiveVanishingPolynomialOnAddHom {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0] : L1 →+ F :=
  (additiveVanishingPolynomialAddHom L0).comp
    { toFun := fun x : L1 => (x : F)
      map_zero' := rfl
      map_add' := by
        intro x y
        rfl }

/-- The additive subgroup `Z_{L0}(L₁)` of Proposition 6.4, the coordinate set of the column test. -/
def additiveVanishingPolynomialImage {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0] : AddSubgroup F :=
  (additiveVanishingPolynomialOnAddHom L0 L1).range

theorem mem_additiveVanishingPolynomialImage_iff {F : Type*} [Field F]
    [CharP F 2] (L0 L1 : AddSubgroup F) [Fintype L0] (x : F) :
    x ∈ additiveVanishingPolynomialImage L0 L1 ↔
      x ∈ Set.range (fun y : L1 =>
        (additiveVanishingPolynomial L0).eval (y : F)) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

/-- `Z_{L0}(L₁)` has `|L₁|` elements when `L0 ⊓ L1 = ⊥`, since the kernel of `Z_{L0}` is `L0`. -/
theorem additiveVanishingPolynomialImage_card {F : Type*} [Field F]
    [CharP F 2] [Fintype F] (L0 L1 : AddSubgroup F)
    [Fintype L0] [Fintype L1] (hdisj : L0 ⊓ L1 = ⊥) :
    Nat.card (additiveVanishingPolynomialImage L0 L1) = Fintype.card L1 := by
  let f : L1 →+ F := additiveVanishingPolynomialOnAddHom L0 L1
  have hf : Function.Injective f := by
    intro x y hxy
    exact additiveVanishingPolynomial_eval_injective_of_inf_eq_bot
      L0 L1 hdisj hxy
  have hbij : Function.Bijective f.rangeRestrict := by
    exact ⟨(f.rangeRestrict_injective_iff).2 hf, f.rangeRestrict_surjective⟩
  have hcard : Nat.card f.range = Nat.card L1 :=
    (Nat.card_congr (Equiv.ofBijective f.rangeRestrict hbij)).symm
  calc
    Nat.card (additiveVanishingPolynomialImage L0 L1) = Nat.card f.range := by
      rfl
    _ = Nat.card L1 := hcard
    _ = Fintype.card L1 := Nat.card_eq_fintype_card

end

end
end PCP.BenSassonSudan
