import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Boolean coordinates in binary vector spaces

A basis over `ZMod 2` identifies vectors with Boolean words. Addition in these
coordinates is pointwise XOR.
-/

namespace ForMathlib

/-- The bit vector supported at exactly one coordinate. -/
def coordinateUnit {b : ℕ} (i : Fin b) : Fin b → Bool :=
  fun j => decide (j = i)

/-- A vector represented by its coordinates in the supplied binary basis. -/
noncomputable def binaryBasisBitsEquiv
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) :
    V ≃ (Fin f → Bool) :=
  basis.repr.toEquiv |>.trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin f)).toEquiv |>.trans
    (Equiv.piCongrRight (fun _ =>
      (ZMod.finEquiv 2).symm.toEquiv.trans finTwoEquiv))

theorem binaryBasisBitsEquiv_apply
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) (x : V) (j : Fin f) :
    binaryBasisBitsEquiv basis x j = finTwoEquiv ((ZMod.finEquiv 2).symm (basis.repr x j)) :=
  rfl

/-- A binary basis identifies the cardinality of the vector space with `2 ^ f`. -/
theorem binaryBasisBitsEquiv_card
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) :
    2 ^ f = Fintype.card V := by
  simpa using (Fintype.card_congr (binaryBasisBitsEquiv basis)).symm

/-- Basis-bit encoding turns addition into coordinatewise XOR. -/
theorem binaryBasisBitsEquiv_add
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) (x z : V) (j : Fin f) :
    binaryBasisBitsEquiv basis (x + z) j =
      (binaryBasisBitsEquiv basis x j ^^ binaryBasisBitsEquiv basis z j) := by
  simp only [binaryBasisBitsEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    Equiv.piCongrRight_apply, LinearEquiv.map_add]
  have hxor : ∀ u v : ZMod 2,
      finTwoEquiv ((ZMod.finEquiv 2).symm u + (ZMod.finEquiv 2).symm v) =
        (finTwoEquiv ((ZMod.finEquiv 2).symm u) ^^
          finTwoEquiv ((ZMod.finEquiv 2).symm v)) := by
    decide +kernel
  exact hxor _ _

/-- The zero vector is represented by the all-false basis word. -/
theorem binaryBasisBitsEquiv_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) (j : Fin f) :
    binaryBasisBitsEquiv basis 0 j = false := by
  simp only [binaryBasisBitsEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    Equiv.piCongrRight_apply, map_zero]
  change finTwoEquiv ((ZMod.finEquiv 2).symm (0 : ZMod 2)) = false
  decide +kernel

/-- Decode the all-false word as zero. -/
theorem binaryBasisBitsEquiv_symm_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) :
    (binaryBasisBitsEquiv basis).symm (fun _ => false) = 0 := by
  apply (binaryBasisBitsEquiv basis).injective
  rw [Equiv.apply_symm_apply]
  funext j
  exact (binaryBasisBitsEquiv_zero basis j).symm

/-- Decode pointwise XOR as vector addition. -/
theorem binaryBasisBitsEquiv_symm_xor
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) (x y : Fin f → Bool) :
    (binaryBasisBitsEquiv basis).symm (fun i => x i ^^ y i) =
      (binaryBasisBitsEquiv basis).symm x + (binaryBasisBitsEquiv basis).symm y := by
  apply (binaryBasisBitsEquiv basis).injective
  rw [Equiv.apply_symm_apply]
  funext j
  rw [binaryBasisBitsEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A basis vector has exactly one true coordinate. -/
theorem binaryBasisBitsEquiv_basis
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) V) (i : Fin f) :
    binaryBasisBitsEquiv basis (basis i) = coordinateUnit i := by
  funext j
  change finTwoEquiv ((ZMod.finEquiv 2).symm (basis.repr (basis i) j)) = decide (j = i)
  rw [Module.Basis.repr_self_apply]
  by_cases h : j = i
  · subst j
    simp; decide +kernel
  · simp [h, Ne.symm h]; decide +kernel

end ForMathlib
