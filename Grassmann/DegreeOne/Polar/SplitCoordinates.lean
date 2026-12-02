import Grassmann.DegreeOne.Polar.Complement

/-!
# Coordinates for split binary quadratic spaces
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine
open scoped BigOperators

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

/-- A split binary quadratic form has coordinates in which it is the dot
product of two `n`-tuples. -/
theorem exists_split_coordinates {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n) :
    ∃ e : V ≃ₗ[ZMod 2] ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      ∀ x, Q x = ∑ i, (e x).1 i * (e x).2 i := by
  obtain ⟨A, hA⟩ := hQ.2
  obtain ⟨C, hC, hAC⟩ := exists_complementary_maximal_isotropic hV Q hQ.1 A hA
  let B : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin
  have hBsymm (x y : V) : B x y = B y x := by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y]
  let a : Module.Basis (Fin n) (ZMod 2) A.carrier :=
    Module.finBasisOfFinrankEq (ZMod 2) A.carrier A.finrank_eq
  let b : C.carrier →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearMap.pi (fun i => (B.domRestrict C.carrier).flip (a i : V))
  have hb_apply (c : C.carrier) (i : Fin n) : b c i = B c (a i : V) := rfl
  have hB_sum (c : C.carrier) (x : A.carrier) :
      B c x = ∑ i, a.repr x i * b c i := by
    let m := (B c).domRestrict A.carrier
    calc
      B c x = m x := rfl
      _ = m (∑ i, a.repr x i • a i) := congrArg m (a.sum_repr x).symm
      _ = ∑ i, a.repr x i * b c i := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, hb_apply, m, LinearMap.domRestrict_apply]
  have hb_inj : Function.Injective b := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro c hc
    have hcA : (c : V) ∈ A.carrier := by
      rw [← isotropic_orthogonal_eq hV Q A hA hQ.1]
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro x hx
      rw [hBsymm, hB_sum c ⟨x, hx⟩, LinearMap.mem_ker.mp hc]
      simp
    have hc0 : (c : V) = 0 := by
      have : (c : V) ∈ (⊥ : Submodule (ZMod 2) V) := hAC.disjoint.le_bot ⟨hcA, c.2⟩
      simpa using this
    simpa using (show c = 0 from Subtype.ext hc0)
  have hd : Module.finrank (ZMod 2) C.carrier = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
    rw [C.finrank_eq]
    simp
  let eC := LinearEquiv.ofBijective b ⟨hb_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hb_inj⟩
  let eAC := A.carrier.prodEquivOfIsCompl C.carrier hAC
  let e := eAC.symm.trans (a.equivFun.prodCongr eC)
  refine ⟨e, fun x => ?_⟩
  let y := eAC.symm x
  have hxy : (y.1 : V) + (y.2 : V) = x := eAC.apply_symm_apply x
  have hcalc : Q ((y.1 : V) + (y.2 : V)) = B y.2 y.1 := by
    rw [QuadraticMap.map_add Q, hA _ y.1.2, hC _ y.2.2, zero_add, zero_add,
      ← QuadraticMap.polarBilin_apply_apply]
    exact hBsymm _ _
  have hcoords : (e x).1 = a.repr y.1 := a.equivFun_apply _
  calc
    Q x = Q ((y.1 : V) + (y.2 : V)) := congrArg Q hxy.symm
    _ = B y.2 y.1 := hcalc
    _ = ∑ i, a.repr y.1 i * b y.2 i := hB_sum y.2 y.1
    _ = ∑ i, (e x).1 i * (e x).2 i := by
      rw [hcoords]
      rfl

end Grassmann.DegreeOne.Polar
