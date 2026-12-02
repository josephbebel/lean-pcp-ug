import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.PluralityLineFunctionF2

/-!
# Pointwise concrete planar BLR checks

This file proves the algebraic heart of the planar BLR endpoint: if three line-incidence checks
hold for `x`, `y`, and `x + y` inside a binary plane, then the plurality line function satisfies
the BLR equation at `(x, y)`.  Degenerate BLR cases are also recorded separately.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section PointwiseBLR

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeBLRPoint : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeBLRPoint : NeZero 2 :=
  ⟨by decide⟩

/-- Every element of an `F₂`-module is self-inverse additively. -/
theorem f2_add_self_eq_zero (x : V) : x + x = 0 := by
  calc
    x + x = (1 : F2) • x + (1 : F2) • x := by simp
    _ = ((1 : F2) + (1 : F2)) • x := by rw [add_smul]
    _ = (0 : F2) • x := by
      have h : (1 : F2) + 1 = 0 := by decide
      rw [h]
    _ = 0 := by simp

theorem f2_scalar_add_self_eq_zero (a : F2) : a + a = 0 := by
  exact f2_add_self_eq_zero F2 a

theorem pluralityLineFunction_blr_zero_left
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (y : V) :
    pluralityLineFunction V g 0 + pluralityLineFunction V g y =
      pluralityLineFunction V g (0 + y) := by
  simp

theorem pluralityLineFunction_blr_zero_right
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (x : V) :
    pluralityLineFunction V g x + pluralityLineFunction V g 0 =
      pluralityLineFunction V g (x + 0) := by
  simp

theorem pluralityLineFunction_blr_equal
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (x : V) :
    pluralityLineFunction V g x + pluralityLineFunction V g x =
      pluralityLineFunction V g (x + x) := by
  rw [f2_add_self_eq_zero V x, pluralityLineFunction_zero]
  exact f2_scalar_add_self_eq_zero (pluralityLineFunction V g x)

/--
Nondegenerate pointwise BLR implication from the three concrete line-incidence checks in one
plane.
-/
theorem blr_point_of_three_good_line_faces_concrete
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (P : GrassmannSubspace F2 V 2) {x y : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hxP : x ∈ (P : Submodule F2 V))
    (hyP : y ∈ (P : Submodule F2 V))
    (hxyP : x + y ∈ (P : Submodule F2 V))
    (hgood_x :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g P
        (grassmannLineFaceOfNonzeroMem V P x hx hxP))
    (hgood_y :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g P
        (grassmannLineFaceOfNonzeroMem V P y hy hyP))
    (hgood_xy :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g P
        (grassmannLineFaceOfNonzeroMem V P (x + y) hxy hxyP)) :
    pluralityLineFunction V g x + pluralityLineFunction V g y =
      pluralityLineFunction V g (x + y) := by
  rw [pluralityLineFunction_eq_patch_eval_of_good_face V g f P hx hxP hgood_x]
  rw [pluralityLineFunction_eq_patch_eval_of_good_face V g f P hy hyP hgood_y]
  rw [pluralityLineFunction_eq_patch_eval_of_good_face V g f P hxy hxyP hgood_xy]
  exact ((f P).map_add ⟨x, hxP⟩ ⟨y, hyP⟩).symm

end PointwiseBLR

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
