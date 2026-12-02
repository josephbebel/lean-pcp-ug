import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Additive characters on `ZMod q` coordinate spaces

The standard additive character on `ZMod q`, tensorized across coordinates and shifted by linear
coefficients.
-/

namespace Boolean

open scoped BigOperators
open AddChar

noncomputable section

section ProductCharacter

variable {q m : ℕ} [NeZero q]

/-- Coordinatewise product of the standard additive character on `ZMod q`. -/
def stdPiAddChar : AddChar (Fin m → ZMod q) ℂ where
  toFun x := ∏ i, ZMod.stdAddChar (N := q) (x i)
  map_zero_eq_one' := by
    simp
  map_add_eq_mul' x y := by
    simp [Finset.prod_mul_distrib, AddChar.map_add_eq_mul]

@[simp] theorem stdPiAddChar_apply
    (x : Fin m → ZMod q) :
    stdPiAddChar (q := q) (m := m) x = ∏ i, ZMod.stdAddChar (N := q) (x i) := by
  rfl

/-- The additive character indexed by a coefficient vector `r`, given by `x ↦ ψ(∑ r_i x_i)` in
product form. -/
def stdLinearAddChar (r : Fin m → ZMod q) : AddChar (Fin m → ZMod q) ℂ where
  toFun x := ∏ i, ZMod.stdAddChar (N := q) (r i * x i)
  map_zero_eq_one' := by
    simp
  map_add_eq_mul' x y := by
    simp [left_distrib, Finset.prod_mul_distrib, AddChar.map_add_eq_mul]

@[simp] theorem stdLinearAddChar_apply
    (r x : Fin m → ZMod q) :
    stdLinearAddChar (q := q) r x = ∏ i, ZMod.stdAddChar (N := q) (r i * x i) := by
  rfl

@[simp] theorem stdLinearAddChar_zero :
    stdLinearAddChar (q := q) (m := m) (0 : Fin m → ZMod q) = 1 := by
  ext x
  simp [stdLinearAddChar]

@[simp] theorem stdLinearAddChar_add
    (r s : Fin m → ZMod q) :
    stdLinearAddChar (q := q) (m := m) (r + s)
      =
    stdLinearAddChar (q := q) (m := m) r * stdLinearAddChar (q := q) (m := m) s := by
  ext x
  simp [stdLinearAddChar, add_mul, Finset.prod_mul_distrib, AddChar.map_add_eq_mul]

@[simp] theorem stdLinearAddChar_single
    [DecidableEq (Fin m)]
    (i : Fin m) (a : ZMod q) (x : Fin m → ZMod q) :
    stdLinearAddChar (q := q) (m := m) (Function.update 0 i a) x
      =
    ZMod.stdAddChar (N := q) (a * x i) := by
  classical
  simp [stdLinearAddChar]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji
    simp [Function.update, hji]
  · simp

end ProductCharacter

end

end Boolean
