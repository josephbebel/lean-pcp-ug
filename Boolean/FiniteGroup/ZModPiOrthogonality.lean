import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Orthogonality of additive characters on finite `ZMod q` coordinate spaces

The results of `Boolean.FiniteGroup.ZModOrthogonality` for an arbitrary finite coordinate type `ι`
in place of `Fin m`: the character `x ↦ ψ(∑_i r_i x_i)` is trivial exactly when `r = 0`, so its
total sum is `|ι → ZMod q|` if `r = 0` and `0` otherwise.
-/

namespace Boolean

open scoped BigOperators
open AddChar

noncomputable section

section PiCharacter

variable {q : ℕ} [NeZero q]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard additive character indexed by a coefficient function on an arbitrary finite
coordinate type. -/
def stdLinearAddCharPi (r : ι → ZMod q) : AddChar (ι → ZMod q) ℂ where
  toFun x := ∏ i, ZMod.stdAddChar (N := q) (r i * x i)
  map_zero_eq_one' := by
    simp
  map_add_eq_mul' x y := by
    simp [left_distrib, Finset.prod_mul_distrib, AddChar.map_add_eq_mul]

omit [DecidableEq ι] in
@[simp] theorem stdLinearAddCharPi_apply
    (r x : ι → ZMod q) :
    stdLinearAddCharPi (q := q) r x = ∏ i, ZMod.stdAddChar (N := q) (r i * x i) := by
  rfl

omit [DecidableEq ι] in
@[simp] theorem stdLinearAddCharPi_zero :
    stdLinearAddCharPi (q := q) (ι := ι) (0 : ι → ZMod q) = 1 := by
  ext x
  simp [stdLinearAddCharPi]

theorem stdLinearAddCharPi_eq_one_iff
    (r : ι → ZMod q) :
    stdLinearAddCharPi (q := q) (ι := ι) r = 1 ↔ r = 0 := by
  constructor
  · intro h
    ext i
    by_contra hri
    let x : ι → ZMod q := Function.update 0 i 1
    have hx :
        stdLinearAddCharPi (q := q) (ι := ι) r x = ZMod.stdAddChar (N := q) (r i) := by
      change ∏ j, ZMod.stdAddChar (N := q) (r j * x j) = ZMod.stdAddChar (N := q) (r i)
      rw [Finset.prod_eq_single i]
      · simp [x]
      · intro j hj hji
        simp [x, hji]
      · simp
    have hone : ZMod.stdAddChar (N := q) (r i) = 1 := by
      rw [← hx, h]
      simp
    have hzero :=
      (AddChar.IsPrimitive.zmod_char_eq_one_iff (n := q)
        (hψ := ZMod.isPrimitive_stdAddChar q) (a := r i)).1 hone
    exact hri hzero
  · intro hr
    rw [hr, stdLinearAddCharPi_zero]

theorem stdLinearAddCharPi_ne_one_of_ne_zero
    {r : ι → ZMod q}
    (hr : r ≠ 0) :
    stdLinearAddCharPi (q := q) (ι := ι) r ≠ 1 := by
  intro h
  exact hr ((stdLinearAddCharPi_eq_one_iff (q := q) (ι := ι) r).1 h)

theorem sum_stdLinearAddCharPi_eq_zero_of_ne_zero
    {r : ι → ZMod q}
    (hr : r ≠ 0) :
    ∑ x : (ι → ZMod q), stdLinearAddCharPi (q := q) (ι := ι) r x = 0 := by
  exact AddChar.sum_eq_zero_of_ne_one
    (stdLinearAddCharPi_ne_one_of_ne_zero (q := q) (ι := ι) hr)

theorem sum_stdLinearAddCharPi_eq_card_of_zero :
    ∑ x : (ι → ZMod q), stdLinearAddCharPi (q := q) (ι := ι) (0 : ι → ZMod q) x
      =
    Fintype.card (ι → ZMod q) := by
  exact AddChar.sum_eq_card_of_eq_one (stdLinearAddCharPi_zero (q := q) (ι := ι))

/-- Orthogonality: `∑_x ψ(∑_i r_i x_i) = q^|ι|` if `r = 0`, and `0` otherwise. -/
theorem sum_stdLinearAddCharPi_eq_ite
    (r : ι → ZMod q) :
    ∑ x : (ι → ZMod q), stdLinearAddCharPi (q := q) (ι := ι) r x
      =
    if r = 0 then Fintype.card (ι → ZMod q) else 0 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [ite_eq_right hr]
    simpa using sum_stdLinearAddCharPi_eq_zero_of_ne_zero (q := q) (ι := ι) hr

theorem card_fun_zmod_pi :
    Fintype.card (ι → ZMod q) = q ^ Fintype.card ι := by
  simp

end PiCharacter

end

end Boolean
