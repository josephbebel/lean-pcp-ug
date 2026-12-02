import Boolean.FiniteGroup.ZModCharacter
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Orthogonality of additive characters on `Fin m → ZMod q`

Nonzero linear frequencies give nontrivial additive characters, so their total character sum
vanishes.
-/

namespace Boolean

open AddChar

noncomputable section

section Orthogonality

variable {q m : ℕ} [NeZero q]

@[simp] theorem stdLinearAddChar_eq_one_iff
    (r : Fin m → ZMod q) :
    stdLinearAddChar (q := q) (m := m) r = 1 ↔ r = 0 := by
  constructor
  · intro h
    ext i
    by_contra hri
    let x : Fin m → ZMod q := Function.update (0 : Fin m → ZMod q) i 1
    have hx :
        stdLinearAddChar (q := q) (m := m) r x = ZMod.stdAddChar (N := q) (r i) := by
      change ∏ j, ZMod.stdAddChar (r j * x j) = ZMod.stdAddChar (N := q) (r i)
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
    rw [hr, stdLinearAddChar_zero]

theorem stdLinearAddChar_ne_one_of_ne_zero
    {r : Fin m → ZMod q}
    (hr : r ≠ 0) :
    stdLinearAddChar (q := q) (m := m) r ≠ 1 := by
  intro h
  exact hr ((stdLinearAddChar_eq_one_iff (q := q) (m := m) r).1 h)

theorem sum_stdLinearAddChar_eq_zero_of_ne_zero
    {r : Fin m → ZMod q}
    (hr : r ≠ 0) :
    ∑ x : (Fin m → ZMod q), stdLinearAddChar (q := q) (m := m) r x = 0 := by
  exact AddChar.sum_eq_zero_of_ne_one
    (stdLinearAddChar_ne_one_of_ne_zero (q := q) (m := m) hr)

theorem sum_stdLinearAddChar_eq_card_of_zero
    :
    ∑ x : (Fin m → ZMod q), stdLinearAddChar (q := q) (m := m) (0 : Fin m → ZMod q) x
      =
    Fintype.card (Fin m → ZMod q) := by
  exact AddChar.sum_eq_card_of_eq_one (stdLinearAddChar_zero (q := q) (m := m))

/-- Orthogonality: `∑_x ψ(∑_i r_i x_i) = qᵐ` if `r = 0`, and `0` otherwise. -/
theorem sum_stdLinearAddChar_eq_ite
    (r : Fin m → ZMod q) :
    ∑ x : (Fin m → ZMod q), stdLinearAddChar (q := q) (m := m) r x
      =
    if r = 0 then Fintype.card (Fin m → ZMod q) else 0 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [ite_eq_right hr]
    simpa using sum_stdLinearAddChar_eq_zero_of_ne_zero (q := q) (m := m) hr

theorem card_fun_zmod
    :
    Fintype.card (Fin m → ZMod q) = q ^ m := by
  simp

end Orthogonality

end

end Boolean
