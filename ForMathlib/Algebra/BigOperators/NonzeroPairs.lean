import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Finite sums with both zero coordinates removed

When the zero row and column have a common constant value, their
contributions can be removed by inclusion–exclusion.
-/

namespace ForMathlib

theorem sum_nonzero_pairs {X Y R : Type*} [Fintype X] [Fintype Y] [Zero X] [Zero Y]
    [DecidableEq X] [DecidableEq Y] [Ring R] (f : X → Y → R) (c : R)
    (hx : ∀ y, f 0 y = c) (hy : ∀ x, f x 0 = c) :
    (∑ x : {x : X // x ≠ 0}, ∑ y : {y : Y // y ≠ 0}, f x.val y.val) =
      (∑ x, ∑ y, f x y) - Fintype.card X * c - Fintype.card Y * c + c := by
  have hX := Fintype.sum_eq_add_sum_subtype_ne (fun x : X => ∑ y, f x y) 0
  have hY (x : X) : (∑ y, f x y) = c + ∑ y : {y : Y // y ≠ 0}, f x y := by
    simpa only [hy] using Fintype.sum_eq_add_sum_subtype_ne (f x) 0
  rw [show (∑ y, f 0 y) = Fintype.card Y * c by simp [hx, nsmul_eq_mul]] at hX
  rw [hX]
  simp_rw [hY, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card X : R) = 1 + Fintype.card {x : X // x ≠ 0} := by
    simpa using Fintype.sum_eq_add_sum_subtype_ne (fun _ : X => (1 : R)) 0
  rw [hcard, add_mul, one_mul]
  abel

end ForMathlib
