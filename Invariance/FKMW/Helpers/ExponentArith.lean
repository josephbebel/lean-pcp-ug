import Invariance.FKMW.Helpers.LinearArith

/-!
# Signs of negative exponents

Nonpositivity of exponents of the form `-(x y)`, `-(x/y)`, `-(d/60)` and `-(d/30)` for
nonnegative arguments, and the resulting estimates `x ^ (-a) ≤ 1` for `1 ≤ x`, used in the
parameter-regime bounds of the invariance theorem.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

lemma neg_mul_nonpos
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -(x * y) ≤ 0 := by
  exact neg_nonpos.mpr (mul_nonneg hx hy)

lemma neg_div_nonpos
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -(x / y) ≤ 0 := by
  exact neg_nonpos.mpr (div_nonneg hx hy)

lemma neg_div_sixty_nonpos
    {d : ℝ} (hd_nonneg : 0 ≤ d) :
    -(d / 60) ≤ 0 := by
  exact neg_div_nonpos hd_nonneg (by positivity)

lemma neg_div_thirty_nonpos
    {d : ℝ} (hd_nonneg : 0 ≤ d) :
    -(d / 30) ≤ 0 := by
  exact neg_div_nonpos hd_nonneg (by positivity)

lemma rpow_neg_mul_le_one
    {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) :
    x ^ (-a) ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr ha)

lemma rpow_neg_div_le_one
    {x a b : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ (-(a / b)) ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr (div_nonneg ha hb))

end
end

end

end Invariance.FKMW
