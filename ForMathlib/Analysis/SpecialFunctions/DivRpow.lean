import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Monotonicity of the ratio of an exponent to its power
-/

namespace Real

/-- Compare exponent-to-power ratios when the larger exponent is nonnegative. -/
theorem div_rpow_le_div_rpow_of_exponent_le {base x y : ℝ}
    (hbase : 0 < base) (hbase₁ : base ≤ 1) (hy : 0 ≤ y) (hxy : x ≤ y) :
    x / base ^ x ≤ y / base ^ y := by
  calc
    x / base ^ x ≤ y / base ^ x :=
      div_le_div_of_nonneg_right hxy (rpow_nonneg hbase.le x)
    _ ≤ y / base ^ y :=
      div_le_div_of_nonneg_left hy (rpow_pos_of_pos hbase y)
        (rpow_le_rpow_of_exponent_ge hbase hbase₁ hxy)

/-- For a base in `(0, 1]`, the ratio `x / base ^ x` increases on nonnegative exponents. -/
theorem monotoneOn_div_rpow_exponent {base : ℝ} (hbase : 0 < base) (hbase₁ : base ≤ 1) :
    MonotoneOn (fun x : ℝ => x / base ^ x) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact div_rpow_le_div_rpow_of_exponent_le hbase hbase₁ hy hxy

end Real
