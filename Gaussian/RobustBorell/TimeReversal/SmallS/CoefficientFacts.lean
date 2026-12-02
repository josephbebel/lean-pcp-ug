import ForMathlib.Analysis.SpecialFunctions.DivRpow
import Gaussian.Calculus.Arithmetic

/-!
# Small-`s` coefficient monotonicity

A monotonicity fact used to compare the small-`s` synchronization constants: for `0 < base ≤ 1`,
the function `a ↦ a / base^a` is monotone on `[0, ∞)`
(`smallS_coefficient_le_of_bounds`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real

noncomputable section

namespace BorellTexUniform

/-- For `0 < base ≤ 1`, `a ≤ A` and `0 ≤ A`: `a / base^a ≤ A / base^A`. -/
lemma smallS_coefficient_le_of_bounds
    {base a A : ℝ}
    (hbase_pos : 0 < base)
    (hbase_le_one : base ≤ 1)
    (hA_nonneg : 0 ≤ A)
    (ha_le : a ≤ A) :
    a / base ^ a ≤ A / base ^ A :=
  Real.div_rpow_le_div_rpow_of_exponent_le hbase_pos hbase_le_one hA_nonneg ha_le

end BorellTexUniform

end

end Gaussian.RobustBorell
