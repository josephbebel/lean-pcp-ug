import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The endpoint time `log √2`

Elementary facts about the time `t = log √2` at which the Ornstein–Uhlenbeck semigroup has
correlation `e^{-t} = 1/√2`: `exp(-log √2) = 1/√2` and `log √2 > 0`.
-/

namespace Gaussian

lemma exp_neg_log_sqrt_two :
    Real.exp (-Real.log (Real.sqrt 2)) = (1 / Real.sqrt 2 : ℝ) := by
  rw [Real.exp_neg, Real.exp_log]
  · simp
  · exact Real.sqrt_pos.2 (by norm_num)

lemma log_sqrt_two_nonneg : 0 ≤ Real.log (Real.sqrt 2) := by
  apply Real.log_nonneg
  have hsqrt2_nonneg : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma log_sqrt_two_pos : 0 < Real.log (Real.sqrt 2) := by
  exact Real.log_pos Real.one_lt_sqrt_two

end Gaussian
