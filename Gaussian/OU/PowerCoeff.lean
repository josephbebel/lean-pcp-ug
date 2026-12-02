import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The power coefficient `c_m`

`(a + b)^m ≤ c_m (a^m + b^m)` for `a, b ≥ 0` and real `m ≥ 0`, with `c_m = 1` for `m ≤ 1` and
`c_m = 2^{m-1}` otherwise.
-/

namespace Gaussian
/-- The power coefficient `c_m = if m ≤ 1 then 1 else 2^(m-1)`.

For `m ≤ 1` the map `t ↦ t^m` is subadditive, `(a+b)^m ≤ a^m + b^m`; for `m > 1` convexity gives
`(a+b)^m ≤ 2^(m-1) (a^m + b^m)`. -/
noncomputable def powerCoeff (m : ℝ) : ℝ := if m ≤ 1 then 1 else 2^(m-1)

/-- `c_m > 0` for all `m ≥ 0`. -/
lemma powerCoeff_pos (m : ℝ) (_hm : 0 ≤ m) : 0 < powerCoeff m := by
  unfold powerCoeff
  split_ifs <;> positivity

/-- `c_m ≥ 1` for all `m ≥ 0`. -/
lemma powerCoeff_ge_one (m : ℝ) (_hm : 0 ≤ m) : 1 ≤ powerCoeff m := by
  unfold powerCoeff
  split_ifs with h
  · exact le_refl 1
  · push Not at h
    have h_exp_nn : 0 ≤ m - 1 := by linarith
    calc (1 : ℝ) = 2^(0 : ℝ) := by simp
      _ ≤ 2^(m - 1) := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h_exp_nn

/-- The power inequality `(a + b)^m ≤ c_m * (a^m + b^m)` for `a, b ≥ 0` and `m ≥ 0`. -/
lemma rpow_add_le_powerCoeff_mul (m : ℝ) (hm : 0 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b)^m ≤ powerCoeff m * (a^m + b^m) := by
  unfold powerCoeff
  split_ifs with h
  · -- Case m ≤ 1: `Real.rpow_add_le_add_rpow`
    simp only [one_mul]
    exact Real.rpow_add_le_add_rpow ha hb hm h
  · -- Case m > 1: `NNReal.rpow_add_le_mul_rpow_add_rpow`
    push Not at h
    have hm1 : 1 ≤ m := le_of_lt h
    have h_pow := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hm1
    exact h_pow

/-- `(‖x‖ + ‖z‖)^m ≤ c_m * (‖x‖^m + ‖z‖^m)` for `m ≥ 0`. -/
lemma norm_rpow_add_le_powerCoeff_mul {E : Type*} [SeminormedAddCommGroup E]
    (m : ℝ) (hm : 0 ≤ m) (x z : E) :
    (‖x‖ + ‖z‖)^m ≤ powerCoeff m * (‖x‖^m + ‖z‖^m) :=
  rpow_add_le_powerCoeff_mul m hm ‖x‖ ‖z‖ (norm_nonneg _) (norm_nonneg _)
end Gaussian
