import Gaussian.RobustBorell.TimeReversal.FactorFacts

/-!
# Real-number inequalities for the witness power bounds

Elementary inequalities in `ε`, `θ`, `η` and `X` used by the Section 6 witness power bounds of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, both in the set case `η = 0` and
for `η > 0`: positivity of `sin ε` and `-log (sin ε)` for `0 < ε < π/2`, bounds on `1/(1+ε)`
and `1/(2(1+ε))`, the exponent comparison `1/2 - 2ε ≤ 1/(2(1+ε))`, and positivity of
`c/4` for the reverse Hölder constant `c`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

lemma sin_pos_of_pos_lt_piDiv2
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    0 < Real.sin ε := by
  have hε_lt_pi : ε < Real.pi := lt_of_lt_of_le hε_lt_piDiv2 (by nlinarith [Real.pi_pos])
  exact Real.sin_pos_of_pos_of_lt_pi hε hε_lt_pi

lemma neg_log_sin_pos_of_pos_lt_piDiv2
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    0 < -Real.log (Real.sin ε) := by
  have hsin_pos : 0 < Real.sin ε := sin_pos_of_pos_lt_piDiv2 hε hε_lt_piDiv2
  have hsin_lt_one : Real.sin ε < 1 := sin_lt_one_of_pos_lt_piDiv2 hε hε_lt_piDiv2
  have hlog_lt_zero : Real.log (Real.sin ε) < 0 := by
    have : Real.log (Real.sin ε) < Real.log 1 := Real.log_lt_log hsin_pos hsin_lt_one
    simpa using (this.trans_eq (by simp))
  exact neg_pos.2 hlog_lt_zero

lemma one_add_pos_of_pos
    {ε : ℝ} (hε : 0 < ε) :
    0 < (1 + ε : ℝ) := by
  linarith

lemma one_div_one_add_nonneg_of_pos
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (1 / (1 + ε) : ℝ) := by
  exact (one_div_pos.2 (one_add_pos_of_pos hε)).le

lemma one_div_one_add_le_one_of_pos
    {ε : ℝ} (hε : 0 < ε) :
    (1 / (1 + ε) : ℝ) ≤ 1 := by
  have hden_ge : (1 : ℝ) ≤ 1 + ε := by
    linarith [hε.le]
  have : (1 / (1 + ε) : ℝ) ≤ (1 / (1 : ℝ)) :=
    one_div_le_one_div_of_le (show (0 : ℝ) < (1 : ℝ) by norm_num) hden_ge
  simpa using this

lemma two_mul_one_add_pos_of_pos
    {ε : ℝ} (hε : 0 < ε) :
    0 < (2 * (1 + ε) : ℝ) := by
  nlinarith [hε]

lemma one_div_two_mul_one_add_eps_nonneg
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (1 / (2 * (1 + ε)) : ℝ) := by
  exact one_div_nonneg.2 (two_mul_one_add_pos_of_pos hε).le

lemma one_div_two_mul_one_add_eps_le_half
    {ε : ℝ} (hε : 0 < ε) :
    (1 : ℝ) / (2 * (1 + ε)) ≤ (1 / 2 : ℝ) := by
  have hden_ge : (2 : ℝ) ≤ 2 * (1 + ε) := by nlinarith [hε.le]
  have : (1 : ℝ) / (2 * (1 + ε)) ≤ 1 / (2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden_ge
  simpa [one_div] using this

lemma half_sub_two_mul_eps_nonneg
    {ε : ℝ} (hε_lt : ε < (1 / 4 : ℝ)) :
    0 ≤ (1 / 2 - 2 * ε : ℝ) := by
  nlinarith [hε_lt]

lemma half_sub_two_mul_eps_le_one
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    (1 / 2 - 2 * ε : ℝ) ≤ 1 := by
  nlinarith [hε0]

lemma one_add_pos_of_pos_right
    {θ : ℝ} (hθ : 0 < θ) :
    0 < (1 + θ : ℝ) := by
  linarith

lemma half_sub_ge_quarter_of_le_quarter
    {η : ℝ} (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) - η := by
  linarith

lemma one_sixteenth_le_sq_half_sub_of_le_quarter
    {η : ℝ} (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    (1 / 16 : ℝ) ≤ ((1 / 2 : ℝ) - η) ^ 2 := by
  have hhalf_sub_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) - η :=
    half_sub_ge_quarter_of_le_quarter hη_le_quarter
  nlinarith [hhalf_sub_ge]

lemma half_sub_pos_of_le_quarter
    {η : ℝ} (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    0 < (1 / 2 : ℝ) - η := by
  linarith

lemma le_one_of_le_half
    {X : ℝ} (hX_half : X ≤ (1 / 2 : ℝ)) :
    X ≤ 1 := by
  linarith

lemma add_le_one_of_le_half_of_le_self
    {X η : ℝ} (hX_half : X ≤ (1 / 2 : ℝ)) (hη_le_X : η ≤ X) :
    X + η ≤ 1 := by
  nlinarith [hX_half, hη_le_X]

lemma add_le_two_mul_left_of_le
    {X η : ℝ} (hη_le_X : η ≤ X) :
    X + η ≤ 2 * X := by
  nlinarith [hη_le_X]

lemma half_sub_two_mul_eps_le_one_div_two_mul_one_add_eps
    {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 - 2 * ε : ℝ) ≤ (1 / (2 * (1 + ε)) : ℝ) := by
  have hden_pos : 0 < (2 * (1 + ε) : ℝ) := two_mul_one_add_pos_of_pos hε
  have hmul : (1 / 2 - 2 * ε : ℝ) * (2 * (1 + ε)) ≤ 1 := by
    nlinarith [hε]
  have hdiv : (1 / 2 - 2 * ε : ℝ) ≤ (1 : ℝ) / (2 * (1 + ε)) := by
    exact (le_div_iff₀ hden_pos).2 hmul
  simpa [one_div] using hdiv

lemma add_one_nonneg_of_nonneg
    {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ C + 1 := by
  linarith

lemma reverseHolderConst_quarter_pos :
    0 < (c * (1 / 4 : ℝ) : ℝ) := by
  nlinarith [reverseHolderConst_pos]

lemma reverseHolderConst_quarter_nonneg :
    0 ≤ (c * (1 / 4 : ℝ) : ℝ) := by
  exact reverseHolderConst_quarter_pos.le

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
