import ForMathlib.Analysis.SpecialFunctions.ExponentialBounds
import Hardness.FourToOne.Prelim.ParameterChoice
import Mathlib.Tactic

/-!
# Numerical comparison for the Step 3 window estimate

The exponential comparison in the archived proof of Lemma 6.51 holds
exactly for integer zoom at least four. In that range it also absorbs the
finite window factor when the window has codimension at most the zoom and
the error exponent is strictly larger than the codimension.
-/

namespace Hardness.FourToOne.Inner.RawWindows

noncomputable section

/-- The exact logarithmic requirement for absorbing a positive window
factor into the proof's exponential threshold. -/
theorem step3_window_threshold_iff (q : ℕ) {mass : ℝ} (hmass : 0 < mass) :
    Real.exp (-((q : ℝ) ^ 4)) ≤ mass * Real.exp (-(3 * (q : ℝ) ^ 3)) / 8 ↔
      Real.log 8 - Real.log mass ≤ (q : ℝ) ^ 3 * ((q : ℝ) - 3) := by
  rw [show mass * Real.exp (-(3 * (q : ℝ) ^ 3)) / 8 =
      (mass / 8) * Real.exp (-(3 * (q : ℝ) ^ 3)) by ring,
    ForMathlib.exp_le_mul_exp_iff (div_pos hmass (by norm_num)),
    Real.log_div hmass.ne' (by norm_num)]
  constructor <;> intro h <;> nlinarith only [h]

/-- For (q ≥ 4) the comparison absorbs a factor as small as (2^{-(q+1)}). -/
theorem step3_window_threshold_of_half_pow {q : ℕ} (hq : 4 ≤ q) :
    Real.exp (-((q : ℝ) ^ 4)) ≤
      (1 / 2 : ℝ) ^ (q + 1) * Real.exp (-(3 * (q : ℝ) ^ 3)) / 8 := by
  apply (step3_window_threshold_iff q (by positivity)).2
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog8, Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one]
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have h2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR, sq_nonneg ((q : ℝ) - 4)]
  have hcube : (q : ℝ) + 4 ≤ (q : ℝ) ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q), hqR]
  have hle : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 * ((q : ℝ) - 3) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (q : ℝ) + 4),
    hcube, hle]

theorem exp_neg_fourth_le_exp_neg_three_cube_div_eight_iff (q : ℕ) :
    Real.exp (-((q : ℝ) ^ 4)) ≤ Real.exp (-(3 * (q : ℝ) ^ 3)) / 8 ↔ 4 ≤ q := by
  constructor
  · intro h
    have hlog := (step3_window_threshold_iff q (mass := 1) one_pos).1 (by simpa only [one_mul] using h)
    rw [Real.log_one, sub_zero] at hlog
    by_contra hq
    have hqR : (q : ℝ) ≤ 3 := by exact_mod_cast (show q ≤ 3 by omega)
    have hnonpos : (q : ℝ) ^ 3 * ((q : ℝ) - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hqR)
    exact (not_lt_of_ge (hlog.trans hnonpos)) (Real.log_pos (by norm_num))
  · intro hq
    refine (step3_window_threshold_of_half_pow hq).trans ?_
    have hmass : (1 / 2 : ℝ) ^ (q + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le)
      (by norm_num)

/-- A window with codimension at most (q) retains at least
(2^{-(q+1)}) after the error term (2^{-s}), provided (w < s). -/
theorem half_pow_succ_le_window_difference {q w s : ℕ} (hwq : w ≤ q) (hws : w < s) :
    (1 / 2 : ℝ) ^ (q + 1) ≤ (1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s := by
  calc
    (1 / 2 : ℝ) ^ (q + 1) ≤ (1 / 2 : ℝ) ^ (w + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hwq)
    _ = (1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ (w + 1) := by rw [pow_succ]; ring
    _ ≤ (1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s :=
      sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hws) _

theorem step3_window_threshold {q w s : ℕ} (hq : 4 ≤ q) (hwq : w ≤ q) (hws : w < s) :
    Real.exp (-((q : ℝ) ^ 4)) ≤
      ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s) * Real.exp (-(3 * (q : ℝ) ^ 3)) / 8 :=
  (step3_window_threshold_of_half_pow hq).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (half_pow_succ_le_window_difference hwq hws)
        (Real.exp_pos _).le) (by norm_num))

/-- Condition 3.9 has a zoom-one instance that fails the displayed
unscaled exponential comparison. -/
theorem exists_condition39_failing_step3_threshold {C : ℝ} (hC : 40 ≤ C) :
    ∃ P : Condition39 C, Real.exp (-(3 * (P.q₀ : ℝ) ^ 3)) / 8 <
      Real.exp (-((P.q₀ : ℝ) ^ 4)) := by
  refine ⟨condition39AtOne C hC, ?_⟩
  apply lt_of_not_ge
  rw [exp_neg_fourth_le_exp_neg_three_cube_div_eight_iff]
  change ¬ 4 ≤ (1 : ℕ)
  omega

end

end Hardness.FourToOne.Inner.RawWindows
