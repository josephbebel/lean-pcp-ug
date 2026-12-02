import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Helpers
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Basics
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Plackett
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.PaperHalfspace
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.BoundByS
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Sharp
import Gaussian.Isoperimetry.Profile
import Gaussian.Measure.Basic
import Gaussian.RobustBorell.TimeReversal.SetFinish
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Time reversal: the norm/noise-sensitivity lemma

The norm/noise-sensitivity lemma (Lemma 5.4) of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*, with explicit constants: for parallel halfspaces `B, B'` and `s > 0`,
`‖P_t 1_B - P_{t+s} 1_B‖₂` is bounded by `C(t)` times the crossflow
`E[1_B (P_t 1_{B'} - P_{t+s} 1_{B'})]`, divided by `(I(γ(B)) I(γ(B')))^{C(t)}`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The explicit constant `C(t)` of the norm/noise-sensitivity lemma:
`max (2π/k_{t+1}) (√(2 F''_ub(2t)) · 2π/k_{t+1}) (2/(1 - e^{-2t}))`, where `F''_ub = FppUb` is the
threshold-uniform upper bound on `F''`. -/
noncomputable def norm_noise_sens_paper_C (t : ℝ) : ℝ :=
  max
    (max
      ((2 * Real.pi) / k_t (t + 1))
      ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t))) * ((2 * Real.pi) / k_t (t + 1))))
    (2 / (1 - Real.exp (-2 * t)))

/-- The explicit constant `max 4 (4 C(t) + 4)` of the small-`s` synchronization proposition,
with `C(t) = norm_noise_sens_paper_C t`. -/
noncomputable def small_s_synchronization_paper_C (t : ℝ) : ℝ :=
  max 4 (4 * norm_noise_sens_paper_C t + 4)

/-!
### Inequalities used in the proof of `norm_noise_sens_paper_bound`

The core inequalities are stated as separate lemmas, which keeps the elaboration of the main
proof fast.
-/

lemma two_pi_div_k_t_le_norm_noise_sens_paper_C (t : ℝ) :
    (2 * Real.pi) / k_t (t + 1) ≤ norm_noise_sens_paper_C t := by
  -- By max dominance in the definition of `norm_noise_sens_paper_C`.
  dsimp [norm_noise_sens_paper_C]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

lemma sqrt_two_FppUb_mul_two_pi_div_k_t_le_norm_noise_sens_paper_C (t : ℝ) :
    (Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t))) * ((2 * Real.pi) / k_t (t + 1)) ≤
      norm_noise_sens_paper_C t := by
  -- By max dominance in the definition of `norm_noise_sens_paper_C`.
  dsimp [norm_noise_sens_paper_C]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma two_div_one_sub_exp_neg_two_le_norm_noise_sens_paper_C (t : ℝ) :
    (2 / (1 - Real.exp (-2 * t))) ≤ norm_noise_sens_paper_C t := by
  dsimp [norm_noise_sens_paper_C]
  exact le_max_right _ _

lemma norm_noise_sens_paper_C_pos (t : ℝ) (ht : 0 < t) : 0 < norm_noise_sens_paper_C t := by
  have hk_pos : 0 < k_t (t + 1) := k_t_pos (t + 1) (by linarith)
  have hpi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have h1 : 0 < (2 * Real.pi) / k_t (t + 1) := div_pos hpi_pos hk_pos
  exact lt_of_lt_of_le h1 (two_pi_div_k_t_le_norm_noise_sens_paper_C (t := t))

lemma small_s_synchronization_paper_C_pos (t : ℝ) : 0 < small_s_synchronization_paper_C t := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hle : (4 : ℝ) ≤ small_s_synchronization_paper_C t := by
    dsimp [small_s_synchronization_paper_C]
    exact le_max_left _ _
  exact lt_of_lt_of_le h4 hle

lemma sqrt_two_FppUb_le_norm_noise_sens_paper_C_mul_k_div_two_pi
    (t : ℝ) (ht : 0 < t) :
    Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t)) ≤
      norm_noise_sens_paper_C t * (k_t (t + 1) / (2 * Real.pi)) := by
  have hk_pos : 0 < k_t (t + 1) := k_t_pos (t + 1) (by linarith)
  have hk_ne : k_t (t + 1) ≠ 0 := ne_of_gt hk_pos
  have h2pi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos

  have hle :
      (Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t))) * ((2 * Real.pi) / k_t (t + 1)) ≤
        norm_noise_sens_paper_C t :=
    sqrt_two_FppUb_mul_two_pi_div_k_t_le_norm_noise_sens_paper_C (t := t)

  have hmul :=
    mul_le_mul_of_nonneg_right hle (by
      have : 0 ≤ (k_t (t + 1) / (2 * Real.pi) : ℝ) := by positivity
      exact this)

  have hcancel :
      ((2 * Real.pi) / k_t (t + 1)) * (k_t (t + 1) / (2 * Real.pi)) = (1 : ℝ) := by
    field_simp [hk_ne, h2pi_ne]

  -- `((sqrt * ((2π)/k)) * (k/(2π))) = sqrt`.
  simpa [mul_assoc, hcancel] using hmul

lemma one_le_norm_noise_sens_paper_C_mul_k_div_two_pi
    (t : ℝ) (ht : 0 < t) :
    (1 : ℝ) ≤ norm_noise_sens_paper_C t * (k_t (t + 1) / (2 * Real.pi)) := by
  have hk_pos : 0 < k_t (t + 1) := k_t_pos (t + 1) (by linarith)
  have hk_ne : k_t (t + 1) ≠ 0 := ne_of_gt hk_pos
  have h2pi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos

  have hle : (2 * Real.pi) / k_t (t + 1) ≤ norm_noise_sens_paper_C t :=
    two_pi_div_k_t_le_norm_noise_sens_paper_C (t := t)
  have hmul :=
    mul_le_mul_of_nonneg_right hle (by
      have : 0 ≤ (k_t (t + 1) / (2 * Real.pi) : ℝ) := by positivity
      exact this)
  have hcancel :
      ((2 * Real.pi) / k_t (t + 1)) * (k_t (t + 1) / (2 * Real.pi)) = (1 : ℝ) := by
    field_simp [hk_ne, h2pi_ne]
  simpa [mul_assoc, hcancel] using hmul

/-- For `t, s > 0`, the rectangle-probability decrement `F_{uv}(t) - F_{uv}(t+s)` divided by
`(φ(u)φ(v))^{C(t)}` is at least `min(s,1) · k_{t+1}/(2π)`. -/
lemma rectProbExpNeg_sub_div_pdfPow_ge_min_mul_k_div_two_pi
    (u v t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    (NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
          NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) /
        ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t)) ≥
      (min s 1) * (k_t (t + 1) / (2 * Real.pi)) := by
  set C : ℝ := norm_noise_sens_paper_C t
  set φuv : ℝ := stdNormalPDF u * stdNormalPDF v
  set p : ℝ := 2 / (1 - Real.exp (-2 * t))

  have hφuv_pos : 0 < φuv := mul_pos (stdNormalPDF_pos u) (stdNormalPDF_pos v)
  have hφuv_le_one : φuv ≤ 1 := by
    have hu : stdNormalPDF u ≤ 1 := stdNormalPDF_le_one u
    have hv : stdNormalPDF v ≤ 1 := stdNormalPDF_le_one v
    have hnv : 0 ≤ stdNormalPDF v := stdNormalPDF_nonneg v
    have : stdNormalPDF u * stdNormalPDF v ≤ 1 * 1 :=
      mul_le_mul hu hv hnv (by norm_num)
    simpa [φuv] using this

  have hp_le_C : p ≤ C := by
    -- `C` dominates the paper exponent `p`.
    have : p ≤ norm_noise_sens_paper_C t := by
      simpa [p] using (two_div_one_sub_exp_neg_two_le_norm_noise_sens_paper_C (t := t))
    simpa [C] using this

  have hrect_lower :
      (NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
          NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) ≥
        min s 1 * (k_t (t + 1) / (2 * Real.pi)) *
          Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) :=
    NormNoiseSensPaper.rectProbExpNeg_sub_ge_min_mul_k_t_exp (u := u) (v := v) (t := t) (s := s) ht hs

  have hexp_ge_profile :
      Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) ≥ φuv ^ p := by
    simpa [φuv, p] using
      (NormNoiseSensPaper.exp_neg_u2v2_div_one_sub_exp_neg_two_ge_pdf_mul_rpow (u := u) (v := v) (t := t) ht)

  have hpow_div_ge_one : (1 : ℝ) ≤ (φuv ^ p) / (φuv ^ C) := by
    have hpow_le : φuv ^ C ≤ φuv ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hφuv_pos hφuv_le_one hp_le_C
    have hden_pos : 0 < (φuv ^ C) := Real.rpow_pos_of_pos hφuv_pos _
    have hmul :=
      mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.2 (le_of_lt hden_pos))
    have hden_ne : (φuv ^ C) ≠ 0 := ne_of_gt hden_pos
    simpa [div_eq_mul_inv, mul_assoc, hden_ne] using hmul

  have hexp_ratio_ge_one :
      (1 : ℝ) ≤ Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) / (φuv ^ C) := by
    have hden_pos : 0 < (φuv ^ C) := Real.rpow_pos_of_pos hφuv_pos _
    have hmul :=
      mul_le_mul_of_nonneg_right hexp_ge_profile (inv_nonneg.2 (le_of_lt hden_pos))
    have h1 :
        (φuv ^ p) / (φuv ^ C) ≤
          Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) / (φuv ^ C) := by
      simpa [div_eq_mul_inv, mul_assoc] using hmul
    exact le_trans hpow_div_ge_one h1

  have hconst_nonneg : 0 ≤ (min s 1) * (k_t (t + 1) / (2 * Real.pi) : ℝ) := by
    have hs_nonneg : 0 ≤ (min s 1 : ℝ) := by
      have hs0 : 0 ≤ s := le_of_lt hs
      have h10 : (0 : ℝ) ≤ 1 := by norm_num
      exact le_min hs0 h10
    have hk_pos : 0 < (k_t (t + 1) / (2 * Real.pi) : ℝ) := by
      have hk : 0 < k_t (t + 1) := k_t_pos (t + 1) (by linarith)
      have h2pi : 0 < (2 * Real.pi : ℝ) := by positivity
      exact div_pos hk h2pi
    exact mul_nonneg hs_nonneg (le_of_lt hk_pos)

  have hconst_le :
      (min s 1) * (k_t (t + 1) / (2 * Real.pi)) ≤
        (min s 1) * (k_t (t + 1) / (2 * Real.pi)) *
          (Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) / (φuv ^ C)) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ratio_ge_one hconst_nonneg
    simpa [mul_assoc, one_mul] using hmul

  have hrect_div :
      (min s 1) * (k_t (t + 1) / (2 * Real.pi)) *
          (Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) / (φuv ^ C)) ≤
        (NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
              NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) / (φuv ^ C) := by
    have hden_pos : 0 < (φuv ^ C) := Real.rpow_pos_of_pos hφuv_pos _
    have hmul :=
      mul_le_mul_of_nonneg_right hrect_lower (inv_nonneg.2 (le_of_lt hden_pos))
    simpa [div_eq_mul_inv, mul_assoc, φuv, C] using hmul

  have :
      (min s 1) * (k_t (t + 1) / (2 * Real.pi)) ≤
        (NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
              NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) / (φuv ^ C) :=
    le_trans hconst_le hrect_div
  -- Rewrite `φuv^C` as `((stdNormalPDF u * stdNormalPDF v)^C)`.
  simpa [φuv, C] using this

/-- For `a ≠ 0` and `t, s > 0`, `‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ s √(2 F''_ub(2t))` for the halfspace
`B = {⟪a,x⟫ ≥ b}`. -/
lemma l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_s_mul_sqrt_two_FppUb
    (a : Fin n → ℝ) (b : ℝ) (t s : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2)
    (ht : 0 < t) (hs : 0 < s) :
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n (t + s)
          (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
      s * Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t)) := by
  -- Abbreviate the threshold `u = b / σ`.
  set u : ℝ := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  have ht_le : 0 ≤ t := le_of_lt ht
  have hs_le : 0 ≤ s := le_of_lt hs

  have hInt_eq :
      (∫ x : Fin n → ℝ,
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x -
              ornsteinUhlenbeck' n (t + s)
                (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x) ^ 2 ∂gaussianPi n) =
        NormNoiseSensPaper.rectProbExpNeg (u := u) (v := u) (2 * t) -
          2 * NormNoiseSensPaper.rectProbExpNeg (u := u) (v := u) (2 * t + s) +
            NormNoiseSensPaper.rectProbExpNeg (u := u) (v := u) (2 * t + 2 * s) := by
    -- The diagonal second-difference identity for the time-shift distance.
    simpa [u] using
      (NormNoiseSensPaper.integral_sq_ornsteinUhlenbeck'_halfspace_timeShift_eq_rectProbExpNeg_diag_secondDiff
        (n := n) (a := a) (b := b) (t := t) (s := s) hσ_pos ht_le hs_le)

  have hInt_le :
      (∫ x : Fin n → ℝ,
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x -
              ornsteinUhlenbeck' n (t + s)
                (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x) ^ 2 ∂gaussianPi n) ≤
        2 * s ^ 2 * NormNoiseSensPaper.FppUb (2 * t) := by
    have hrect :=
      NormNoiseSensPaper.rectProbExpNeg_diag_secondDiff_le (a := u) (t := t) (s := s) ht hs_le
    -- Rewrite the goal’s integral into the diagonal second difference.
    simpa [hInt_eq] using hrect

  -- Convert the integral bound into an `L²` bound.
  have hL2_le_sqrt :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}))
          (ornsteinUhlenbeck' n (t + s)
            (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        Real.sqrt (2 * s ^ 2 * NormNoiseSensPaper.FppUb (2 * t)) := by
    simp only [l2Dist, gaussianL2Distance']
    exact Real.sqrt_le_sqrt hInt_le

  -- Simplify `sqrt(2*s^2*FppUb)` to `s*sqrt(2*FppUb)` using `s ≥ 0`.
  have hs0 : 0 ≤ s := hs_le
  have hFppUb_nonneg : 0 ≤ NormNoiseSensPaper.FppUb (2 * t) := by
    have : 0 < 2 * t := by linarith
    exact NormNoiseSensPaper.FppUb_nonneg (t := 2 * t) this
  have hsqrt :
      Real.sqrt (2 * s ^ 2 * NormNoiseSensPaper.FppUb (2 * t)) =
        s * Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t)) := by
    have hnonneg : 0 ≤ 2 * NormNoiseSensPaper.FppUb (2 * t) := by
      have : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
      exact mul_nonneg this hFppUb_nonneg
    have hsqr : Real.sqrt (s ^ 2) = s := by
      simpa [pow_two, abs_of_nonneg hs0] using (Real.sqrt_sq_eq_abs s)
    have : 2 * s ^ 2 * NormNoiseSensPaper.FppUb (2 * t) =
        (s ^ 2) * (2 * NormNoiseSensPaper.FppUb (2 * t)) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg s) (2 * NormNoiseSensPaper.FppUb (2 * t)), hsqr]

  simpa [hsqrt] using hL2_le_sqrt

/-- The core of `norm_noise_sens_paper_bound`, for `a ≠ 0` and `t, s > 0`: with
`u = b/‖a‖`, `v = c/‖a‖`, the time-shift distance of `P_t 1_B` (`B = {⟪a,x⟫ ≥ b}`) is at most
`C(t)` times the rectangle-probability decrement
`P_{e^{-t}}[X ≥ u, Y ≥ v] - P_{e^{-(t+s)}}[X ≥ u, Y ≥ v]`, divided by `(φ(u)φ(v))^{C(t)}`. -/
lemma l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_norm_noise_sens_paper_C_mul_rectDiff_div_pdfPow
    (a : Fin n → ℝ) (b c : ℝ) (t s : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2)
    (ht : 0 < t) (hs : 0 < s) :
    let u : ℝ := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)
    let v : ℝ := c / Real.sqrt (∑ i : Fin n, (a i) ^ 2)
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n (t + s)
          (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
      norm_noise_sens_paper_C t *
          ((bivariateGaussian (Real.exp (-t))).real (Set.Ici (u, v)) -
              (bivariateGaussian (Real.exp (-(t + s)))).real (Set.Ici (u, v))) /
            ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t)) := by
  intro u v
  have hC_pos : 0 < norm_noise_sens_paper_C t := by
    have hk_pos : 0 < k_t (t + 1) := k_t_pos (t + 1) (by linarith)
    have hpi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
    have h1 : 0 < (2 * Real.pi) / k_t (t + 1) := div_pos hpi_pos hk_pos
    exact lt_of_lt_of_le h1 (two_pi_div_k_t_le_norm_noise_sens_paper_C (t := t))
  have hC_nonneg : 0 ≤ norm_noise_sens_paper_C t := le_of_lt hC_pos

  have hrect_div_ge :
      (NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
            NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) /
          ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t)) ≥
        (min s 1) * (k_t (t + 1) / (2 * Real.pi)) :=
    rectProbExpNeg_sub_div_pdfPow_ge_min_mul_k_div_two_pi (u := u) (v := v) (t := t) (s := s) ht hs

  -- Case split as in the paper: `s ≤ 1` uses the linear-in-`s` `L²` bound, otherwise use `L² ≤ 1`.
  by_cases hs1 : s ≤ 1
  · have hmin : min s 1 = s := min_eq_left hs1
    have hrect_div_ge' :
        s * (k_t (t + 1) / (2 * Real.pi)) ≤
          (NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
                NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) /
            ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t)) := by
      simpa [hmin, ge_iff_le] using hrect_div_ge

    have hL2_le :
        l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}))
            (ornsteinUhlenbeck' n (t + s)
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
          s * Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t)) :=
      l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_s_mul_sqrt_two_FppUb
        (n := n) (a := a) (b := b) (t := t) (s := s) hσ_pos ht hs

    have hs_nonneg : 0 ≤ s := le_of_lt hs
    have hsqrt_le :
        s * Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t)) ≤
          s * (norm_noise_sens_paper_C t * (k_t (t + 1) / (2 * Real.pi))) := by
      exact mul_le_mul_of_nonneg_left
        (sqrt_two_FppUb_le_norm_noise_sens_paper_C_mul_k_div_two_pi (t := t) ht) hs_nonneg

    have hstep :
        s * (norm_noise_sens_paper_C t * (k_t (t + 1) / (2 * Real.pi))) ≤
          (norm_noise_sens_paper_C t) *
            ((NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
                  NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) /
                ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t))) := by
      have := mul_le_mul_of_nonneg_left hrect_div_ge' hC_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using this

    -- Unfold `rectProbExpNeg` to match `bivariateGaussian`.
    have hrect_rewrite :
        NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
            NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s) =
          (bivariateGaussian (Real.exp (-t))).real (Set.Ici (u, v)) -
            (bivariateGaussian (Real.exp (-(t + s)))).real (Set.Ici (u, v)) := by
      simp [NormNoiseSensPaper.rectProbExpNeg]

    have :=
      le_trans hL2_le (le_trans hsqrt_le hstep)
    simpa [hrect_rewrite, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  · have hs1' : 1 ≤ s := le_of_not_ge hs1
    have hmin : min s 1 = (1 : ℝ) := min_eq_right hs1'
    have hrect_div_ge' :
        (k_t (t + 1) / (2 * Real.pi)) ≤
          (NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
                NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) /
            ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t)) := by
      simpa [hmin, ge_iff_le] using hrect_div_ge

    have hB_meas : MeasurableSet ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) := by
      -- A linear halfspace is measurable.
      exact measurableSet_of_IsHalfspace (n := n) _ ⟨a, b, rfl⟩
    have hL2_le_one :
        l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}))
            (ornsteinUhlenbeck' n (t + s)
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ 1 :=
      l2Dist_ornsteinUhlenbeck'_gaussianIndicator_le_one (n := n)
        ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) hB_meas t s

    have h1_le :
        (1 : ℝ) ≤ (norm_noise_sens_paper_C t) * (k_t (t + 1) / (2 * Real.pi)) :=
      one_le_norm_noise_sens_paper_C_mul_k_div_two_pi (t := t) ht
    have hmul2 :
        (norm_noise_sens_paper_C t) * (k_t (t + 1) / (2 * Real.pi)) ≤
          (norm_noise_sens_paper_C t) *
            ((NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
                  NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) /
                ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t))) := by
      have := mul_le_mul_of_nonneg_left hrect_div_ge' hC_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using this

    have hRhs_ge_one :
        (1 : ℝ) ≤
          (norm_noise_sens_paper_C t) *
            ((NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
                  NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s)) /
                ((stdNormalPDF u * stdNormalPDF v) ^ (norm_noise_sens_paper_C t))) :=
      le_trans h1_le hmul2

    have hrect_rewrite :
        NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) t -
            NormNoiseSensPaper.rectProbExpNeg (u := u) (v := v) (t + s) =
          (bivariateGaussian (Real.exp (-t))).real (Set.Ici (u, v)) -
            (bivariateGaussian (Real.exp (-(t + s)))).real (Set.Ici (u, v)) := by
      simp [NormNoiseSensPaper.rectProbExpNeg]

    have :=
      le_trans hL2_le_one hRhs_ge_one
    simpa [hrect_rewrite, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

set_option maxHeartbeats 600000 in
/--
Lemma 5.4 of Mossel–Neeman (the norm/noise-sensitivity lemma), with the explicit constant
`C = norm_noise_sens_paper_C t`, for `t > 0`.

For parallel halfspaces `B = {⟪a,x⟫ ≥ b}`, `B' = {⟪a,x⟫ ≥ c}` of Gaussian measure in `(0,1)`
and any `s > 0`, the `L²` time-shift distance `‖P_t 1_B - P_{t+s} 1_B‖₂` is at most `C` times
the crossflow `E[1_B (P_t 1_{B'} - P_{t+s} 1_{B'})]`, divided by `(I(γ(B)) I(γ(B')))^C`, where
`I = gaussianIsoProfile`.

This is the form used in the proof of the small-`s` synchronization proposition
(Proposition 5.3).
-/
theorem norm_noise_sens_paper_bound
    (t : ℝ) (ht : 0 < t) :
    ∀ (B B' : Set (Fin n → ℝ)),
      IsHalfspace B →
      IsHalfspace B' →
      gaussianMeasure' n B ∈ Set.Ioo (0 : ℝ) 1 →
      gaussianMeasure' n B' ∈ Set.Ioo (0 : ℝ) 1 →
      (∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B' = {x | ∑ i : Fin n, a i * x i ≥ c}) →
      ∀ (s : ℝ), 0 < s →
        l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
            (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
          norm_noise_sens_paper_C t *
            (gaussianMean n (fun x =>
              gaussianIndicator (n := n) B x *
                (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
                  ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x))) /
            ((gaussianIsoProfile (gaussianMeasure' n B) *
                gaussianIsoProfile (gaussianMeasure' n B')) ^ (norm_noise_sens_paper_C t)) := by
  classical
  set C : ℝ := norm_noise_sens_paper_C t with hC_def
  intro B B' hB hB' hμB hμB' hparallel s hs
  rcases hparallel with ⟨a, b, c, rfl, rfl⟩
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 :=
    NormNoiseSensPaper.sum_sq_pos_of_gaussianMeasure'_halfspace_mem_Ioo (n := n) (a := a) (b := b) hμB
  let u : ℝ := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  let v : ℝ := c / Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  have hcross :
      gaussianMean n (fun x =>
          gaussianIndicator (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) x *
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ c})) x -
              ornsteinUhlenbeck' n (t + s)
                (gaussianIndicator (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ c})) x)) =
        (bivariateGaussian (Real.exp (-t))).real (Set.Ici (u, v)) -
          (bivariateGaussian (Real.exp (-(t + s)))).real (Set.Ici (u, v)) := by
    simpa [u, v] using
      (NormNoiseSensPaper.gaussianMean_halfspace_mul_ornsteinUhlenbeck'_halfspace_sub_eq_bivariateGaussian_real_sub
        (n := n) (a := a) (b := b) (c := c) (t := t) (s := s) hσ_pos)
  have hI_B :
      gaussianIsoProfile
          (gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})) =
        stdNormalPDF u := by
    simpa [u] using
      (NormNoiseSensPaper.gaussianIsoProfile_gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := b) hσ_pos)
  have hI_B' :
      gaussianIsoProfile
          (gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ c})) =
        stdNormalPDF v := by
    simpa [v] using
      (NormNoiseSensPaper.gaussianIsoProfile_gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := c) hσ_pos)
  -- Reduce the target inequality to the bivariate rectangle probability difference.
  have hmain :
      l2Dist (ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}))
          (ornsteinUhlenbeck' n (t + s)
            (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        C *
            ((bivariateGaussian (Real.exp (-t))).real (Set.Ici (u, v)) -
              (bivariateGaussian (Real.exp (-(t + s)))).real (Set.Ici (u, v))) /
          ((stdNormalPDF u * stdNormalPDF v) ^ C) := by
    simpa [hC_def, u, v] using
      (l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_norm_noise_sens_paper_C_mul_rectDiff_div_pdfPow
        (n := n) (a := a) (b := b) (c := c) (t := t) (s := s) hσ_pos ht hs)
  -- Rewrite the `gaussianMean` crossflow term and the `I(γ(B))` denominators to match `hmain`.
  simpa [hC_def, hcross, hI_B, hI_B', mul_assoc, mul_left_comm, mul_comm] using hmain

/-- The norm/noise-sensitivity lemma with the constant hidden behind an existential; see
`norm_noise_sens_paper_bound`. -/
theorem norm_noise_sens_paper
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B B' : Set (Fin n → ℝ)),
        IsHalfspace B →
        IsHalfspace B' →
        gaussianMeasure' n B ∈ Set.Ioo (0 : ℝ) 1 →
        gaussianMeasure' n B' ∈ Set.Ioo (0 : ℝ) 1 →
        (∃ (a : Fin n → ℝ) (b c : ℝ),
          B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
          B' = {x | ∑ i : Fin n, a i * x i ≥ c}) →
        ∀ (s : ℝ), 0 < s →
          l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
              (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
            C *
              (gaussianMean n (fun x =>
                gaussianIndicator (n := n) B x *
                  (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
                    ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x))) /
              ((gaussianIsoProfile (gaussianMeasure' n B) *
                  gaussianIsoProfile (gaussianMeasure' n B')) ^ C) := by
  classical
  refine ⟨norm_noise_sens_paper_C t, norm_noise_sens_paper_C_pos (t := t) ht, ?_⟩
  intro B B' hB hB' hμB hμB' hparallel s hs
  simpa using
    (norm_noise_sens_paper_bound (n := n) (t := t) ht B B' hB hB' hμB hμB' hparallel s hs)

end

end Gaussian.RobustBorell
