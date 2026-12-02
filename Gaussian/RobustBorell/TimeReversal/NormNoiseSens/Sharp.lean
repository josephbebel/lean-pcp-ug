import Gaussian.RobustBorell.Halfspace.AffineOU
import Gaussian.CDF.Lipschitz
import Gaussian.Measure.Basic
import Gaussian.Measure.Moments

set_option backward.isDefEq.respectTransparency false

/-!
# Time reversal: quantitative noise sensitivity for halfspaces (in `L²`)

For a halfspace `B = {x | ⟨a,x⟩ ≥ b}` with `‖a‖₂ = 1`, this file sharpens the trivial bound
`‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ 1` to

`‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ C(t,b) * |s|`,

with `C(t,b) = (2π)^{-1/2} (2e^{2t}/(e^t - 1)^{3/2} + 2|b|/(1 - e^{-t})^{3/2})`, for `t > 0` and
`|s| ≤ min (t/2) (1/2)` (so that `t + s > 0` and `exp` can be linearized). The proof writes
`P_t 1_B(x) = Φ(k_t(t) ⟨a,x⟩ - b/√(1-e^{-2t}))`, uses that `Φ` is `(2π)^{-1/2}`-Lipschitz, and
bounds the change of the two coefficients in `t`. The bound with isoperimetric-profile weights
used by Mossel–Neeman is `norm_noise_sens_paper_bound` in
`Gaussian.RobustBorell.TimeReversal.SmallS.NormNoise`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

lemma halfspace_measurableSet (a : Fin n → ℝ) (b : ℝ) :
    MeasurableSet {x : Fin n → ℝ | (∑ i : Fin n, a i * x i) ≥ b} := by
  apply measurableSet_le measurable_const
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

lemma integral_linearFunctional_eq_zero
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1) :
    (∫ x : Fin n → ℝ, Gaussian.linearFunctional a x ∂(gaussianPi n)) = 0 := by
  classical
  have h_map :
      Measure.map (Gaussian.linearFunctional a) (gaussianPi n) =
        ProbabilityTheory.gaussianReal 0 1 := by
    change Measure.map (Gaussian.linearFunctional a)
        (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) =
      ProbabilityTheory.gaussianReal 0 1
    exact Gaussian.gaussianPi_map_linearFunctional (n := n) a ha_norm
  have h_meas : Measurable (Gaussian.linearFunctional a) := Gaussian.linearFunctional_measurable a
  have hpush :
      (∫ x : Fin n → ℝ, Gaussian.linearFunctional a x ∂(gaussianPi n)) =
        ∫ u : ℝ, u ∂(Measure.map (Gaussian.linearFunctional a) (gaussianPi n)) := by
    simpa using
      (MeasureTheory.integral_map h_meas.aemeasurable measurable_id.aestronglyMeasurable
        (μ := gaussianPi n) (f := fun u : ℝ => u)).symm
  -- reduce to the 1D standard Gaussian
  calc
    (∫ x : Fin n → ℝ, Gaussian.linearFunctional a x ∂(gaussianPi n))
        = ∫ u : ℝ, u ∂(Measure.map (Gaussian.linearFunctional a) (gaussianPi n)) := hpush
    _ = ∫ u : ℝ, u ∂(ProbabilityTheory.gaussianReal 0 1) := by simp [h_map]
    _ = 0 := (gaussian_moments).1

lemma integral_linearFunctional_sq_eq_one
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1) :
    (∫ x : Fin n → ℝ, (Gaussian.linearFunctional a x) ^ 2 ∂(gaussianPi n)) = 1 := by
  classical
  have h_map :
      Measure.map (Gaussian.linearFunctional a) (gaussianPi n) =
        ProbabilityTheory.gaussianReal 0 1 := by
    change Measure.map (Gaussian.linearFunctional a)
        (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) =
      ProbabilityTheory.gaussianReal 0 1
    exact Gaussian.gaussianPi_map_linearFunctional (n := n) a ha_norm
  have h_meas : Measurable (Gaussian.linearFunctional a) := Gaussian.linearFunctional_measurable a
  have hpush :
      (∫ x : Fin n → ℝ, (Gaussian.linearFunctional a x) ^ 2 ∂(gaussianPi n)) =
        ∫ u : ℝ, u ^ 2 ∂(Measure.map (Gaussian.linearFunctional a) (gaussianPi n)) := by
    simpa using
      (MeasureTheory.integral_map h_meas.aemeasurable
        ((measurable_id.pow_const 2).aestronglyMeasurable) (μ := gaussianPi n)
          (f := fun u : ℝ => u ^ 2)).symm
  calc
    (∫ x : Fin n → ℝ, (Gaussian.linearFunctional a x) ^ 2 ∂(gaussianPi n))
        = ∫ u : ℝ, u ^ 2 ∂(Measure.map (Gaussian.linearFunctional a) (gaussianPi n)) := hpush
    _ = ∫ u : ℝ, u ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) := by simp [h_map]
    _ = 1 := (gaussian_moments).2

lemma exp_two_mul_add (t s : ℝ) : Real.exp (2 * (t + s)) = Real.exp (2 * t) * Real.exp (2 * s) := by
  rw [mul_add, Real.exp_add]

lemma exp_neg_two_mul_add (t s : ℝ) :
    Real.exp (-2 * (t + s)) = Real.exp (-2 * t) * Real.exp (-2 * s) := by
  have h : -2 * (t + s) = -2 * t + -2 * s := by ring
  rw [h, Real.exp_add]

lemma abs_exp_two_mul_sub_one_le (s : ℝ) (hs : |2 * s| ≤ 1) :
    |Real.exp (2 * s) - 1| ≤ 4 * |s| := by
  have h : |Real.exp (2 * s) - 1| ≤ 2 * |2 * s| :=
    Real.abs_exp_sub_one_le (x := 2 * s) hs
  have habs : |2 * s| = 2 * |s| := by rw [abs_mul]; simp
  calc
    |Real.exp (2 * s) - 1| ≤ 2 * |2 * s| := h
    _ = 2 * (2 * |s|) := by rw [habs]
    _ = 4 * |s| := by ring

lemma abs_exp_neg_two_mul_sub_one_le (s : ℝ) (hs : |-2 * s| ≤ 1) :
    |Real.exp (-2 * s) - 1| ≤ 4 * |s| := by
  have h : |Real.exp (-2 * s) - 1| ≤ 2 * |-2 * s| :=
    Real.abs_exp_sub_one_le (x := -2 * s) hs
  have habs : |-2 * s| = 2 * |s| := by rw [abs_mul, abs_neg]; simp
  calc
    |Real.exp (-2 * s) - 1| ≤ 2 * |-2 * s| := h
    _ = 2 * (2 * |s|) := by rw [habs]
    _ = 4 * |s| := by ring

/-- If `x, y ≥ m > 0`, then `|1/√x - 1/√y| ≤ |x - y| / (2 m^{3/2})`. -/
lemma abs_inv_sqrt_sub_inv_sqrt_le_of_le
    {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |(1 / Real.sqrt x) - (1 / Real.sqrt y)| ≤ |x - y| / (2 * m ^ (3 / 2 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have hx0' : 0 ≤ x := hx0.le
  have hy0' : 0 ≤ y := hy0.le
  have hmx : Real.sqrt m ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hmy : Real.sqrt m ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have hsm0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hsum_ne : Real.sqrt x + Real.sqrt y ≠ 0 := by
    nlinarith [hsx0, hsy0]

  -- `1/√x - 1/√y = (y - x)/(√x √y (√x + √y))`
  have hid :
      (1 / Real.sqrt x) - (1 / Real.sqrt y) =
        (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    field_simp [hsx0.ne', hsy0.ne', hsum_ne]
    ring_nf
    simp [Real.sq_sqrt hx0', Real.sq_sqrt hy0']

  -- the denominator is at least `2 m^{3/2}`
  have hden_lb :
      (2 * m ^ (3 / 2 : ℝ)) ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
    have hsum_lb : 2 * Real.sqrt m ≤ Real.sqrt x + Real.sqrt y := by linarith
    have hprod_lb : (Real.sqrt m) * (Real.sqrt m) ≤ Real.sqrt x * Real.sqrt y := by
      exact mul_le_mul hmx hmy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hm32 :
        m ^ (3 / 2 : ℝ) = Real.sqrt m * (Real.sqrt m * Real.sqrt m) := by
      have hm0 : 0 ≤ m := hm.le
      have hsqm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0
      calc
        m ^ (3 / 2 : ℝ) = m ^ (1 : ℝ) * m ^ (1 / 2 : ℝ) := by
          have h32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
          rw [h32, Real.rpow_add hm]
        _ = m * Real.sqrt m := by simp [Real.sqrt_eq_rpow]
        _ = (Real.sqrt m * Real.sqrt m) * Real.sqrt m := by rw [hsqm]
        _ = Real.sqrt m * (Real.sqrt m * Real.sqrt m) := by ring
    -- `2 m^{3/2} = (2√m)(√m √m)`
    calc
      2 * m ^ (3 / 2 : ℝ)
          = (2 * Real.sqrt m) * (Real.sqrt m * Real.sqrt m) := by
              simp [hm32, mul_left_comm, mul_comm]
      _ ≤ (Real.sqrt x + Real.sqrt y) * (Real.sqrt x * Real.sqrt y) := by
              have h1 := mul_le_mul hsum_lb hprod_lb (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                (by nlinarith [Real.sqrt_nonneg m])
              simpa [mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm, add_assoc] using h1
      _ = Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by ring

  rw [hid]
  have hden_pos : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
    have hsum : 0 < Real.sqrt x + Real.sqrt y := by linarith [hsx0, hsy0]
    have hprod : 0 < Real.sqrt x * Real.sqrt y := mul_pos hsx0 hsy0
    exact mul_pos hprod hsum
  have hden_pos2 : 0 < 2 * m ^ (3 / 2 : ℝ) := by
    have : 0 < m ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hm _
    linarith
  -- `|(y - x)/D| ≤ |x - y|/(2 m^{3/2})` by the lower bound on the denominator
  have hmain :
      |(y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))| ≤
        |y - x| / (2 * m ^ (3 / 2 : ℝ)) := by
    have hrec :
        1 / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) ≤ 1 / (2 * m ^ (3 / 2 : ℝ)) :=
      one_div_le_one_div_of_le hden_pos2 hden_lb
    rw [abs_div]
    have hsqx_pos : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have hsqy_pos : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
    have hden_nonneg : 0 ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := le_of_lt hden_pos
    rw [abs_of_nonneg hden_nonneg]
    have := mul_le_mul_of_nonneg_left hrec (abs_nonneg (y - x))
    rwa [mul_one_div, mul_one_div] at this
  have hfinal : |(y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))| ≤
      |x - y| / (2 * m ^ (3 / 2 : ℝ)) := by
    rw [abs_sub_comm] at hmain
    exact hmain
  exact hfinal

/-- For `t > 0`, `|s| ≤ t/2` and `|s| ≤ 1/2`:
`|k_t(t+s) - k_t(t)| ≤ 2e^{2t}/(e^t - 1)^{3/2} · |s|`. -/
private lemma abs_k_t_sub_le
    (t s : ℝ) (ht : 0 < t)
    (hs_time : |s| ≤ t / 2)
    (hs_small : |s| ≤ 1 / 2) :
    |k_t (t + s) - k_t t| ≤ (2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) * |s| := by
  have ht' : 0 < t + s := by
    have hs_neg : -(t / 2) ≤ s := by
      have h1 : -|s| ≤ s := neg_abs_le s
      have h2 : -|s| ≥ -(t / 2) := by linarith [hs_time]
      linarith
    linarith
  have hk (u : ℝ) (hu : 0 < u) : k_t u = 1 / Real.sqrt (Real.exp (2 * u) - 1) := by
    simp [k_t, k_t', (not_le.mpr hu)]
  have hx_lb : Real.exp t - 1 ≤ Real.exp (2 * t) - 1 := by
    have : Real.exp t ≤ Real.exp (2 * t) := by
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hy_lb : Real.exp t - 1 ≤ Real.exp (2 * (t + s)) - 1 := by
    have hts : t / 2 ≤ t + s := by
      have hs_neg : -t / 2 ≤ s := by
        have h1 : -|s| ≤ s := neg_abs_le s
        have h2 : -|s| ≥ -(t / 2) := by linarith [hs_time]
        linarith
      linarith
    have : Real.exp t ≤ Real.exp (2 * (t + s)) := by
      have : t ≤ 2 * (t + s) := by linarith [hts]
      exact Real.exp_le_exp.2 this
    linarith
  have hm_pos : 0 < Real.exp t - 1 := by
    have : 1 < Real.exp t := by
      simpa [Real.exp_zero] using (Real.exp_lt_exp.2 ht)
    linarith

  set x : ℝ := Real.exp (2 * t) - 1
  set y : ℝ := Real.exp (2 * (t + s)) - 1

  have hx : k_t t = 1 / Real.sqrt x := by
    simp [x, hk t ht]
  have hy : k_t (t + s) = 1 / Real.sqrt y := by
    simp [y, hk (t + s) ht']

  -- bound `|x - y|` using `|e^{2s} - 1| ≤ 4|s|`
  have h_abs_xy :
      |x - y| ≤ 4 * Real.exp (2 * t) * |s| := by
    have hy_eq : y = Real.exp (2 * t) * Real.exp (2 * s) - 1 := by
      simp only [y]
      rw [exp_two_mul_add t s]
    have hfac : x - y = Real.exp (2 * t) * (1 - Real.exp (2 * s)) := by
      simp only [x, y]
      rw [exp_two_mul_add t s]
      ring
    have habs_xy : |x - y| = Real.exp (2 * t) * |Real.exp (2 * s) - 1| := by
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    rw [habs_xy]
    have h2s : |2 * s| ≤ 1 := by
      calc |2 * s| = 2 * |s| := by rw [abs_mul]; simp
        _ ≤ 2 * (1 / 2) := by nlinarith [hs_small]
        _ = 1 := by ring
    have habs : |Real.exp (2 * s) - 1| ≤ 4 * |s| := abs_exp_two_mul_sub_one_le s h2s
    have hexp_pos : 0 ≤ Real.exp (2 * t) := le_of_lt (Real.exp_pos _)
    calc Real.exp (2 * t) * |Real.exp (2 * s) - 1|
        ≤ Real.exp (2 * t) * (4 * |s|) := by nlinarith [habs, hexp_pos]
      _ = 4 * Real.exp (2 * t) * |s| := by ring

  have h_inv :
      |(1 / Real.sqrt y) - (1 / Real.sqrt x)| ≤
        |y - x| / (2 * (Real.exp t - 1) ^ (3 / 2 : ℝ)) := by
    have hx' : Real.exp t - 1 ≤ x := by simpa [x] using hx_lb
    have hy' : Real.exp t - 1 ≤ y := by simpa [y] using hy_lb
    simpa [one_div, abs_sub_comm] using
      abs_inv_sqrt_sub_inv_sqrt_le_of_le (x := y) (y := x) (m := Real.exp t - 1) hm_pos hy' hx'

  have : |k_t (t + s) - k_t t| = |(1 / Real.sqrt y) - (1 / Real.sqrt x)| := by
    simp [hy, hx]
  rw [this]
  have : |y - x| = |x - y| := by simp [abs_sub_comm]
  have h_inv' :
      |(1 / Real.sqrt y) - (1 / Real.sqrt x)| ≤
        |x - y| / (2 * (Real.exp t - 1) ^ (3 / 2 : ℝ)) := by
    simpa [this] using h_inv
  refine le_trans h_inv' ?_
  have hden_pos : 0 < (2 * (Real.exp t - 1) ^ (3 / 2 : ℝ)) := by
    have : 0 < (Real.exp t - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    linarith
  have hden_ne : (Real.exp t - 1) ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hm_pos _)
  have hdiv : |x - y| / (2 * (Real.exp t - 1) ^ (3 / 2 : ℝ)) ≤
      (4 * Real.exp (2 * t) * |s|) / (2 * (Real.exp t - 1) ^ (3 / 2 : ℝ)) := by
    exact div_le_div_of_nonneg_right h_abs_xy (le_of_lt hden_pos)
  have hsim : (4 * Real.exp (2 * t) * |s|) / (2 * (Real.exp t - 1) ^ (3 / 2 : ℝ)) =
      (2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) * |s| := by
    field_simp [hden_ne]
    ring
  rw [hsim] at hdiv
  exact hdiv

/-- For `t > 0`, `|s| ≤ t/2` and `|s| ≤ 1/2`, the coefficient `1/√(1 - e^{-2t})` changes by at most
`2/(1 - e^{-t})^{3/2} · |s|` between `t` and `t + s`. -/
private lemma abs_inv_sqrt_one_sub_exp_neg_two_sub_le
    (t s : ℝ) (ht : 0 < t)
    (hs_time : |s| ≤ t / 2)
    (hs_small : |s| ≤ 1 / 2) :
    |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))| ≤
      (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) * |s| := by
  -- Both denominators are at least `1 - e^{-t}`, since `t + s ≥ t/2`.
  have hm_pos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by
      simpa [Real.exp_zero] using (Real.exp_lt_exp.2 (by linarith))
    linarith
  have ht' : 0 < t + s := by
    have hs_neg : -(t / 2) ≤ s := by
      have h1 : -|s| ≤ s := neg_abs_le s
      have h2 : -|s| ≥ -(t / 2) := by linarith [hs_time]
      linarith
    linarith
  have hts : t / 2 ≤ t + s := by
    have hs_neg : -t / 2 ≤ s := by
      have h1 : -|s| ≤ s := neg_abs_le s
      have h2 : -|s| ≥ -(t / 2) := by linarith [hs_time]
      linarith
    linarith
  have h_exp_le : Real.exp (-2 * (t + s)) ≤ Real.exp (-t) := by
    have : -2 * (t + s) ≤ -t := by linarith [hts]
    exact Real.exp_le_exp.2 this
  have hx_lb : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * t) := by
    have : Real.exp (-2 * t) ≤ Real.exp (-t) := by
      have : -2 * t ≤ -t := by linarith
      exact Real.exp_le_exp.2 this
    linarith
  have hy_lb : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * (t + s)) := by
    linarith [h_exp_le]

  set x : ℝ := 1 - Real.exp (-2 * t)
  set y : ℝ := 1 - Real.exp (-2 * (t + s))

  have h_abs_xy : |x - y| ≤ 4 * |s| := by
    have hxy : x - y = Real.exp (-2 * (t + s)) - Real.exp (-2 * t) := by
      simp [x, y]
    rw [hxy]
    -- factor out `e^{-2t}`
    have hfac :
        Real.exp (-2 * (t + s)) - Real.exp (-2 * t) =
          Real.exp (-2 * t) * (Real.exp (-2 * s) - 1) := by
      rw [exp_neg_two_mul_add t s]
      ring
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2s : |-2 * s| ≤ 1 := by
      calc |-2 * s| = 2 * |s| := by rw [abs_mul, abs_neg]; simp
        _ ≤ 2 * (1 / 2) := by nlinarith [hs_small]
        _ = 1 := by ring
    have habs : |Real.exp (-2 * s) - 1| ≤ 4 * |s| := abs_exp_neg_two_mul_sub_one_le s h2s
    have hexp_le : Real.exp (-2 * t) ≤ 1 := by
      have : -2 * t ≤ 0 := by linarith [ht]
      simpa [Real.exp_zero] using Real.exp_le_one_iff.2 this
    have hexp_pos : 0 ≤ Real.exp (-2 * t) := le_of_lt (Real.exp_pos _)
    calc Real.exp (-2 * t) * |Real.exp (-2 * s) - 1|
        ≤ 1 * |Real.exp (-2 * s) - 1| := by nlinarith [hexp_le, hexp_pos, abs_nonneg (Real.exp (-2 * s) - 1)]
      _ = |Real.exp (-2 * s) - 1| := by ring
      _ ≤ 4 * |s| := habs

  have h_inv :
      |(1 / Real.sqrt y) - (1 / Real.sqrt x)| ≤ |y - x| / (2 * (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) := by
    have hx' : 1 - Real.exp (-t) ≤ x := by simpa [x] using hx_lb
    have hy' : 1 - Real.exp (-t) ≤ y := by simpa [y] using hy_lb
    simpa [one_div, abs_sub_comm] using
      abs_inv_sqrt_sub_inv_sqrt_le_of_le (x := y) (y := x) (m := 1 - Real.exp (-t)) hm_pos hy' hx'

  have hDpos : 0 < (1 - Real.exp (-t)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hDne : (1 - Real.exp (-t)) ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt hDpos
  have hden_pos : 0 < 2 * (1 - Real.exp (-t)) ^ (3 / 2 : ℝ) := by linarith [hDpos]
  have hdiv : |y - x| / (2 * (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) ≤
      (4 * |s|) / (2 * (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) := by
    have hyx : |y - x| = |x - y| := abs_sub_comm _ _
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    rw [hyx]
    exact h_abs_xy
  have hmain : |(1 / Real.sqrt y) - (1 / Real.sqrt x)| ≤ (4 * |s|) / (2 * (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) :=
    le_trans h_inv hdiv
  have hsim :
      (4 * |s|) / (2 * (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) =
        (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) * |s| := by
    field_simp [hDne]
    ring
  rw [hsim] at hmain
  exact hmain

/-- Pointwise formula for Ornstein-Uhlenbeck on a halfspace:
`P_t 1_B(x) = Φ(k_t(t) * ⟨a,x⟩ - b / √(1-exp(-2t)))`. -/
lemma ornsteinUhlenbeck'_halfspace_eq_stdNormalCDF
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1) (b t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) :
    ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i, a i * y i ≥ b}) x =
      stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) := by
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by simp [ha_norm]
  have hσ_sqrt : Real.sqrt (∑ i : Fin n, (a i) ^ 2) = 1 := by simp [ha_norm]
  have h := ornsteinUhlenbeck_general_halfspace (n := n) (t := t) ht (a := a) (b := b) hσ_pos x
  have hsum :
      (∑ i : Fin n, a i * (Real.exp (-t) * x i)) = Real.exp (-t) * (Gaussian.linearFunctional a x) := by
    classical
    simp [Gaussian.linearFunctional, Finset.mul_sum, mul_assoc, mul_comm]
  have hk : Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t)) = k_t t :=
    exp_neg_div_sqrt_one_sub_exp_neg_two_eq_k_t t ht
  have hsqrt_ne : Real.sqrt (1 - Real.exp (-2 * t)) ≠ 0 :=
    ne_of_gt (sqrt_one_sub_exp_neg_two_t_pos t ht)
  simp only [gaussianIndicator] at h ⊢
  rw [hσ_sqrt, one_mul] at h
  rw [hsum, sub_div] at h
  have heq : Real.exp (-t) * (linearFunctional a) x / √(1 - Real.exp (-2 * t)) - b / √(1 - Real.exp (-2 * t)) =
      k_t t * (linearFunctional a) x - b * (1 / √(1 - Real.exp (-2 * t))) := by
    rw [← hk]
    field_simp [hsqrt_ne]
  rw [heq] at h
  exact h

/-- `√(a² + b²) ≤ |a| + |b|`. -/
lemma sqrt_sq_add_sq_le (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  have ha2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  have hb2 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have hab : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [ha2, hb2]
    have h : (|a| + |b|) ^ 2 = |a| ^ 2 + 2 * |a| * |b| + |b| ^ 2 := by ring
    rw [h]
    have hab_nn : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
    linarith
  calc Real.sqrt (a ^ 2 + b ^ 2)
      ≤ Real.sqrt ((|a| + |b|) ^ 2) := Real.sqrt_le_sqrt hab
    _ = |a| + |b| := Real.sqrt_sq (by positivity : 0 ≤ |a| + |b|)

/-- For a unit vector `a`, `⟨a,x⟩²` is integrable under the standard Gaussian measure. -/
lemma integrable_linearFunctional_sq_gaussianPi {n : ℕ} (avec : Fin n → ℝ)
    (ha_norm : ∑ i, (avec i) ^ 2 = 1) :
    Integrable (fun x => (Gaussian.linearFunctional avec x) ^ 2) (gaussianPi n) := by
  have hE2 : (∫ x : Fin n → ℝ, (Gaussian.linearFunctional avec x) ^ 2 ∂(gaussianPi n)) = 1 :=
    integral_linearFunctional_sq_eq_one (n := n) avec ha_norm
  have hmeas : AEStronglyMeasurable (fun x => (Gaussian.linearFunctional avec x) ^ 2) (gaussianPi n) := by
    apply Measurable.aestronglyMeasurable
    exact (Gaussian.linearFunctional_measurable avec).pow_const 2
  rw [← MeasureTheory.integrable_norm_iff hmeas]
  simp only [Real.norm_eq_abs]
  have hsq_abs : ∀ x, |(Gaussian.linearFunctional avec x) ^ 2| = (Gaussian.linearFunctional avec x) ^ 2 :=
    fun x => abs_of_nonneg (sq_nonneg _)
  simp only [hsq_abs]
  exact MeasureTheory.Integrable.of_integral_ne_zero (by rw [hE2]; exact one_ne_zero)

/-- `|x| ≤ x²` when `|x| ≥ 1`. -/
lemma abs_le_sq_of_one_le {x : ℝ} (h : 1 ≤ |x|) : |x| ≤ x ^ 2 := by
  have h1 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h2 : |x| * 1 ≤ |x| * |x| := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  simp only [mul_one] at h2
  calc |x| ≤ |x| * |x| := h2
    _ = |x| ^ 2 := by ring
    _ = x ^ 2 := h1

/-- `|x| ≤ x² + 1` for all `x`. -/
lemma abs_le_sq_add_one (x : ℝ) : |x| ≤ x ^ 2 + 1 := by
  by_cases h : |x| ≤ 1
  · calc |x| ≤ 1 := h
      _ ≤ x ^ 2 + 1 := by linarith [sq_nonneg x]
  · push Not at h
    calc |x| ≤ x ^ 2 := abs_le_sq_of_one_le (le_of_lt h)
      _ ≤ x ^ 2 + 1 := by linarith

/-- For a unit vector `a`, `⟨a,x⟩` is integrable under the standard Gaussian measure. -/
lemma integrable_linearFunctional_gaussianPi {n : ℕ} (avec : Fin n → ℝ)
    (ha_norm : ∑ i, (avec i) ^ 2 = 1) :
    Integrable (fun x => Gaussian.linearFunctional avec x) (gaussianPi n) := by
  have hlin_sq_int := integrable_linearFunctional_sq_gaussianPi avec ha_norm
  -- `|⟨a, x⟩| ≤ ⟨a, x⟩² + 1`, which is integrable
  have hint_sq_add_one : Integrable (fun x => (Gaussian.linearFunctional avec x) ^ 2 + 1) (gaussianPi n) :=
    hlin_sq_int.add (integrable_const (c := (1 : ℝ)) (μ := gaussianPi n))
  have hmeas : AEStronglyMeasurable (fun x => Gaussian.linearFunctional avec x) (gaussianPi n) :=
    (Gaussian.linearFunctional_measurable avec).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  apply MeasureTheory.HasFiniteIntegral.mono hint_sq_add_one.2
  filter_upwards with x
  simp only [Real.norm_eq_abs]
  have hpos : 0 ≤ (Gaussian.linearFunctional avec x) ^ 2 + 1 := by linarith [sq_nonneg (Gaussian.linearFunctional avec x)]
  rw [abs_of_nonneg hpos]
  exact abs_le_sq_add_one _

/-- The square of an affine function of a unit Gaussian linear functional is integrable. -/
lemma integrable_sq_affine_linearFunctional {n : ℕ} (a : Fin n → ℝ)
    (ha : ∑ i, (a i) ^ 2 = 1) (A C : ℝ) :
    Integrable (fun x => (A * Gaussian.linearFunctional a x - C) ^ 2) (gaussianPi n) := by
  have hlin := integrable_linearFunctional_gaussianPi a ha
  have hlinSq := integrable_linearFunctional_sq_gaussianPi a ha
  have hconst : Integrable (fun _ : Fin n → ℝ => C ^ 2) (gaussianPi n) :=
    integrable_const (C ^ 2)
  have hExp := ((hlinSq.const_mul (A ^ 2)).add hconst).sub (hlin.const_mul (2 * A * C))
  refine hExp.congr (Filter.Eventually.of_forall fun x => ?_)
  change A ^ 2 * Gaussian.linearFunctional a x ^ 2 + C ^ 2 -
    (2 * A * C) * Gaussian.linearFunctional a x = (A * Gaussian.linearFunctional a x - C) ^ 2
  ring

/-- For a unit vector `a`, the Gaussian integral of `(A ⟨a,x⟩ - C)²` equals `A² + C²`. -/
lemma integral_sq_affine_linearFunctional {n : ℕ} (avec : Fin n → ℝ) (ha_norm : ∑ i, (avec i) ^ 2 = 1)
    (A C : ℝ) :
    (∫ x : Fin n → ℝ, (A * Gaussian.linearFunctional avec x - C) ^ 2 ∂(gaussianPi n)) =
      A ^ 2 + C ^ 2 := by
  have hE1 : (∫ x : Fin n → ℝ, Gaussian.linearFunctional avec x ∂(gaussianPi n)) = 0 :=
    integral_linearFunctional_eq_zero (n := n) avec ha_norm
  have hE2 : (∫ x : Fin n → ℝ, (Gaussian.linearFunctional avec x) ^ 2 ∂(gaussianPi n)) = 1 :=
    integral_linearFunctional_sq_eq_one (n := n) avec ha_norm
  have h_exp : ∀ x, (A * Gaussian.linearFunctional avec x - C) ^ 2 =
      A ^ 2 * (Gaussian.linearFunctional avec x) ^ 2 + C ^ 2 - 2 * A * C * Gaussian.linearFunctional avec x := by
    intro x; ring
  have hlin_sq_int := integrable_linearFunctional_sq_gaussianPi avec ha_norm
  have hlin_int := integrable_linearFunctional_gaussianPi avec ha_norm
  have hint1 : Integrable (fun x => A ^ 2 * (Gaussian.linearFunctional avec x) ^ 2) (gaussianPi n) :=
    hlin_sq_int.const_mul _
  have hint2 : Integrable (fun _ : Fin n → ℝ => C ^ 2) (gaussianPi n) :=
    integrable_const (c := C ^ 2) (μ := gaussianPi n)
  have hint3 : Integrable (fun x => 2 * A * C * Gaussian.linearFunctional avec x) (gaussianPi n) :=
    hlin_int.const_mul _
  have h1 : ∫ x, A ^ 2 * (Gaussian.linearFunctional avec x) ^ 2 ∂(gaussianPi n) = A ^ 2 := by
    rw [MeasureTheory.integral_const_mul, hE2, mul_one]
  have h2 : ∫ x : Fin n → ℝ, C ^ 2 ∂(gaussianPi n) = C ^ 2 := by
    simp only [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.probReal_univ]
    ring
  have h3 : ∫ x, 2 * A * C * Gaussian.linearFunctional avec x ∂(gaussianPi n) = 0 := by
    rw [MeasureTheory.integral_const_mul, hE1, mul_zero]
  calc ∫ x, (A * Gaussian.linearFunctional avec x - C) ^ 2 ∂(gaussianPi n)
      = ∫ x, (A ^ 2 * (Gaussian.linearFunctional avec x) ^ 2 + C ^ 2) - 2 * A * C * Gaussian.linearFunctional avec x ∂(gaussianPi n) :=
        congrArg (fun g : (Fin n → ℝ) → ℝ => ∫ x, g x ∂(gaussianPi n)) (funext h_exp)
    _ = (∫ x, A ^ 2 * (Gaussian.linearFunctional avec x) ^ 2 + C ^ 2 ∂(gaussianPi n)) -
          ∫ x, 2 * A * C * Gaussian.linearFunctional avec x ∂(gaussianPi n) :=
        MeasureTheory.integral_sub (hint1.add hint2) hint3
    _ = ((∫ x, A ^ 2 * (Gaussian.linearFunctional avec x) ^ 2 ∂(gaussianPi n)) +
          ∫ x, C ^ 2 ∂(gaussianPi n)) -
          ∫ x, 2 * A * C * Gaussian.linearFunctional avec x ∂(gaussianPi n) := by
        rw [MeasureTheory.integral_add hint1 hint2]
    _ = (A ^ 2 + C ^ 2) - 0 := by rw [h1, h2, h3]
    _ = A ^ 2 + C ^ 2 := by ring

set_option maxHeartbeats 500000
/--
Quantitative halfspace noise sensitivity: for `B = {x | ⟨a,x⟩ ≥ b}` with `∑ aᵢ² = 1`, `t > 0`,
`|s| ≤ t/2` and `|s| ≤ 1/2`,

`‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ (2π)^{-1/2} (2e^{2t}/(e^t - 1)^{3/2} + 2|b|/(1 - e^{-t})^{3/2}) |s|`.
-/
theorem l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1)
    (b t s : ℝ) (ht : 0 < t)
    (hs_time : |s| ≤ t / 2) (hs_small : |s| ≤ 1 / 2) :
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
      (ornsteinUhlenbeck' n (t + s) (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) +
            |b| * (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)))) * |s| := by
  classical
  simp only [l2Dist, gaussianL2Distance']
  set γn : Measure (Fin n → ℝ) := gaussianPi n

  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB_meas : MeasurableSet B := by
    simpa [B] using halfspace_measurableSet a b

  have ht' : 0 < t + s := by
    have hs_neg : -(t / 2) ≤ s := by
      have h1 : -|s| ≤ s := neg_abs_le s
      have h2 : -|s| ≥ -(t / 2) := by linarith [hs_time]
      linarith
    linarith

  -- Pointwise formula: `P_t 1_B = Φ(k_t(t) ⟨a, x⟩ - b/√(1 - e^{-2t}))`
  have hPt :
      (fun x : Fin n → ℝ => ornsteinUhlenbeck' n t (gaussianIndicator B) x) =
        fun x => stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) := by
    funext x
    exact ornsteinUhlenbeck'_halfspace_eq_stdNormalCDF a ha_norm b t ht x

  have hPts :
      (fun x : Fin n → ℝ => ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) =
        fun x => stdNormalCDF (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))) := by
    funext x
    exact ornsteinUhlenbeck'_halfspace_eq_stdNormalCDF a ha_norm b (t + s) ht' x

  -- Lipschitz transfer through `stdNormalCDF`
  have hLip := (lipschitzWith_stdNormalCDF :
      LipschitzWith ⟨(Real.sqrt (2 * Real.pi))⁻¹, (by positivity : (0 : ℝ) ≤ _)⟩ stdNormalCDF)
  have hptwise :
      (fun x : Fin n → ℝ =>
        (stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
          stdNormalCDF (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2) ≤ᵐ[γn]
      fun x =>
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
            (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2 := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have := hLip.norm_sub_le (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t))))
      (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))
    have habs :
        |stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
          stdNormalCDF (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))| ≤
          (Real.sqrt (2 * Real.pi))⁻¹ *
            |(k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
              (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))| := by
      exact_mod_cast this
    have h_sq := mul_self_le_mul_self (abs_nonneg _) habs
    simp only [← sq, sq_abs, mul_pow] at h_sq
    have h_eq : (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
          (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2 =
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
            (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2 := by
      ring
    rw [h_eq] at h_sq
    exact h_sq

  -- Reduce to bounding the L² norm of the argument difference.
  have harg_L2 :
      Real.sqrt (∫ x : Fin n → ℝ,
          ((k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))) -
            (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t))))) ^ 2 ∂γn) ≤
        (|k_t (t + s) - k_t t| + |b| *
          |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))|) := by
    -- Compute the L² norm of an affine function of the 1D Gaussian coordinate.
    set Δk : ℝ := k_t (t + s) - k_t t
    set Δm : ℝ := (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))
    have hlin : ∀ x : Fin n → ℝ,
          (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))) -
            (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) =
          Δk * Gaussian.linearFunctional a x - b * Δm := by
      intro x
      simp [Δk, Δm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_add]
      ring
    simp only [hlin]
    -- Expand the square and integrate; the cross term vanishes because `E[⟨a, X⟩] = 0`.
    have hE1 : (∫ x : Fin n → ℝ, Gaussian.linearFunctional a x ∂γn) = 0 :=
      integral_linearFunctional_eq_zero (n := n) a ha_norm
    have hE2 : (∫ x : Fin n → ℝ, (Gaussian.linearFunctional a x) ^ 2 ∂γn) = 1 :=
      integral_linearFunctional_sq_eq_one (n := n) a ha_norm

    have h_int :
        (∫ x : Fin n → ℝ, (Δk * Gaussian.linearFunctional a x - b * Δm) ^ 2 ∂γn) =
          Δk ^ 2 + (b * Δm) ^ 2 := integral_sq_affine_linearFunctional a ha_norm Δk (b * Δm)
    -- `√(Δk² + (b Δm)²) ≤ |Δk| + |b| |Δm|`
    rw [h_int]
    have hsqrt := sqrt_sq_add_sq_le Δk (b * Δm)
    have hmul : |b * Δm| = |b| * |Δm| := abs_mul b Δm
    simpa [Δk, Δm, hmul] using hsqrt

  -- Combine the pointwise Lipschitz estimate and the coefficient bounds.
  have hmain :
      Real.sqrt (∫ x : Fin n → ℝ,
          (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ∂γn) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (|k_t (t + s) - k_t t| + |b| *
            |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))|) := by
    have hrewrite :
        (fun x : Fin n → ℝ =>
          (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2) =
          fun x =>
            (stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
              stdNormalCDF (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2 := by
      funext x
      simp [hPt, hPts, pow_two, sub_eq_add_neg, add_comm]
    have hint_rhs : Integrable (fun x : Fin n → ℝ =>
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
            (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2) γn := by
      have heq : (fun x : Fin n → ℝ =>
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
              (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2) =
          fun x => (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
            ((k_t t - k_t (t + s)) * Gaussian.linearFunctional a x -
              (b * (1 / Real.sqrt (1 - Real.exp (-2 * t))) - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2 := by
        funext x; ring
      rw [heq]
      exact (integrable_sq_affine_linearFunctional a ha_norm
        (k_t t - k_t (t + s))
        (b * (1 / Real.sqrt (1 - Real.exp (-2 * t))) -
          b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ 2)
    have h_int_le :
        (∫ x : Fin n → ℝ,
          (stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
              stdNormalCDF (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2 ∂γn) ≤
          ∫ x : Fin n → ℝ,
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2 ∂γn := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hint_rhs hptwise
      · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
    have h0 : 0 ≤ ∫ x : Fin n → ℝ,
        (stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
              stdNormalCDF (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2 ∂γn := by
      exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have h1 : 0 ≤ ∫ x : Fin n → ℝ,
        (((Real.sqrt (2 * Real.pi))⁻¹ *
              ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2) ∂γn := by
      exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt h_int_le
    -- `√(∫ (L Δarg)²) = L √(∫ Δarg²)`, since `L ≥ 0`
    have hL0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hsqrt_mul :
        Real.sqrt (∫ x : Fin n → ℝ,
          (((Real.sqrt (2 * Real.pi))⁻¹ *
                ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                  (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2) ∂γn) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.sqrt (∫ x : Fin n → ℝ,
              (((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2) ∂γn) := by
      have hconst :
          (fun x : Fin n → ℝ =>
            (((Real.sqrt (2 * Real.pi))⁻¹ *
                ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                  (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2)) =
            fun x =>
              ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 *
                (((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                  (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2) := by
        funext x; ring
      rw [hconst, MeasureTheory.integral_const_mul]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL0]
    -- `‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ L ‖Δarg‖₂ ≤ L (|Δk| + |b| |Δm|)`, with `L = (2π)^{-1/2}`.
    calc Real.sqrt (∫ x : Fin n → ℝ,
          (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ∂γn)
        = Real.sqrt (∫ x : Fin n → ℝ,
            (stdNormalCDF (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
              stdNormalCDF (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2 ∂γn) := by
          rw [hrewrite]
      _ ≤ Real.sqrt (∫ x : Fin n → ℝ,
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))))) ^ 2 ∂γn) := hsqrt
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.sqrt (∫ x : Fin n → ℝ,
              (((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2) ∂γn) := hsqrt_mul
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            (|k_t (t + s) - k_t t| + |b| *
              |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))|) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          have heq_int : (∫ x : Fin n → ℝ,
              (((k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t)))) -
                (k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))))) ^ 2) ∂γn) =
              (∫ x : Fin n → ℝ,
              ((k_t (t + s) * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * (t + s))))) -
                (k_t t * Gaussian.linearFunctional a x - b * (1 / Real.sqrt (1 - Real.exp (-2 * t))))) ^ 2 ∂γn) := by
            have hsub_sq : ∀ u v : ℝ, (u - v) ^ 2 = (v - u) ^ 2 := fun u v => by ring
            apply congrArg (fun f : (Fin n → ℝ) → ℝ => ∫ x, f x ∂γn)
            exact funext fun x => hsub_sq _ _
          rw [heq_int]
          exact harg_L2

  -- bound the coefficient differences by explicit multiples of `|s|`
  have hΔk :
      |k_t (t + s) - k_t t| ≤ (2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) * |s| :=
    abs_k_t_sub_le (t := t) (s := s) ht hs_time hs_small
  have hΔm :
      |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))| ≤
        (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) * |s| :=
    abs_inv_sqrt_one_sub_exp_neg_two_sub_le (t := t) (s := s) ht hs_time hs_small

  have hcoef :
      (Real.sqrt (2 * Real.pi))⁻¹ *
          (|k_t (t + s) - k_t t| + |b| *
            |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))|) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (((2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) +
            |b| * (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ))) * |s|) := by
    have hb0 : 0 ≤ |b| := abs_nonneg b
    have hbΔm : |b| * |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))| ≤
        |b| * ((2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) * |s|) :=
      mul_le_mul_of_nonneg_left hΔm hb0
    have hsum : |k_t (t + s) - k_t t| + |b| * |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))|
        ≤ (2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) * |s| +
            |b| * ((2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) * |s|) :=
      add_le_add hΔk hbΔm
    have hL0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum hL0
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (|k_t (t + s) - k_t t| + |b| * |(1 / Real.sqrt (1 - Real.exp (-2 * (t + s)))) - (1 / Real.sqrt (1 - Real.exp (-2 * t)))|)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) * |s| +
            |b| * ((2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)) * |s|)) := hmul
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (((2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) +
            |b| * (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ))) * |s|) := by ring

  have hfinal :
      Real.sqrt (∫ x : Fin n → ℝ,
          (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ∂γn) ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ)) +
            |b| * (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ)))) * |s| := by
    exact le_trans hmain (by simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hcoef)

  change Real.sqrt (∫ x : Fin n → ℝ,
      (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
          ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ∂γn) ≤
    (Real.sqrt (2 * Real.pi))⁻¹ *
      (2 * Real.exp (2 * t) / (Real.exp t - 1) ^ (3 / 2 : ℝ) +
        |b| * (2 / (1 - Real.exp (-t)) ^ (3 / 2 : ℝ))) * |s|
  exact hfinal

end

end Gaussian.RobustBorell
