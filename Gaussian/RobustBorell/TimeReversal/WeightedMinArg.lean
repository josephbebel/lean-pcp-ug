import Gaussian.Hermite.Expansion.CoefficientBound
import Gaussian.CDF.LinearBound
import Gaussian.CDF.Continuous
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Real.Pi.Bounds
import Gaussian.Measure.Basic

/-!
# Halfspace mass-transport estimate by a Chebyshev and strip split

For a normalized halfspace `{⟨a,x⟩ ≥ b}` and `f : ℝⁿ → [0,1]` supported on its complement, the
mass of `f` that the Ornstein–Uhlenbeck (OU) flow `P_t` carries into the shifted halfspace
`{⟨a,x⟩ ≥ e^{-t} b}` satisfies

`E[f · P_t 1_{shifted}] ≤ max ((1/2) E f - (1/32) (E f)² / D) ((3/8) E f)`,  `D = √(e^{2t} - 1)`.

The proof (`timeReversal_weighted_min_arg_lower_bound`) splits the support of `f` into a strip
next to the hyperplane and its complement, and uses Chebyshev's inequality for the standard
Gaussian to bound the CDF gap `1/2 - Φ(-y) ≥ min (y/16) (1/4)`. The estimate is used in the
halfspace mass-transport bounds of `Gaussian.Halfspace.MassTransportBound`.
-/

open Finset

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- The halfspace `{x | ⟨a,x⟩ ≥ e^{-t} b}`, obtained from `{⟨a,x⟩ ≥ b}` by scaling the threshold
by `e^{-t}`. -/
noncomputable def shiftedHalfspaceSet (a : Fin n → ℝ) (b t : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i, a i * x i ≥ Real.exp (-t) * b}

lemma sqrt_one_sub_exp_neg_two_mul_eq (t : ℝ) :
    Real.sqrt (1 - Real.exp (-2 * t)) = Real.exp (-t) * Real.sqrt (Real.exp (2 * t) - 1) := by
  have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
  rw [← Real.sqrt_sq (le_of_lt hρ_pos)]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  have h1 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [h1]
  have h2 : Real.exp (-2 * t) * (Real.exp (2 * t) - 1) = 1 - Real.exp (-2 * t) := by
    rw [mul_sub, ← Real.exp_add]
    ring_nf
    simp [Real.exp_zero]
  exact h2.symm

lemma sqrt_sum_sq_eq_one (a : Fin n → ℝ) (ha_norm : ∑ i, (a i)^2 = 1) :
    Real.sqrt (∑ i, (a i : ℝ)^2) = 1 := by
  simp [ha_norm]

lemma ornsteinUhlenbeck_shiftedHalfspace_eq_stdNormalCDF (a : Fin n → ℝ) (b t : ℝ) (ht : 0 < t)
    (ha_norm : ∑ i, (a i)^2 = 1) (x : Fin n → ℝ) :
    let D := Real.sqrt (Real.exp (2 * t) - 1)
    ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x =
      stdNormalCDF ((∑ i, a i * x i - b) / D) := by
  classical
  intro D
  have hσ_pos : 0 < ∑ i, (a i : ℝ)^2 := by simp [ha_norm]
  have h :=
    ornsteinUhlenbeck_general_halfspace (n := n) t ht a (Real.exp (-t) * b) hσ_pos x
  have hσ : Real.sqrt (∑ i, (a i : ℝ)^2) = 1 := sqrt_sum_sq_eq_one a ha_norm
  have hD_pos : 0 < D := by
    apply Real.sqrt_pos_of_pos
    have h1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * t)
    linarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hρ_ne : Real.exp (-t) ≠ 0 := ne_of_gt (Real.exp_pos _)

  have h_sum_scale :
      (∑ i, a i * (Real.exp (-t) * x i)) = Real.exp (-t) * (∑ i, a i * x i) := by
    rw [Finset.mul_sum]
    congr 1
    ext i
    ring

  -- Rewrite the OU formula to isolate `exp(-t)` and the noise scale.
  have h0 :
      ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x =
        stdNormalCDF ((Real.exp (-t) * (∑ i, a i * x i) - Real.exp (-t) * b) /
          (Real.sqrt (∑ i, (a i : ℝ)^2) * Real.sqrt (1 - Real.exp (-2 * t)))) := by
    simpa [shiftedHalfspaceSet, h_sum_scale, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

  have hsqrt' : Real.sqrt (1 - Real.exp (-(t * 2))) = Real.exp (-t) * D := by
    have ht2 : (-(t * 2)) = (-2 * t) := by ring
    simpa [ht2, D] using sqrt_one_sub_exp_neg_two_mul_eq t

  have hsqrt : Real.sqrt (1 - Real.exp (-2 * t)) = Real.exp (-t) * D := by
    simpa [D] using sqrt_one_sub_exp_neg_two_mul_eq t

  have hexp : Real.exp (-(2 * t)) = Real.exp (-(t * 2)) := by
    congr 1
    ring

  have h1 :
      ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x =
        stdNormalCDF ((Real.exp (-t) * (∑ i, a i * x i) - Real.exp (-t) * b) / (Real.exp (-t) * D)) := by
    have h0' :
        ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x =
          stdNormalCDF ((Real.exp (-t) * (∑ i, a i * x i) - Real.exp (-t) * b) /
            (Real.sqrt (∑ i, (a i : ℝ)^2) * Real.sqrt (1 - Real.exp (-(t * 2))))) := by
      -- Rewrite `exp(-2t)` in `h0` as `exp(-(t * 2))`, the form `hsqrt'` uses.
      have hexp' : Real.exp (-2 * t) = Real.exp (-(t * 2)) := by
        congr 1
        ring
      simpa [hexp, hexp'] using h0
    simpa [hσ, hsqrt', mul_assoc, mul_left_comm, mul_comm] using h0'

  have h_num :
      Real.exp (-t) * (∑ i, a i * x i) - Real.exp (-t) * b =
        Real.exp (-t) * (∑ i, a i * x i - b) := by ring
  have h_cancel :
      (Real.exp (-t) * (∑ i, a i * x i - b)) / (Real.exp (-t) * D) =
        (∑ i, a i * x i - b) / D := by
    field_simp [hρ_ne, hD_ne]
  simpa [h_num, h_cancel] using h1

lemma inv_sqrt_two_pi_le_half : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (1/2 : ℝ) := by
  have h_two_pi_ge_four : (4 : ℝ) ≤ 2 * Real.pi := by
    have : (4 : ℝ) < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    exact le_of_lt this
  have hsqrt_ge_two : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have h : Real.sqrt (4 : ℝ) ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h_two_pi_ge_four
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by norm_num
    simpa [hsqrt4] using h
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (2 : ℝ)⁻¹ :=
    (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 2)).2 hsqrt_ge_two
  simpa using hinv

lemma gaussianPDFReal_std_le_half (x : ℝ) : ProbabilityTheory.gaussianPDFReal 0 1 x ≤ (1/2 : ℝ) := by
  have h_exp_le : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [sq_nonneg x]
  have hmul : ProbabilityTheory.gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    -- Reduce to the standard variance-1 formula and bound the exponential term by `1`.
    have :
        ProbabilityTheory.gaussianPDFReal 0 1 x =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
      simp [ProbabilityTheory.gaussianPDFReal, sub_eq_add_neg, pow_two, mul_assoc, mul_left_comm,
        mul_comm, div_eq_mul_inv]
    rw [this]
    have hconst : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left h_exp_le hconst
    simpa [mul_assoc] using this
  exact le_trans hmul inv_sqrt_two_pi_le_half

lemma gaussianReal_real_Icc_le_half_mul_sub (u v : ℝ) (huv : u ≤ v) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc u v) ≤ (1/2 : ℝ) * (v - u) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have h_nonneg :
      0 ≤ ∫ x in Set.Icc u v, ProbabilityTheory.gaussianPDFReal 0 1 x := by
    exact MeasureTheory.integral_nonneg (fun _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)
  -- Convert to an integral of the density.
  rw [measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral (0 : ℝ) (v := (1 : NNReal)) hv (Set.Icc u v)]
  simp [ENNReal.toReal_ofReal h_nonneg]
  -- Compare integrals pointwise.
  have h_mono :
      (∫ x in Set.Icc u v, ProbabilityTheory.gaussianPDFReal 0 1 x) ≤ ∫ _x in Set.Icc u v, (1/2 : ℝ) := by
    have h_int_pdf :
        Integrable (ProbabilityTheory.gaussianPDFReal 0 1) (volume.restrict (Set.Icc u v)) :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).restrict
    have h_int_const :
        Integrable (fun _x : ℝ => (1/2 : ℝ)) (volume.restrict (Set.Icc u v)) := by
      simp
    refine MeasureTheory.integral_mono h_int_pdf h_int_const ?_
    intro x
    exact gaussianPDFReal_std_le_half x
  have h_len : (∫ _x in Set.Icc u v, (1/2 : ℝ)) = (1/2 : ℝ) * (v - u) := by
    simp [MeasureTheory.integral_const, huv, sub_eq_add_neg, mul_comm, add_comm]
  linarith [h_mono, h_len]

lemma gaussianPi_real_preimage_linearFunctional_Icc (a : Fin n → ℝ) (ha_norm : ∑ i, (a i)^2 = 1)
    (u v : ℝ) :
    (gaussianPi n).real ((Gaussian.linearFunctional a) ⁻¹' Set.Icc u v) =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc u v) := by
  classical
  have h_map :
      Measure.map (Gaussian.linearFunctional a) (gaussianPi n) = ProbabilityTheory.gaussianReal 0 1 := by
    change Measure.map (Gaussian.linearFunctional a)
      (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) =
        ProbabilityTheory.gaussianReal 0 1
    exact Gaussian.gaussianPi_map_linearFunctional (n := n) a ha_norm
  have h_meas : Measurable (Gaussian.linearFunctional a) := Gaussian.linearFunctional_measurable a
  have h_apply :
      (gaussianPi n) ((Gaussian.linearFunctional a) ⁻¹' Set.Icc u v) =
        (ProbabilityTheory.gaussianReal 0 1) (Set.Icc u v) := by
    have :
        Measure.map (Gaussian.linearFunctional a) (gaussianPi n) (Set.Icc u v) =
          (ProbabilityTheory.gaussianReal 0 1) (Set.Icc u v) := by
      simp [h_map]
    simpa [Measure.map_apply, h_meas, measurableSet_Icc] using this
  simp [measureReal_def, h_apply]

lemma stdNormalCDF_neg_two_le_quarter : stdNormalCDF (-2) ≤ (1/4 : ℝ) := by
  classical
  -- Chebyshev: P(|X| ≥ 2) ≤ 1/4 for `X ~ N(0,1)`.
  have : MeasureTheory.IsFiniteMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have hmem : MeasureTheory.MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (p := (2 : NNReal))
  have hcheb :
      (ProbabilityTheory.gaussianReal 0 1) {x | (2 : ℝ) ≤ |x - (0 : ℝ)|} ≤
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ)^2) := by
    simpa [ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)),
      ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)),
      sub_zero, sq, div_eq_mul_inv] using
        (ProbabilityTheory.meas_ge_le_variance_div_sq (μ := ProbabilityTheory.gaussianReal 0 1)
          (X := (id : ℝ → ℝ)) (hX := hmem) (c := (2 : ℝ)) (hc := (by norm_num : (0 : ℝ) < 2)))
  have hsub : Set.Iic (-2 : ℝ) ⊆ {x : ℝ | (2 : ℝ) ≤ |x - (0 : ℝ)|} := by
    intro x hx
    simp only [Set.mem_Iic, Set.mem_ofPred_eq, sub_zero] at hx ⊢
    have hxle : x ≤ -2 := hx
    have habs : |x| = -x := abs_of_nonpos (by linarith : x ≤ 0)
    linarith
  have hle :
      (ProbabilityTheory.gaussianReal 0 1) (Set.Iic (-2 : ℝ)) ≤ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ)^2) :=
    le_trans (MeasureTheory.measure_mono hsub) hcheb
  -- Convert to `stdNormalCDF`.
  have hcdf : stdNormalCDF (-2) = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-2 : ℝ)) := by
    unfold stdNormalCDF
    simp [ProbabilityTheory.cdf_eq_real]
  have hfin : (ProbabilityTheory.gaussianReal 0 1) (Set.Iic (-2 : ℝ)) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have : ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic (-2 : ℝ))).toReal ≤ (1/4 : ℝ) := by
    have hto := (ENNReal.toReal_le_toReal hfin (by simp : ENNReal.ofReal _ ≠ ⊤)).mpr hle
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2^2)] at hto
    linarith
  simpa [hcdf, measureReal_def] using this

lemma stdNormalCDF_gap_ge_min_div_sixteen_quarter (y : ℝ) (hy : 0 ≤ y) :
    (1/2 : ℝ) - stdNormalCDF (-y) ≥ min (y / 16) (1/4 : ℝ) := by
  by_cases hy1 : y ≤ 1
  · -- `y ≤ 1`: use the `1/8`-slope bound and weaken.
    have h_gap8 : (1/2 : ℝ) - stdNormalCDF (-y) ≥ (1/8) * min y 1 :=
      stdNormalCDF_gap_ge_eighth_min y hy
    have hmin : min y 1 = y := min_eq_left hy1
    have hgap : (1/2 : ℝ) - stdNormalCDF (-y) ≥ y / 16 := by
      have h1 : (1/8 : ℝ) * y ≥ y / 16 := by nlinarith
      linarith [h_gap8, hmin, h1]
    have hle : y / 16 ≤ (1/4 : ℝ) := by nlinarith [hy1]
    calc min (y / 16) (1/4 : ℝ) = y / 16 := min_eq_left hle
      _ ≤ (1/2 : ℝ) - stdNormalCDF (-y) := hgap
  · have hy_gt_one : 1 < y := lt_of_not_ge hy1
    -- For y > 1, use gap ≥ 1/8 and show min ≤ gap.
    have hgap8 : (1/2 : ℝ) - stdNormalCDF (-y) ≥ (1/8 : ℝ) :=
      stdNormalCDF_gap_ge_eighth_of_ge_one y (le_of_lt hy_gt_one)
    -- `min (y/16) (1/4)` can exceed the `1/8` gap bound, so split cases on `y`.
    by_cases hy4 : y ≥ 4
    · -- `y ≥ 4`: min = 1/4, and Chebyshev gives gap ≥ 1/4.
      have hmono : stdNormalCDF (-y) ≤ stdNormalCDF (-2) := by
        apply stdNormalCDF_strictMono.monotone
        linarith
      have hcheb : stdNormalCDF (-2) ≤ (1/4 : ℝ) := stdNormalCDF_neg_two_le_quarter
      have hgap : (1/2 : ℝ) - stdNormalCDF (-y) ≥ (1/4 : ℝ) := by
        have h1 : stdNormalCDF (-y) ≤ (1/4 : ℝ) := le_trans hmono hcheb
        linarith
      have hle : (1/4 : ℝ) ≤ y / 16 := by linarith [hy4]
      calc min (y / 16) (1/4 : ℝ) = (1/4 : ℝ) := min_eq_right hle
        _ ≤ (1/2 : ℝ) - stdNormalCDF (-y) := hgap
    · -- `1 < y < 4`: min = y/16, use gap ≥ 1/8 ≥ y/16 for y ≤ 2, or Chebyshev for 2 ≤ y < 4.
      have hy_lt_four : y < 4 := lt_of_not_ge hy4
      have h_y16 : y / 16 ≤ (1/4 : ℝ) := by linarith [hy_lt_four]
      have hgap : (1/2 : ℝ) - stdNormalCDF (-y) ≥ y / 16 := by
        by_cases hy2 : y ≤ 2
        · -- y ≤ 2 implies y/16 ≤ 1/8 ≤ gap
          have h1 : y / 16 ≤ (1/8 : ℝ) := by linarith [hy2]
          linarith [hgap8, h1]
        · -- 2 < y < 4: use Chebyshev gap ≥ 1/4 ≥ y/16
          have hy2' : 2 < y := lt_of_not_ge hy2
          have hmono : stdNormalCDF (-y) ≤ stdNormalCDF (-2) := by
            apply stdNormalCDF_strictMono.monotone
            linarith
          have hcheb : stdNormalCDF (-2) ≤ (1/4 : ℝ) := stdNormalCDF_neg_two_le_quarter
          have hgap' : (1/2 : ℝ) - stdNormalCDF (-y) ≥ (1/4 : ℝ) := by
            have h1 : stdNormalCDF (-y) ≤ (1/4 : ℝ) := le_trans hmono hcheb
            linarith
          linarith [hgap', h_y16]
      calc min (y / 16) (1/4 : ℝ) = y / 16 := min_eq_left h_y16
        _ ≤ (1/2 : ℝ) - stdNormalCDF (-y) := hgap

/-- Mass-transport estimate for a normalized halfspace (`∑ aᵢ² = 1`): if `f : ℝⁿ → [0,1]` is
measurable, vanishes on `{⟨a,x⟩ ≥ b}` and has `E f > 0`, then for `t > 0`,
`E[f · P_t 1_{⟨a,x⟩ ≥ e^{-t} b}]` is at most
`max ((1/2) E f - (1/32) (E f)² / D) ((3/8) E f)` with `D = √(e^{2t} - 1)`.

This is the paper's Chebyshev and strip-split argument. -/
theorem timeReversal_weighted_min_arg_lower_bound
    (a : Fin n → ℝ) (b t : ℝ) (ht : 0 < t)
    (ha_norm : ∑ i, (a i)^2 = 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_support : ∀ x, (∑ i, a i * x i ≥ b) → f x = 0)
    (hf_le_one : ∀ x, f x ≤ 1)
    (hf_meas : Measurable f)
    (hEf_pos : 0 < gaussianMean n f) :
    let D := Real.sqrt (Real.exp (2 * t) - 1)
    gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x) ≤
      max ((1/2) * gaussianMean n f - (1/32) * (gaussianMean n f)^2 / D)
          ((3/8) * gaussianMean n f) := by
  classical
  intro D
  set Ef : ℝ := gaussianMean n f
  have hEf_nonneg : 0 ≤ Ef := by
    have : 0 ≤ ∫ x, f x ∂gaussianPi n :=
      MeasureTheory.integral_nonneg (fun x => hf_nonneg x)
    change 0 ≤ ∫ x, f x ∂gaussianPi n
    exact this
  have hEf_pos' : 0 < Ef := by simpa [Ef] using hEf_pos
  have hD_pos : 0 < D := by
    apply Real.sqrt_pos_of_pos
    have h1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * t)
    linarith

  let A : Set (Fin n → ℝ) := {x | ∑ i, a i * x i ≤ b - Ef}
  let Bstrip : Set (Fin n → ℝ) := {x | b - Ef < ∑ i, a i * x i ∧ ∑ i, a i * x i ≤ b}
  let Bcc : Set (Fin n → ℝ) := {x | b - Ef ≤ ∑ i, a i * x i ∧ ∑ i, a i * x i ≤ b}

  have hA_meas : MeasurableSet A := by
    have hlin : Measurable fun x : Fin n → ℝ => ∑ i, a i * x i :=
      Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)
    simpa [A] using (measurableSet_le hlin (measurable_const.sub measurable_const))

  have hBstrip_meas : MeasurableSet Bstrip := by
    have hlin : Measurable fun x : Fin n → ℝ => ∑ i, a i * x i :=
      Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)
    have h1 : MeasurableSet {x : Fin n → ℝ | b - Ef < ∑ i, a i * x i} :=
      measurableSet_lt (measurable_const.sub measurable_const) hlin
    have h2 : MeasurableSet {x : Fin n → ℝ | ∑ i, a i * x i ≤ b} :=
      measurableSet_le hlin measurable_const
    simpa [Bstrip, and_assoc, and_left_comm, and_comm, Set.ofPred_and] using h1.inter h2

  have hBcc_meas : MeasurableSet Bcc := by
    have hlin : Measurable fun x : Fin n → ℝ => ∑ i, a i * x i :=
      Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)
    have h1 : MeasurableSet {x : Fin n → ℝ | b - Ef ≤ ∑ i, a i * x i} :=
      measurableSet_le (measurable_const.sub measurable_const) hlin
    have h2 : MeasurableSet {x : Fin n → ℝ | ∑ i, a i * x i ≤ b} :=
      measurableSet_le hlin measurable_const
    simpa [Bcc, and_assoc, and_left_comm, and_comm, Set.ofPred_and] using h1.inter h2

  have hBstrip_subset : Bstrip ⊆ Bcc := by
    intro x hx
    exact ⟨le_of_lt hx.1, hx.2⟩

  have hBcc_pre :
      Bcc = (Gaussian.linearFunctional a) ⁻¹' Set.Icc (b - Ef) b := by
    ext x
    simp [Bcc, Gaussian.linearFunctional]

  -- Strip measure bound.
  have h_strip : (gaussianPi n).real Bcc ≤ (1/2 : ℝ) * Ef := by
    have h_reduce :
        (gaussianPi n).real Bcc =
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (b - Ef) b) := by
      simpa [hBcc_pre] using (gaussianPi_real_preimage_linearFunctional_Icc (n := n) a ha_norm (b - Ef) b)
    have h1d :
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (b - Ef) b) ≤ (1/2 : ℝ) * Ef := by
      have hlen : b - Ef ≤ b := by linarith
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (gaussianReal_real_Icc_le_half_mul_sub (u := b - Ef) (v := b) hlen)
    exact le_trans (le_of_eq h_reduce) h1d

  have hf_int : MeasureTheory.Integrable f (gaussianPi n) := by
    refine MeasureTheory.Integrable.of_bound (C := 1) hf_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hf_nonneg x], hf_le_one x⟩

  -- Upper bound: `E[f 1_{Bstrip}] ≤ μ(Bcc)`.
  have hBstrip_mean_le : gaussianMean n (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) ≤
      (gaussianPi n).real Bcc := by
    have hpt : ∀ x,
        f x * Bstrip.indicator (fun _ => (1 : ℝ)) x ≤ Bcc.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ Bstrip
      · have hx' : x ∈ Bcc := hBstrip_subset hx
        have hf1 : f x ≤ 1 := hf_le_one x
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx', hf1]
      · -- x ∉ Bstrip, so the left side is 0.
        simp only [Set.indicator_of_notMem hx, mul_zero]
        -- The right side is ≥ 0.
        by_cases hx' : x ∈ Bcc
        · simp [Set.indicator_of_mem hx']
        · simp [Set.indicator_of_notMem hx']
    have h_int_lhs :
        MeasureTheory.Integrable (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) (gaussianPi n) := by
      refine hf_int.mul_bdd (c := 1) (measurable_const.indicator hBstrip_meas).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Bstrip
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have h_int_rhs :
        MeasureTheory.Integrable (fun x => Bcc.indicator (fun _ => (1 : ℝ)) x) (gaussianPi n) := by
      refine MeasureTheory.IntegrableOn.integrable_indicator ?_ hBcc_meas
      exact MeasureTheory.integrableOn_const
    have h_mono :
        (∫ x, f x * Bstrip.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) ≤
          ∫ x, Bcc.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n := by
      refine MeasureTheory.integral_mono h_int_lhs h_int_rhs ?_
      intro x
      exact hpt x
    have h_rhs :
        (∫ x, Bcc.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) = (gaussianPi n).real Bcc := by
      change (∫ x, Bcc.indicator (1 : (Fin n → ℝ) → ℝ) x ∂gaussianPi n) =
        (gaussianPi n).real Bcc
      exact MeasureTheory.integral_indicator_one (μ := gaussianPi n) hBcc_meas
    change
      (∫ x, f x * Bstrip.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) ≤
        (gaussianPi n).real Bcc
    simpa [h_rhs] using h_mono

  -- Decompose the mean `Ef` into the two parts, using the support of `f`.
  have h_split :
      Ef ≤ gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) +
        gaussianMean n (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) := by
    have hpt : ∀ x, f x ≤ f x * A.indicator (fun _ => (1 : ℝ)) x +
        f x * Bstrip.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx_ge : (∑ i, a i * x i ≥ b)
      · have hfz : f x = 0 := hf_support x hx_ge
        simp [hfz]
      · by_cases hxA : (∑ i, a i * x i ≤ b - Ef)
        · have hxA' : x ∈ A := by simpa [A] using hxA
          have hxB : x ∉ Bstrip := by
            simp only [Bstrip, Set.mem_ofPred_eq, not_and]
            intro h; linarith
          simp only [Set.indicator_of_mem hxA', Set.indicator_of_notMem hxB, mul_one, mul_zero, add_zero]
          exact le_refl _
        · have hxlt : ∑ i, a i * x i < b := by linarith
          have hlow : b - Ef < ∑ i, a i * x i := by linarith
          have hhigh : ∑ i, a i * x i ≤ b := by linarith
          have hxB : x ∈ Bstrip := by
            simpa [Bstrip] using And.intro hlow hhigh
          have hxA' : x ∉ A := by simp [A]; linarith
          simp only [Set.indicator_of_notMem hxA', Set.indicator_of_mem hxB, mul_zero, mul_one, zero_add]
          exact le_refl _
    have h_intA :
        MeasureTheory.Integrable (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) (gaussianPi n) := by
      refine hf_int.mul_bdd (c := 1) (measurable_const.indicator hA_meas).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ A
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have h_intB :
        MeasureTheory.Integrable (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) (gaussianPi n) := by
      refine hf_int.mul_bdd (c := 1) (measurable_const.indicator hBstrip_meas).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Bstrip
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have h_mono :
        (∫ x, f x ∂gaussianPi n) ≤
          ∫ x, (f x * A.indicator (fun _ => (1 : ℝ)) x +
            f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) ∂gaussianPi n := by
      refine MeasureTheory.integral_mono hf_int (h_intA.add h_intB) ?_
      intro x
      exact hpt x
    change
      (∫ x, f x ∂gaussianPi n) ≤
        (∫ x, f x * A.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) +
          ∫ x, f x * Bstrip.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n
    simpa [MeasureTheory.integral_add h_intA h_intB] using h_mono

  have h_mass_A : (1/2 : ℝ) * Ef ≤ gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) := by
    have hB_le : gaussianMean n (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) ≤ (1/2 : ℝ) * Ef :=
      le_trans hBstrip_mean_le h_strip
    linarith [h_split, hB_le]

  -- Pointwise bounds on the OU term on each piece.
  have h_ouA :
      ∀ x, x ∈ A → ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x ≤ stdNormalCDF (-Ef / D) := by
    intro x hxA
    have hxA' : ∑ i, a i * x i ≤ b - Ef := by simpa [A] using hxA
    have harg : (∑ i, a i * x i - b) / D ≤ (-Ef) / D := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hD_pos)
      linarith
    have hmono := stdNormalCDF_strictMono.monotone harg
    have hOU := ornsteinUhlenbeck_shiftedHalfspace_eq_stdNormalCDF (n := n) a b t ht ha_norm x
    simpa [hOU, div_eq_mul_inv] using hmono

  have h_ouB :
      ∀ x, x ∈ Bstrip → ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x ≤ (1/2 : ℝ) := by
    intro x hxB
    have hxB' : ∑ i, a i * x i ≤ b := hxB.2
    have harg : (∑ i, a i * x i - b) / D ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hD_pos)
      linarith
    have hmono := stdNormalCDF_strictMono.monotone harg
    have hOU := ornsteinUhlenbeck_shiftedHalfspace_eq_stdNormalCDF (n := n) a b t ht ha_norm x
    simpa [hOU, stdNormalCDF_zero] using hmono

  -- Integrate the pointwise bounds.
  have hAB :
      gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x) ≤
        stdNormalCDF (-Ef / D) * gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) +
          (1/2 : ℝ) * gaussianMean n (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) := by
    have hpt : ∀ x,
        f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x ≤
          stdNormalCDF (-Ef / D) * (f x * A.indicator (fun _ => (1 : ℝ)) x) +
            (1/2 : ℝ) * (f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) := by
      intro x
      by_cases hxA : x ∈ A
      · -- x ∈ A: use h_ouA, and x ∉ Bstrip since A and Bstrip are disjoint
        have hxB : x ∉ Bstrip := by
          simp only [Bstrip, Set.mem_ofPred_eq, not_and]
          intro h
          have hxA' : ∑ i, a i * x i ≤ b - Ef := by simpa [A] using hxA
          linarith
        have hou := h_ouA x hxA
        simp only [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, mul_one, mul_zero, add_zero]
        calc f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x
            ≤ f x * stdNormalCDF (-Ef / D) := mul_le_mul_of_nonneg_left hou (hf_nonneg x)
          _ = stdNormalCDF (-Ef / D) * f x := mul_comm _ _
      · by_cases hxB : x ∈ Bstrip
        · -- x ∈ Bstrip, x ∉ A: use h_ouB
          have hou := h_ouB x hxB
          simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB, mul_zero, zero_add, mul_one]
          calc f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x
              ≤ f x * (1/2 : ℝ) := mul_le_mul_of_nonneg_left hou (hf_nonneg x)
            _ = (1/2 : ℝ) * f x := mul_comm _ _
        · -- Outside `A ∪ Bstrip` implies `∑ aᵢxᵢ ≥ b`, so `f x = 0`.
          have hx_ge : ∑ i, a i * x i ≥ b := by
            by_contra hlt
            push Not at hlt
            by_cases hAx : (∑ i, a i * x i ≤ b - Ef)
            · exact hxA (by simpa [A] using hAx)
            · have hlow : b - Ef < ∑ i, a i * x i := by linarith
              have hhigh : ∑ i, a i * x i ≤ b := by linarith
              exact hxB (by simpa [Bstrip] using And.intro hlow hhigh)
          have hfz : f x = 0 := hf_support x hx_ge
          simp [hfz, Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB]
    have h_int_ou :
        MeasureTheory.Integrable (fun x =>
            f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x) (gaussianPi n) := by
      -- Bounded by `f`, since OU value is in [0,1].
      refine hf_int.mul_bdd (c := 1) ?_ ?_
      · -- The OU term is measurable, by its explicit `stdNormalCDF` formula.
        have hOU_meas :
            Measurable fun x : Fin n → ℝ =>
              stdNormalCDF ((∑ i, a i * x i - b) / D) := by
          have hlin : Measurable fun x : Fin n → ℝ => (∑ i, a i * x i - b) / D := by
            have hsum : Measurable fun x : Fin n → ℝ => ∑ i, a i * x i :=
              Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)
            exact (hsum.sub measurable_const).div measurable_const
          exact (stdNormalCDF_continuous.measurable.comp hlin)
        have hOU := fun x => ornsteinUhlenbeck_shiftedHalfspace_eq_stdNormalCDF (n := n) a b t ht ha_norm x
        have : Measurable (fun x => ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x) := by
          simpa [hOU] using hOU_meas
        exact this.aestronglyMeasurable
      · refine Filter.Eventually.of_forall ?_
        intro x
        rw [Real.norm_eq_abs]
        have h0 : 0 ≤ ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x := by
          have hOU := ornsteinUhlenbeck_shiftedHalfspace_eq_stdNormalCDF (n := n) a b t ht ha_norm x
          simpa [hOU] using (stdNormalCDF_nonneg ((∑ i, a i * x i - b) / D))
        have h1 : ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x ≤ 1 := by
          have hOU := ornsteinUhlenbeck_shiftedHalfspace_eq_stdNormalCDF (n := n) a b t ht ha_norm x
          simpa [hOU] using (stdNormalCDF_le_one ((∑ i, a i * x i - b) / D))
        simpa [abs_of_nonneg h0] using h1
    have h_intA : MeasureTheory.Integrable (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) (gaussianPi n) := by
      refine hf_int.mul_bdd (c := 1) (measurable_const.indicator hA_meas).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ A
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have h_intB : MeasureTheory.Integrable (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) (gaussianPi n) := by
      refine hf_int.mul_bdd (c := 1) (measurable_const.indicator hBstrip_meas).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Bstrip
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have h_int_rhs :
        MeasureTheory.Integrable (fun x =>
            stdNormalCDF (-Ef / D) * (f x * A.indicator (fun _ => (1 : ℝ)) x) +
              (1/2 : ℝ) * (f x * Bstrip.indicator (fun _ => (1 : ℝ)) x)) (gaussianPi n) := by
      apply MeasureTheory.Integrable.add
      · exact h_intA.const_mul _
      · exact h_intB.const_mul _
    have h_mono :
        (∫ x, f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x ∂gaussianPi n) ≤
          ∫ x, (stdNormalCDF (-Ef / D) * (f x * A.indicator (fun _ => (1 : ℝ)) x) +
            (1/2 : ℝ) * (f x * Bstrip.indicator (fun _ => (1 : ℝ)) x)) ∂gaussianPi n := by
      refine MeasureTheory.integral_mono h_int_ou h_int_rhs ?_
      intro x
      exact hpt x
    have h_split_int :
        (∫ x, (stdNormalCDF (-Ef / D) * (f x * A.indicator (fun _ => (1 : ℝ)) x) +
            (1/2 : ℝ) * (f x * Bstrip.indicator (fun _ => (1 : ℝ)) x)) ∂gaussianPi n) =
          stdNormalCDF (-Ef / D) * (∫ x, f x * A.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) +
            (1/2 : ℝ) * (∫ x, f x * Bstrip.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) := by
      rw [MeasureTheory.integral_add (h_intA.const_mul _) (h_intB.const_mul _)]
      rw [integral_const_mul, integral_const_mul]
    simp only [gaussianMean] at h_mono h_split_int ⊢
    exact le_trans h_mono (le_of_eq h_split_int)

  -- The CDF gap bound at `Ef / D`.
  have hgap :
      (1/2 : ℝ) - stdNormalCDF (-Ef / D) ≥ min (Ef / (16 * D)) (1/4 : ℝ) := by
    have hy : 0 ≤ Ef / D := div_nonneg hEf_nonneg (le_of_lt hD_pos)
    have h := stdNormalCDF_gap_ge_min_div_sixteen_quarter (Ef / D) hy
    -- `min (Ef/D/16) (1/4) = min (Ef/(16D)) (1/4)`.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

  have h_main :
      gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x) ≤
        (1/2 : ℝ) * Ef - (Ef / 2) * min (Ef / (16 * D)) (1/4 : ℝ) := by
    -- Bound `E[f OU] ≤ 1/2 Ef - gap * EA`, then use `EA ≥ Ef/2`.
    have h_rewrite :
        gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x) ≤
          (1/2 : ℝ) * Ef - ((1/2 : ℝ) - stdNormalCDF (-Ef / D)) *
            gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) := by
      -- `EA + EB ≤ Ef`, since `A` and `Bstrip` are disjoint and so `f 1_A + f 1_Bstrip ≤ f`.
      have h_split_le : gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) +
          gaussianMean n (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) ≤ Ef := by
        have hpt : ∀ x, f x * A.indicator (fun _ => (1 : ℝ)) x +
            f x * Bstrip.indicator (fun _ => (1 : ℝ)) x ≤ f x := by
          intro x
          by_cases hxA : x ∈ A
          · have hxB : x ∉ Bstrip := by
              simp only [Bstrip, Set.mem_ofPred_eq, not_and]
              intro h
              have hxA' : ∑ i, a i * x i ≤ b - Ef := by simpa [A] using hxA
              linarith
            simp only [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, mul_one, mul_zero, add_zero]
            exact le_refl _
          · by_cases hxB : x ∈ Bstrip
            · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB, mul_zero, mul_one, zero_add]
              exact le_refl _
            · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB, mul_zero, add_zero]
              exact hf_nonneg x
        have h_intA : MeasureTheory.Integrable (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x)
            (gaussianPi n) := by
          refine hf_int.mul_bdd (c := 1) (measurable_const.indicator hA_meas).aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall ?_
          intro x
          rw [Real.norm_eq_abs]
          by_cases hx : x ∈ A
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
        have h_intB : MeasureTheory.Integrable (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x)
            (gaussianPi n) := by
          refine hf_int.mul_bdd (c := 1) (measurable_const.indicator hBstrip_meas).aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall ?_
          intro x
          rw [Real.norm_eq_abs]
          by_cases hx : x ∈ Bstrip
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
        have h_mono :
            (∫ x, (f x * A.indicator (fun _ => (1 : ℝ)) x +
              f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) ∂gaussianPi n) ≤
              ∫ x, f x ∂gaussianPi n := by
          refine MeasureTheory.integral_mono (h_intA.add h_intB) hf_int ?_
          intro x
          exact hpt x
        change
          (∫ x, f x * A.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) +
            (∫ x, f x * Bstrip.indicator (fun _ => (1 : ℝ)) x ∂gaussianPi n) ≤
              ∫ x, f x ∂gaussianPi n
        simpa [MeasureTheory.integral_add h_intA h_intB] using h_mono
      have hEB_le : gaussianMean n (fun x => f x * Bstrip.indicator (fun _ => (1 : ℝ)) x) ≤
          Ef - gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) := by
        linarith [h_split_le]
      linarith [hAB, hEB_le]
    have hEA : gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) ≥ Ef / 2 := by
      linarith [h_mass_A]
    have h0 : 0 ≤ (1/2 : ℝ) - stdNormalCDF (-Ef / D) := by
      have : stdNormalCDF (-Ef / D) ≤ (1/2 : ℝ) := by
        -- since `-Ef/D ≤ 0`
        have hle : (-Ef / D) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg
          · linarith [hEf_nonneg]
          · exact le_of_lt hD_pos
        have := stdNormalCDF_strictMono.monotone hle
        simpa [stdNormalCDF_zero] using this
      linarith
    have hmin : min (Ef / (16 * D)) (1/4 : ℝ) ≤ (1/2 : ℝ) - stdNormalCDF (-Ef / D) := by
      linarith [hgap]
    have hEf2 : 0 ≤ Ef / 2 := by linarith [hEf_nonneg]
    -- `E[f·OU] ≤ Ef/2 - gap·EA ≤ Ef/2 - gap·Ef/2 ≤ Ef/2 - min·Ef/2`.
    have hstep1 : gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t
        (setIndicator' (shiftedHalfspaceSet a b t)) x) ≤
        (1/2 : ℝ) * Ef - ((1/2 : ℝ) - stdNormalCDF (-Ef / D)) * (Ef / 2) := by
      have hmul_EA : ((1/2 : ℝ) - stdNormalCDF (-Ef / D)) * (Ef / 2) ≤
          ((1/2 : ℝ) - stdNormalCDF (-Ef / D)) *
            gaussianMean n (fun x => f x * A.indicator (fun _ => (1 : ℝ)) x) := by
        exact mul_le_mul_of_nonneg_left hEA h0
      linarith [h_rewrite, hmul_EA]
    have hstep2 : (1/2 : ℝ) * Ef - ((1/2 : ℝ) - stdNormalCDF (-Ef / D)) * (Ef / 2) ≤
        (1/2 : ℝ) * Ef - (Ef / 2) * min (Ef / (16 * D)) (1/4 : ℝ) := by
      have hmul : min (Ef / (16 * D)) (1/4 : ℝ) * (Ef / 2) ≤
          ((1/2 : ℝ) - stdNormalCDF (-Ef / D)) * (Ef / 2) := by
        exact mul_le_mul_of_nonneg_right hmin hEf2
      linarith [hmul]
    linarith [hstep1, hstep2]

  have h_final :
      (1/2 : ℝ) * Ef - (Ef / 2) * min (Ef / (16 * D)) (1/4 : ℝ) ≤
        max ((1/2) * Ef - (1/32) * Ef^2 / D) ((3/8) * Ef) := by
    by_cases hmin : Ef / (16 * D) ≤ (1/4 : ℝ)
    · -- Case min = Ef/(16D): the left side is Ef/2 - Ef²/(32D).
      have hmin' : min (Ef / (16 * D)) (1/4 : ℝ) = Ef / (16 * D) := min_eq_left hmin
      rw [hmin']
      apply le_max_of_le_left
      have heq : (Ef / 2) * (Ef / (16 * D)) = (1/32 : ℝ) * Ef^2 / D := by
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        field_simp
        ring
      rw [heq]
    · -- Case min = 1/4: the left side is Ef/2 - Ef/8 = 3Ef/8.
      have hmin' : min (Ef / (16 * D)) (1/4 : ℝ) = (1/4 : ℝ) := min_eq_right (le_of_not_ge hmin)
      rw [hmin']
      apply le_max_of_le_right
      have heq : (1/2 : ℝ) * Ef - (Ef / 2) * (1/4 : ℝ) = (3/8 : ℝ) * Ef := by ring
      rw [heq]

  have : gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (setIndicator' (shiftedHalfspaceSet a b t)) x) ≤
      max ((1/2) * Ef - (1/32) * Ef^2 / D) ((3/8) * Ef) :=
    le_trans h_main h_final
  simpa [Ef, pow_two, mul_assoc, mul_left_comm, mul_comm] using this

end Gaussian.RobustBorell
