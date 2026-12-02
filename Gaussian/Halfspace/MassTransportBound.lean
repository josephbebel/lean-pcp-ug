import Gaussian.Hermite.Expansion.CoefficientBound
import Gaussian.CDF.LinearBound
import Gaussian.Isoperimetry.Euclidean.Thickening
import Gaussian.OU.Indicator
import Mathlib.Probability.Moments.Variance
import Gaussian.RobustBorell.TimeReversal.WeightedMinArg
import Gaussian.Borell.Crossing

/-!
# Mass transport bounds for Gaussian halfspaces

For the Ornstein–Uhlenbeck semigroup `P_t`, a halfspace `B = {⟨a,x⟩ ≥ b}` with `‖a‖ = 1` and its
shifted version `B' = {⟨a,x⟩ ≥ e^{-t} b}`, this file bounds how much mass `P_t` moves across the
boundary: for `0 ≤ f ≤ 1` supported on `Bᶜ`,
`E[(P_t f) · 1_{B'}] ≤ max((1/2)E[f] - c(E[f])²/√(e^{2t}-1), (3/8)E[f])`
(`halfspace_mass_transport_bound`), and the same bound for functions supported on `B`
(`halfspace_mass_transport_bound_complement`). These are steps of the time-reversal argument of
Mossel–Neeman, *Robust optimality of Gaussian noise stability* (`time_reversal_l1`).

The file also contains a pointwise and an integrated lower bound on `1/2 - P_t 1_{B'}` from the
CDF bound `1/2 - Φ(-y) ≥ (1/8) min(y, 1)`, the fact that hyperplanes are Gaussian-null and its
consequences (functions equal off a hyperplane have equal means; `P_t` does not see null sets),
absolute continuity of finite products of measures, identities for indicators of set
differences and the `L¹` distance, and the real-number inequalities used to add two mass
transport bounds.
-/

open Finset

set_option backward.isDefEq.respectTransparency false

namespace Gaussian
open Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- The indicator of the shifted halfspace `B' = {⟨a,x⟩ ≥ e^{-t} b}` associated with
`B = {⟨a,x⟩ ≥ b}`. This is the indicator used in the time-reversal lemma of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*. -/
noncomputable def shiftedHalfspaceIndicator (a : Fin n → ℝ) (b t : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => if ∑ i, a i * x i ≥ Real.exp (-t) * b then 1 else 0

/-! ## A lower bound on the gap from the normal CDF

These lemmas bound from below the gap
  `(1/2)E[f] - E[f · P_t 1_{B'}]`
for `f ≥ 0` supported on `Bᶜ`, using `1/2 - Φ(-y) ≥ (1/8) min(y, 1)` for `y ≥ 0`
(`stdNormalCDF_gap_ge_eighth_min`).
-/

/-- The argument of `Φ` in `P_t 1_{B'}(x) = Φ(cdfArgument a b t x)`:
`(e^{-t}⟨a,x⟩ - e^{-t} b) / (σ √(1 - e^{-2t}))` with `σ = √(∑ aᵢ²)`. For `⟨a,x⟩ < b` it is
negative, with absolute value `(b - ⟨a,x⟩)/(σD)`, `D = √(e^{2t} - 1)`. -/
noncomputable def cdfArgument (a : Fin n → ℝ) (b t : ℝ) (x : Fin n → ℝ) : ℝ :=
  let σ := Real.sqrt (∑ i, (a i)^2)
  (Real.exp (-t) * (∑ i, a i * x i) - Real.exp (-t) * b) / (σ * Real.sqrt (1 - Real.exp (-2*t)))

/-- The quantity `(b - ⟨a,x⟩)/(σD)` with `σ = √(∑ aᵢ²)` and `D = √(e^{2t} - 1)`; it equals
`-cdfArgument a b t x` for `t > 0` (`cdfArgumentAbs_eq_neg_cdfArgument`). -/
noncomputable def cdfArgumentAbs (a : Fin n → ℝ) (b t : ℝ) (x : Fin n → ℝ) : ℝ :=
  let σ := Real.sqrt (∑ i, (a i)^2)
  let D := Real.sqrt (Real.exp (2*t) - 1)
  (b - ∑ i, a i * x i) / (σ * D)

/-- For `t > 0` and `a ≠ 0`, `cdfArgumentAbs a b t x = -cdfArgument a b t x`. -/
lemma cdfArgumentAbs_eq_neg_cdfArgument (a : Fin n → ℝ) (b t : ℝ) (ht : 0 < t)
    (hσ_pos : 0 < ∑ i, (a i : ℝ)^2) (x : Fin n → ℝ):
    cdfArgumentAbs a b t x = -cdfArgument a b t x := by
  simp only [cdfArgumentAbs, cdfArgument]
  have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have h_one_sub_pos : 0 < 1 - Real.exp (-2*t) := by
    have : Real.exp (-2*t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hD_pos : 0 < Real.sqrt (Real.exp (2*t) - 1) := by
    apply Real.sqrt_pos_of_pos
    have h1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * t)
    linarith
  have hσ_pos' : 0 < Real.sqrt (∑ i, (a i)^2) := Real.sqrt_pos_of_pos hσ_pos
  -- √(1 - e^{-2t}) = e^{-t} * √(e^{2t} - 1)
  have h_sqrt_eq : Real.sqrt (1 - Real.exp (-2*t)) = Real.exp (-t) * Real.sqrt (Real.exp (2*t) - 1) := by
    rw [← Real.sqrt_sq (le_of_lt hρ_pos)]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have h1 : Real.exp (-t) ^ 2 = Real.exp (-2*t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h1]
    have h2 : Real.exp (-2*t) * (Real.exp (2*t) - 1) = 1 - Real.exp (-2*t) := by
      rw [mul_sub, ← Real.exp_add]; ring_nf; simp [Real.exp_zero]
    exact h2.symm
  rw [h_sqrt_eq]
  field_simp
  ring

/-- On the support (where ⟨a,x⟩ < b), cdfArgumentAbs is nonnegative. -/
lemma cdfArgumentAbs_nonneg (a : Fin n → ℝ) (b t : ℝ) (x : Fin n → ℝ)
    (hx : ∑ i, a i * x i < b) : 0 ≤ cdfArgumentAbs a b t x := by
  simp only [cdfArgumentAbs]
  apply div_nonneg
  · linarith  -- numerator: b - ⟨a,x⟩ > 0
  · apply mul_nonneg
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_nonneg _

/-- `cdfArgumentAbs a b t` is measurable. -/
lemma cdfArgumentAbs_measurable (a : Fin n → ℝ) (b t : ℝ) :
    Measurable (cdfArgumentAbs a b t) := by
  unfold cdfArgumentAbs
  apply Measurable.div
  · apply Measurable.sub measurable_const
    exact Finset.measurable_fun_sum Finset.univ
      (fun i _ => (measurable_pi_apply (X := fun _ : Fin n => ℝ) i).const_mul (a i))
  · exact measurable_const

/-- Pointwise CDF gap bound: for `t > 0`, `a ≠ 0` and `x` with `⟨a,x⟩ < b`,
`1/2 - P_t 1_{B'}(x) ≥ (1/8) * min(cdfArgumentAbs a b t x, 1)`. -/
lemma cdf_gap_pointwise (a : Fin n → ℝ) (b t : ℝ) (ht : 0 < t)
    (hσ_pos : 0 < ∑ i, (a i : ℝ)^2) (x : Fin n → ℝ) (hx : ∑ i, a i * x i < b) :
    (1/2 : ℝ) - ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x ≥
      (1/8) * min (cdfArgumentAbs a b t x) 1 := by
  have h_formula := ornsteinUhlenbeck_general_halfspace n t ht a (Real.exp (-t) * b) hσ_pos x
  have h_shifted_eq : shiftedHalfspaceIndicator a b t = setIndicator' {y | ∑ i, a i * y i ≥ Real.exp (-t) * b} := by
    ext y; simp [shiftedHalfspaceIndicator, setIndicator']
  rw [h_shifted_eq, h_formula]
  -- The argument of Φ is negative on Bᶜ
  let σ := Real.sqrt (∑ i, (a i)^2)
  let arg := (∑ i, a i * (Real.exp (-t) * x i) - Real.exp (-t) * b) / (σ * Real.sqrt (1 - Real.exp (-2*t)))
  have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have h_one_sub_pos : 0 < 1 - Real.exp (-2*t) := by
    have : Real.exp (-2*t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hσ_pos' : 0 < σ := Real.sqrt_pos_of_pos hσ_pos
  have h_sqrt_pos : 0 < Real.sqrt (1 - Real.exp (-2*t)) := Real.sqrt_pos_of_pos h_one_sub_pos
  have h_denom_pos : 0 < σ * Real.sqrt (1 - Real.exp (-2*t)) := mul_pos hσ_pos' h_sqrt_pos
  have h_sum_scale : ∑ i, a i * (Real.exp (-t) * x i) = Real.exp (-t) * ∑ i, a i * x i := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  have h_arg_neg : arg < 0 := by
    apply div_neg_of_neg_of_pos
    · rw [h_sum_scale]
      have h_diff_neg : ∑ i, a i * x i - b < 0 := by linarith
      calc Real.exp (-t) * ∑ i, a i * x i - Real.exp (-t) * b
          = Real.exp (-t) * (∑ i, a i * x i - b) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hρ_pos h_diff_neg
    · exact h_denom_pos
  -- 1/2 - Φ(-y) ≥ (1/8) * min(y, 1) for y = -arg ≥ 0
  have h_abs_arg : -arg = cdfArgumentAbs a b t x := by
    simp only [cdfArgumentAbs, arg, σ]
    have hD_pos : 0 < Real.sqrt (Real.exp (2*t) - 1) := by
      apply Real.sqrt_pos_of_pos
      have h1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * t)
      linarith
    have h_sqrt_eq : Real.sqrt (1 - Real.exp (-2*t)) = Real.exp (-t) * Real.sqrt (Real.exp (2*t) - 1) := by
      rw [← Real.sqrt_sq (le_of_lt hρ_pos)]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      have h1 : Real.exp (-t) ^ 2 = Real.exp (-2*t) := by rw [sq, ← Real.exp_add]; ring_nf
      rw [h1]
      have h2 : Real.exp (-2*t) * (Real.exp (2*t) - 1) = 1 - Real.exp (-2*t) := by
        rw [mul_sub, ← Real.exp_add]; ring_nf; simp [Real.exp_zero]
      exact h2.symm
    rw [h_sqrt_eq, h_sum_scale]
    field_simp
    ring
  have h_abs_nonneg : 0 ≤ -arg := by linarith
  have h_cdf_bound := stdNormalCDF_gap_ge_eighth_min (-arg) h_abs_nonneg
  calc (1/2 : ℝ) - stdNormalCDF arg
      = 1/2 - stdNormalCDF (- (-arg)) := by ring_nf
    _ ≥ (1/8) * min (-arg) 1 := h_cdf_bound
    _ = (1/8) * min (cdfArgumentAbs a b t x) 1 := by rw [h_abs_arg]

/-- Integrated CDF gap bound: for `t > 0`, `a ≠ 0` and integrable `f ≥ 0` vanishing on
`B = {⟨a,x⟩ ≥ b}`,
`(1/2)E[f] - E[f · P_t 1_{B'}] ≥ (1/8) E[f · min(cdfArgumentAbs a b t ·, 1)]`. -/
lemma cdf_gap_integrated (a : Fin n → ℝ) (b t : ℝ) (ht : 0 < t)
    (hσ_pos : 0 < ∑ i, (a i : ℝ)^2)
    (f : (Fin n → ℝ) → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_support : ∀ x, (∑ i, a i * x i ≥ b) → f x = 0)
    (_hf_meas : Measurable f)
    (_hf_int : MeasureTheory.Integrable f (gaussianPi n)) :
    (1/2 : ℝ) * gaussianMean n f -
      gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x) ≥
    (1/8) * gaussianMean n (fun x => f x * min (cdfArgumentAbs a b t x) 1) := by
  classical
  let μ : Measure (Fin n → ℝ) := gaussianPi n
  have hf_int : MeasureTheory.Integrable f μ := by simpa [μ] using _hf_int

  let ou : (Fin n → ℝ) → ℝ :=
    fun x => ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x

  -- Explicit halfspace formula for `ou`, used for measurability and bounds.
  have h_shifted_eq :
      shiftedHalfspaceIndicator a b t =
        setIndicator' {y | ∑ i, a i * y i ≥ Real.exp (-t) * b} := by
    ext y; simp [shiftedHalfspaceIndicator, setIndicator']

  have h_formula :
      ∀ x,
        ou x =
          stdNormalCDF
            ((∑ i, a i * (Real.exp (-t) * x i) - Real.exp (-t) * b) /
              (Real.sqrt (∑ i, (a i)^2) * Real.sqrt (1 - Real.exp (-2 * t)))) := by
    intro x
    have h :=
      ornsteinUhlenbeck_general_halfspace (n := n) t ht a (Real.exp (-t) * b) hσ_pos x
    simpa [ou, h_shifted_eq] using h

  have h_ou_meas : AEStronglyMeasurable ou μ := by
    have h_arg_meas :
        Measurable fun x : Fin n → ℝ =>
          ((∑ i, a i * (Real.exp (-t) * x i) - Real.exp (-t) * b) /
            (Real.sqrt (∑ i, (a i)^2) * Real.sqrt (1 - Real.exp (-2 * t)))) := by
      have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, a i * (Real.exp (-t) * x i)) :=
        Finset.measurable_fun_sum Finset.univ fun i _ =>
          ((measurable_pi_apply (X := fun _ : Fin n => ℝ) i).const_mul
            (Real.exp (-t))).const_mul (a i)
      exact (hsum.sub (measurable_const (a := Real.exp (-t) * b))).div_const _
    have h_meas :
        Measurable (fun x : Fin n → ℝ => stdNormalCDF
          ((∑ i, a i * (Real.exp (-t) * x i) - Real.exp (-t) * b) /
            (Real.sqrt (∑ i, (a i)^2) * Real.sqrt (1 - Real.exp (-2 * t))))) :=
      stdNormalCDF_continuous.measurable.comp h_arg_meas
    have h_eq :
        ou =ᵐ[μ]
          (fun x : Fin n → ℝ =>
            stdNormalCDF
              ((∑ i, a i * (Real.exp (-t) * x i) - Real.exp (-t) * b) /
                (Real.sqrt (∑ i, (a i)^2) * Real.sqrt (1 - Real.exp (-2 * t))))) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      exact h_formula x
    have h_ae :
        AEMeasurable ou μ := by
      have : AEMeasurable
          (fun x : Fin n → ℝ =>
            stdNormalCDF
              ((∑ i, a i * (Real.exp (-t) * x i) - Real.exp (-t) * b) /
                (Real.sqrt (∑ i, (a i)^2) * Real.sqrt (1 - Real.exp (-2 * t))))) μ :=
        h_meas.aemeasurable
      exact (aemeasurable_congr h_eq).2 this
    exact h_ae.aestronglyMeasurable

  have h_ou_bound : ∀ᵐ x ∂μ, ‖ou x‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, h_formula x]
    set e : ℝ :=
      ((∑ i, a i * (Real.exp (-t) * x i) - Real.exp (-t) * b) /
        (Real.sqrt (∑ i, (a i)^2) * Real.sqrt (1 - Real.exp (-2 * t)))) with he
    have h0 : 0 ≤ stdNormalCDF e := stdNormalCDF_nonneg _
    have h1 : stdNormalCDF e ≤ 1 := stdNormalCDF_le_one _
    have habs : |stdNormalCDF e| = stdNormalCDF e := abs_of_nonneg h0
    simpa [he.symm, habs] using h1

  have h_int_ou : MeasureTheory.Integrable (fun x => f x * ou x) μ :=
    hf_int.mul_bdd h_ou_meas h_ou_bound

  have h_int_rhs : MeasureTheory.Integrable (fun x => f x * ((1/2 : ℝ) - ou x)) μ := by
    convert (hf_int.mul_const (1/2)).sub h_int_ou using 1
    ext x
    simp [mul_sub]

  have h_pointwise :
      ∀ x, (1/8 : ℝ) * (f x * min (cdfArgumentAbs a b t x) 1) ≤
        f x * ((1/2 : ℝ) - ou x) := by
    intro x
    by_cases hx : (∑ i, a i * x i < b)
    · have h_gap := cdf_gap_pointwise (n := n) a b t ht hσ_pos x hx
      have hf0 : 0 ≤ f x := hf_nonneg x
      have := mul_le_mul_of_nonneg_left h_gap hf0
      simpa [ou, mul_assoc, mul_left_comm, mul_comm] using this
    · have hx' : (∑ i, a i * x i ≥ b) := by linarith
      have hfz : f x = 0 := hf_support x hx'
      simp [hfz, ou]

  have h_lhs_nonneg :
      ∀ᵐ x ∂μ, 0 ≤ (1/8 : ℝ) * (f x * min (cdfArgumentAbs a b t x) 1) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    by_cases hx : (∑ i, a i * x i ≥ b)
    · have hfz : f x = 0 := hf_support x hx
      simp [hfz]
    · have hx' : (∑ i, a i * x i < b) := by linarith
      have habs_nonneg : 0 ≤ cdfArgumentAbs a b t x :=
        cdfArgumentAbs_nonneg (n := n) a b t x hx'
      have hmin_nonneg : 0 ≤ min (cdfArgumentAbs a b t x) 1 :=
        le_min habs_nonneg (by norm_num)
      have hf0 : 0 ≤ f x := hf_nonneg x
      nlinarith

  have hI :
      (∫ x, (1/8 : ℝ) * (f x * min (cdfArgumentAbs a b t x) 1) ∂μ) ≤
        ∫ x, f x * ((1/2 : ℝ) - ou x) ∂μ := by
    have h_ae :
        (fun x => (1/8 : ℝ) * (f x * min (cdfArgumentAbs a b t x) 1)) ≤ᵐ[μ]
          fun x => f x * ((1/2 : ℝ) - ou x) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      exact h_pointwise x
    exact MeasureTheory.integral_mono_of_nonneg h_lhs_nonneg h_int_rhs h_ae

  have h_lhs_eq :
      (1/8 : ℝ) * gaussianMean n (fun x => f x * min (cdfArgumentAbs a b t x) 1) =
        ∫ x, (1/8 : ℝ) * (f x * min (cdfArgumentAbs a b t x) 1) ∂μ := by
    change (1 / 8 : ℝ) * (∫ x, f x * min (cdfArgumentAbs a b t x) 1 ∂μ) =
      ∫ x, (1 / 8 : ℝ) * (f x * min (cdfArgumentAbs a b t x) 1) ∂μ
    exact (MeasureTheory.integral_const_mul
      (μ := μ) (r := (1 / 8 : ℝ))
      (f := fun x => f x * min (cdfArgumentAbs a b t x) 1)).symm

  have h_rhs_eq :
      (1/2 : ℝ) * gaussianMean n f -
          gaussianMean n (fun x => f x * ou x) =
        ∫ x, f x * ((1/2 : ℝ) - ou x) ∂μ := by
    have h1 : MeasureTheory.Integrable (fun x => f x * (1/2 : ℝ)) μ := hf_int.mul_const (1/2)
    have h2 : MeasureTheory.Integrable (fun x => f x * ou x) μ := h_int_ou
    calc
      (1/2 : ℝ) * gaussianMean n f - gaussianMean n (fun x => f x * ou x)
          = (1/2 : ℝ) * (∫ x, f x ∂μ) - ∫ x, f x * ou x ∂μ := by
              change (1 / 2 : ℝ) * (∫ x, f x ∂gaussianPi n) -
                  ∫ x, f x * ou x ∂gaussianPi n =
                (1 / 2 : ℝ) * (∫ x, f x ∂μ) - ∫ x, f x * ou x ∂μ
              simp [μ]
      _ = (∫ x, f x ∂μ) * (1/2 : ℝ) - ∫ x, f x * ou x ∂μ := by ring
      _ = (∫ x, f x * (1/2 : ℝ) ∂μ) - ∫ x, f x * ou x ∂μ := by
              simp [MeasureTheory.integral_mul_const]
      _ = ∫ x, (f x * (1/2 : ℝ) - f x * ou x) ∂μ := (MeasureTheory.integral_sub h1 h2).symm
      _ = ∫ x, f x * ((1/2 : ℝ) - ou x) ∂μ := by
              refine MeasureTheory.integral_congr_ae ?_
              refine Filter.Eventually.of_forall ?_
              intro x
              ring

  have : (1/8 : ℝ) * gaussianMean n (fun x => f x * min (cdfArgumentAbs a b t x) 1) ≤
      (1/2 : ℝ) * gaussianMean n f - gaussianMean n (fun x => f x * ou x) := by
    calc
      (1/8 : ℝ) * gaussianMean n (fun x => f x * min (cdfArgumentAbs a b t x) 1) =
          ∫ x, (1/8 : ℝ) * (f x * min (cdfArgumentAbs a b t x) 1) ∂μ := by
            simpa using h_lhs_eq
      _ ≤ ∫ x, f x * ((1/2 : ℝ) - ou x) ∂μ := by
            simpa using hI
      _ = (1/2 : ℝ) * gaussianMean n f - gaussianMean n (fun x => f x * ou x) := by
            simpa using h_rhs_eq.symm
  linarith [this]

/-- **Mass transport lemma for halfspaces** (the time-reversal lemma of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*).

Let `‖a‖ = 1`, `B = {⟨a,x⟩ ≥ b}` and `B' = {⟨a,x⟩ ≥ e^{-t}b}` the shifted halfspace, `t > 0`. For
measurable `f` with `0 ≤ f ≤ 1` vanishing on `B`, there is `c ≥ 1/32` with
  `E[(P_t f) · 1_{B'}] ≤ max((1/2)E[f] - c(E[f])²/√(e^{2t}-1), (3/8)E[f])`.
The proof takes `c = 1/32`.

The indicator is that of `B'`, not `B`: `P_t 1_{B'}(x) = Φ((⟨a,x⟩ - b)/√(e^{2t}-1))` has argument
`≤ 0` on `Bᶜ`, so the bound holds for every `b`, positive or negative. The maximum covers two
regimes: for small `E[f]` the quadratic deficit is the better bound, for large `E[f]` the
factor `3/8 < 1/2`.

Proof: by self-adjointness of `P_t` the left side equals `E[f · P_t 1_{B'}]`, and
`timeReversal_weighted_min_arg_lower_bound` bounds this. -/
lemma halfspace_mass_transport_bound (f : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) (b : ℝ)
    (ha_norm : ∑ i, (a i)^2 = 1)  -- Normalized halfspace direction
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_support : ∀ x, (∑ i, a i * x i ≥ b) → f x = 0)
    (hf_meas : Measurable f)
    (hf_le_one : ∀ x, f x ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    ∃ (c : ℝ), 0 < c ∧ c ≥ 1/32 ∧
    gaussianMean n (fun x => ornsteinUhlenbeck' n t f x * shiftedHalfspaceIndicator a b t x) ≤
    max ((1/2) * gaussianMean n f - c * (gaussianMean n f)^2 / Real.sqrt (Real.exp (2*t) - 1))
        ((3/8) * gaussianMean n f) := by
  classical
  refine ⟨(1/32 : ℝ), by norm_num, by norm_num, ?_⟩

  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    rw [abs_le]
    exact ⟨by linarith [hf_nonneg x], hf_le_one x⟩

  have h_shifted_eq :
      shiftedHalfspaceIndicator a b t = setIndicator' (shiftedHalfspaceSet (n := n) a b t) := by
    ext x
    simp [shiftedHalfspaceIndicator, shiftedHalfspaceSet, setIndicator']

  have h_shifted_meas : Measurable (shiftedHalfspaceIndicator a b t) := by
    have h_sum_meas : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i) := by
      simpa using
        (Finset.measurable_sum (s := Finset.univ)
          (f := fun i : Fin n => fun x : Fin n → ℝ => a i * x i)
          (fun i _ => measurable_const.mul (measurable_pi_apply i)))
    have hB_meas : MeasurableSet (shiftedHalfspaceSet (n := n) a b t) := by
      simpa [shiftedHalfspaceSet, ge_iff_le] using (measurableSet_le measurable_const h_sum_meas)
    rw [h_shifted_eq]
    change Measurable
      ((shiftedHalfspaceSet (n := n) a b t).indicator fun _ : Fin n → ℝ => (1 : ℝ))
    exact measurable_const.indicator hB_meas

  have h_shifted_bdd : ∃ M : ℝ, ∀ x, |shiftedHalfspaceIndicator a b t x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    simp only [shiftedHalfspaceIndicator]
    split_ifs <;> simp

  have h_selfadj :
      gaussianMean n (fun x => ornsteinUhlenbeck' n t f x * shiftedHalfspaceIndicator a b t x) =
        gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x) := by
    simpa using
      (ornsteinUhlenbeck_selfAdjoint (n := n) (f := f) (g := shiftedHalfspaceIndicator a b t) (t := t)
        (ht := le_of_lt ht) hf_meas h_shifted_meas hf_bdd h_shifted_bdd)

  have hEf_nonneg : 0 ≤ gaussianMean n f := by
    have : 0 ≤ ∫ x, f x ∂gaussianPi n :=
      MeasureTheory.integral_nonneg (fun x => hf_nonneg x)
    change 0 ≤ ∫ x, f x ∂gaussianPi n
    exact this

  by_cases hEf0 : gaussianMean n f = 0
  · have hOU_nonneg : ∀ x, 0 ≤ ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x := by
      intro x
      apply ornsteinUhlenbeck'_nonneg
      intro y
      simp only [shiftedHalfspaceIndicator]
      split_ifs <;> linarith
    have hOU_le_one : ∀ x, ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x ≤ 1 := by
      intro x
      apply ornsteinUhlenbeck'_le_one
      · intro y
        simp only [shiftedHalfspaceIndicator]
        split_ifs <;> linarith
      · intro y
        simp only [shiftedHalfspaceIndicator]
        split_ifs <;> linarith
    have h_prod_le :
        gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x) ≤
          gaussianMean n f := by
      unfold gaussianMean
      refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
      · exact Filter.Eventually.of_forall (fun x => mul_nonneg (hf_nonneg x) (hOU_nonneg x))
      · exact MeasureTheory.Integrable.of_bound (C := 1) hf_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall (fun x => by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hf_nonneg x], hf_le_one x⟩))
      · exact Filter.Eventually.of_forall (fun x => by
          calc f x * ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x
              ≤ f x * 1 := by
                    exact mul_le_mul_of_nonneg_left (hOU_le_one x) (hf_nonneg x)
            _ = f x := by simp)
    have h_rhs :
        max ((1/2) * gaussianMean n f - (1/32 : ℝ) * (gaussianMean n f) ^ 2 / Real.sqrt (Real.exp (2 * t) - 1))
            ((3/8) * gaussianMean n f) = 0 := by
      simp [hEf0]
    rw [h_selfadj, h_rhs]
    calc gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x)
        ≤ gaussianMean n f := h_prod_le
      _ = 0 := hEf0
  · have hEf_pos : 0 < gaussianMean n f := lt_of_le_of_ne hEf_nonneg (Ne.symm hEf0)
    have hTR :=
      timeReversal_weighted_min_arg_lower_bound (n := n) a b t ht ha_norm f hf_nonneg hf_support hf_le_one
        hf_meas hEf_pos
    have hTR' :
        gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t (shiftedHalfspaceIndicator a b t) x) ≤
          max ((1/2) * gaussianMean n f - (1/32 : ℝ) * (gaussianMean n f) ^ 2 / Real.sqrt (Real.exp (2 * t) - 1))
              ((3/8) * gaussianMean n f) := by
      simpa [h_shifted_eq] using hTR
    simpa [h_selfadj] using hTR'

/-! ## Lemmas for the time-reversal proposition

These lemmas are steps of the time-reversal proposition of Mossel–Neeman (`time_reversal_l1`).
-/

/-- **Mass transport bound for functions supported on the halfspace `B`.**

The complement form of `halfspace_mass_transport_bound`: if `‖a‖ = 1`, `t > 0`, and `g` is
measurable with values in `[0,1]`, vanishes on `{⟨a,x⟩ < b}` and on the hyperplane
`{⟨a,x⟩ = b}`, then there is `c ≥ 1/32` with
`E[(P_t g) · 1_{(B')ᶜ}] ≤ max((1/2)E[g] - c(E[g])²/√(e^{2t}-1), (3/8)E[g])`, where
`1_{(B')ᶜ} = 1 - shiftedHalfspaceIndicator a b t`.

The proof applies `halfspace_mass_transport_bound` to the halfspace `{⟨-a,x⟩ ≥ -b}`. The two
vanishing hypotheses together say that `g = 0` on `{⟨-a,x⟩ ≥ -b}`, which that lemma requires
pointwise; the two indicators of `(B')ᶜ` then agree off a Gaussian-null hyperplane. -/
lemma halfspace_mass_transport_bound_complement (g : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) (b : ℝ)
    (ha_norm : ∑ i, (a i)^2 = 1)  -- Normalized halfspace direction
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_support : ∀ x, (∑ i, a i * x i < b) → g x = 0)  -- g supported on B = {⟨a,x⟩ ≥ b}
    (hg_boundary : ∀ x, (∑ i, a i * x i = b) → g x = 0) -- g vanishes on the boundary hyperplane
    (hg_meas : Measurable g)
    (hg_le_one : ∀ x, g x ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    ∃ (c : ℝ), 0 < c ∧ c ≥ 1/32 ∧
    gaussianMean n (fun x => ornsteinUhlenbeck' n t g x *
        (1 - shiftedHalfspaceIndicator a b t x)) ≤
    max ((1/2) * gaussianMean n g - c * (gaussianMean n g)^2 / Real.sqrt (Real.exp (2*t) - 1))
        ((3/8) * gaussianMean n g) := by
  -- Apply `halfspace_mass_transport_bound` to `a' = -a`, `b' = -b`.

  have ha : a ≠ 0 := by
    intro h_eq
    simp only [h_eq, Pi.zero_apply, sq, zero_mul, Finset.sum_const_zero] at ha_norm
    exact one_ne_zero ha_norm.symm

  let a' : Fin n → ℝ := fun i => -a i
  let b' : ℝ := -b

  -- `g = 0` on `{⟨a',x⟩ ≥ b'}`
  have hg_support' : ∀ x, (∑ i, a' i * x i ≥ b') → g x = 0 := by
    intro x hx
    simp only [a', b', neg_mul] at hx
    have h_sum_eq : ∑ i : Fin n, -(a i * x i) = -(∑ i : Fin n, a i * x i) :=
      Finset.sum_neg_distrib (f := fun i => a i * x i)
    rw [h_sum_eq] at hx
    have h_neg : -(∑ i, a i * x i) ≥ -b := hx
    have h_le : ∑ i, a i * x i ≤ b := by linarith
    -- If `⟨a,x⟩ < b` use `hg_support`; in the equality case use `hg_boundary`.
    by_cases hlt : ∑ i, a i * x i < b
    · exact hg_support x hlt
    · -- `⟨a,x⟩ ≤ b` and `⟨a,x⟩ ≥ b`, so `⟨a,x⟩ = b`
      push Not at hlt
      have h_eq : ∑ i, a i * x i = b := le_antisymm h_le hlt
      exact hg_boundary x h_eq

  have ha'_norm : ∑ i, (a' i)^2 = 1 := by
    simp only [a', neg_sq]
    exact ha_norm

  obtain ⟨c, hc_pos, hc_ge, h_bound⟩ := halfspace_mass_transport_bound g a' b' ha'_norm hg_nonneg hg_support' hg_meas hg_le_one t ht

  use c
  refine ⟨hc_pos, hc_ge, ?_⟩

  -- The two integrands agree off the hyperplane {∑ a_i x_i = e^{-t} b}, which has Gaussian
  -- measure zero.
  calc gaussianMean n (fun x => ornsteinUhlenbeck' n t g x * (1 - shiftedHalfspaceIndicator a b t x))
      = gaussianMean n (fun x => ornsteinUhlenbeck' n t g x * shiftedHalfspaceIndicator a' b' t x) := by
        apply MeasureTheory.integral_congr_ae
        let c' := Real.exp (-t) * b
        let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        have h_hyperplane_zero : gaussianMeasure {x : Fin n → ℝ | ∑ i, a i * x i = c'} = 0 :=
          hyperplane_gaussianMeasure_zero n a c' ha
        have h_hyperplane_ennreal : γn {x : Fin n → ℝ | ∑ i, a i * x i = c'} = 0 := by
          have ht : (γn {x : Fin n → ℝ | ∑ i, a i * x i = c'}).toReal = 0 := by
            simp only [gaussianMeasure, gaussianMeasure', c'] at h_hyperplane_zero
            convert h_hyperplane_zero
          have hne : γn {x : Fin n → ℝ | ∑ i, a i * x i = c'} ≠ ⊤ :=
            MeasureTheory.measure_ne_top _ _
          rcases (ENNReal.toReal_eq_zero_iff (γn _)).1 ht with h0 | htop
          · exact h0
          · exact (hne htop).elim
        -- The functions differ only on the hyperplane
        have h_eq_off_hyperplane :
            ∀ x, ∑ i, a i * x i ≠ c' →
              ornsteinUhlenbeck' n t g x * (1 - shiftedHalfspaceIndicator a b t x) =
              ornsteinUhlenbeck' n t g x * shiftedHalfspaceIndicator a' b' t x := by
          intro x hx
          suffices h_sum : shiftedHalfspaceIndicator a b t x + shiftedHalfspaceIndicator a' b' t x = 1 by
            have h_eq : 1 - shiftedHalfspaceIndicator a b t x = shiftedHalfspaceIndicator a' b' t x := by
              linarith
            rw [h_eq]
          -- Off the hyperplane, exactly one is 1
          simp only [shiftedHalfspaceIndicator, a', b']
          have h_sum_eq : ∑ i : Fin n, (- a i) * x i = -(∑ i : Fin n, a i * x i) := by
            simp only [neg_mul, Finset.sum_neg_distrib]
          have h_b' : Real.exp (-t) * -b = -(Real.exp (-t) * b) := by ring
          rw [h_sum_eq, h_b']
          by_cases hlt : ∑ i, a i * x i < c'
          · -- Case: ∑ a_i x_i < e^{-t}b
            have h1 : ¬(∑ i, a i * x i ≥ Real.exp (-t) * b) := not_le.mpr hlt
            have h2 : -(∑ i, a i * x i) ≥ -(Real.exp (-t) * b) := by linarith
            simp only [ite_eq_right h1, ite_eq_left h2, zero_add]
          · -- Case: ∑ a_i x_i > e^{-t}b (since ≠ and not <)
            push Not at hlt
            have hgt : ∑ i, a i * x i > c' := lt_of_le_of_ne hlt (Ne.symm hx)
            have h1 : ∑ i, a i * x i ≥ Real.exp (-t) * b := le_of_lt hgt
            have h2 : ¬(-(∑ i, a i * x i) ≥ -(Real.exp (-t) * b)) := by linarith
            simp only [ite_eq_left h1, ite_eq_right h2, add_zero]
        have h_ae_not_hyperplane : ∀ᵐ x ∂γn, ∑ i, a i * x i ≠ c' := by
          rw [MeasureTheory.ae_iff]
          convert h_hyperplane_ennreal using 1
          congr 1
          ext x
          simp only [Set.mem_ofPred_eq, ne_eq, Decidable.not_not]
        filter_upwards [h_ae_not_hyperplane] with x hx
        exact h_eq_off_hyperplane x hx
    _ ≤ max ((1/2) * gaussianMean n g - c * (gaussianMean n g)^2 / Real.sqrt (Real.exp (2*t) - 1))
            ((3/8) * gaussianMean n g) := h_bound

/-- `γ(A △ B) = γ(A \ B) + γ(B \ A)` for measurable `A`, `B`, since `A △ B` is the disjoint
union of `A \ B` and `B \ A`. -/
lemma symmDiff_measure_eq_sum (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gaussianMeasure' n (symmDiff A B) =
    gaussianMeasure' n (A \ B) + gaussianMeasure' n (B \ A) := by
  -- symmDiff A B = (A \ B) ∪ (B \ A), disjoint union
  simp only [gaussianMeasure', symmDiff_def A B]
  rw [MeasureTheory.measure_union]
  · exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  · -- `A \ B` and `B \ A` are disjoint
    rw [Set.disjoint_iff]
    intro x ⟨⟨_, hxnB⟩, ⟨hxB, _⟩⟩
    exact hxnB hxB
  · exact hB.diff hA

/-- `1_A - 1_B = 1_{A\B} - 1_{B\A}` pointwise. -/
lemma indicator_diff_eq_symmDiff_parts (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    gaussianIndicator A x - gaussianIndicator B x =
    gaussianIndicator (A \ B) x - gaussianIndicator (B \ A) x := by
  simp only [gaussianIndicator, setIndicator']
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, Set.mem_sdiff]

/-- `P_t 1_A - P_t 1_B = P_t 1_{A\B} - P_t 1_{B\A}` for measurable `A`, `B`, by linearity of the
integral defining `P_t` and the pointwise identity `indicator_diff_eq_symmDiff_parts`. -/
lemma ornsteinUhlenbeck_indicator_diff (A B : Set (Fin n → ℝ)) (t : ℝ) (x : Fin n → ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ornsteinUhlenbeck' n t (gaussianIndicator A) x - ornsteinUhlenbeck' n t (gaussianIndicator B) x =
    ornsteinUhlenbeck' n t (gaussianIndicator (A \ B)) x -
    ornsteinUhlenbeck' n t (gaussianIndicator (B \ A)) x := by
  simp only [ornsteinUhlenbeck', gaussianNoiseOp]
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t)^2) * z i
  have hφ_meas : Measurable φ := Measurable.of_eval fun i =>
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have h_int : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      MeasureTheory.Integrable (fun z => gaussianIndicator S (φ z)) γn := by
    intro S hS
    have : MeasureTheory.IsProbabilityMeasure γn := inferInstance
    have : MeasureTheory.IsFiniteMeasure γn := inferInstance
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · -- measurability
      have h_eq : (fun z => gaussianIndicator S (φ z)) = Set.indicator (φ ⁻¹' S) (fun _ => (1 : ℝ)) := by
        ext z
        simp only [gaussianIndicator, setIndicator', Set.indicator, Set.mem_preimage]
      rw [h_eq]
      have hS' : MeasurableSet (φ ⁻¹' S) := hφ_meas hS
      exact (stronglyMeasurable_const.indicator hS').aestronglyMeasurable
    · -- the indicator is bounded by `1`
      filter_upwards with z
      simp only [gaussianIndicator, setIndicator', norm_eq_abs]
      split_ifs <;> simp
  rw [← MeasureTheory.integral_sub (h_int A hA) (h_int B hB)]
  rw [← MeasureTheory.integral_sub (h_int (A \ B) (hA.diff hB)) (h_int (B \ A) (hB.diff hA))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  exact indicator_diff_eq_symmDiff_parts A B (φ z)

/-- The positive part of `1_A - 1_B` is `1_{A\B}`. -/
lemma indicator_diff_pos_part (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    max (gaussianIndicator A x - gaussianIndicator B x) 0 = gaussianIndicator (A \ B) x := by
  simp only [gaussianIndicator, setIndicator']
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, Set.mem_sdiff]

/-- The positive part of `1_B - 1_A` is `1_{B\A}`. -/
lemma indicator_diff_neg_part (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    max (gaussianIndicator B x - gaussianIndicator A x) 0 = gaussianIndicator (B \ A) x := by
  simp only [gaussianIndicator, setIndicator']
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, Set.mem_sdiff]

/-- `1_{A\B}` vanishes on `B`. -/
lemma setDiff_indicator_support (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) (hx : x ∈ B) :
    gaussianIndicator (A \ B) x = 0 := by
  simp only [gaussianIndicator, setIndicator', Set.mem_sdiff]
  simp [hx]

/-- `1_{A\B} ≤ 1`. -/
lemma setDiff_indicator_le_one (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    gaussianIndicator (A \ B) x ≤ 1 := by
  simp only [gaussianIndicator, setIndicator']
  split_ifs <;> norm_num

/-- `0 ≤ 1_{A\B}`. -/
lemma setDiff_indicator_nonneg (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ gaussianIndicator (A \ B) x := by
  simp only [gaussianIndicator, setIndicator']
  split_ifs <;> norm_num

/-- `|f - g| = f + g - 2 min(f, g)` pointwise, for nonnegative `f`, `g`. -/
lemma abs_sub_eq_sum_minus_two_min {α : Type*} (f g : α → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x) (x : α) :
    |f x - g x| = f x + g x - 2 * min (f x) (g x) := by
  have hf := hf_nonneg x
  have hg := hg_nonneg x
  rcases le_or_gt (f x) (g x) with h | h
  · simp only [min_eq_left h]
    rw [abs_of_nonpos (by linarith : f x - g x ≤ 0)]
    ring
  · simp only [min_eq_right (le_of_lt h)]
    rw [abs_of_nonneg (by linarith : f x - g x ≥ 0)]
    ring

/-- `min(f, g) ≤ 1_B · f + 1_{Bᶜ} · g` pointwise. -/
lemma min_le_crossflow (f g : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    min (f x) (g x) ≤ gaussianIndicator B x * f x + gaussianIndicator Bᶜ x * g x := by
  simp only [gaussianIndicator, setIndicator', Set.mem_compl_iff]
  by_cases hB : x ∈ B
  · simp only [hB, ↓reduceIte]
    calc min (f x) (g x) ≤ f x := min_le_left (f x) (g x)
      _ = 1 * f x + 0 * g x := by ring
  · simp only [hB, ↓reduceIte]
    calc min (f x) (g x) ≤ g x := min_le_right (f x) (g x)
      _ = 0 * f x + 1 * g x := by ring

/-- **Hyperplanes have Gaussian measure zero.**

For `a ≠ 0` and any `b`, the hyperplane `{x | ⟨a,x⟩ = b}` has measure zero under the standard
Gaussian on `ℝⁿ`: it is the preimage of `{b}` under `x ↦ ⟨a,x⟩`, whose law is a nondegenerate
one-dimensional Gaussian and so has no atoms (`noAtoms_gaussianLinearForm`). -/
lemma gaussianMeasure_hyperplane_eq_zero (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
      {x | ∑ i, a i * x i = b} = 0 := by
  set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_eq : {x : Fin n → ℝ | ∑ i, a i * x i = b} =
      (fun x => ∑ i, a i * x i) ⁻¹' {b} := by ext; simp
  rw [h_eq]
  have h_meas : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [← MeasureTheory.Measure.map_apply h_meas (MeasurableSet.singleton b)]
  have hσ_sq_pos : ∑ i, (a i)^2 > 0 := by
    have h_exists := Function.ne_iff.mp ha
    obtain ⟨i, hi⟩ := h_exists
    have h_pos_term : (a i)^2 > 0 := sq_pos_of_ne_zero hi
    exact Finset.sum_pos' (fun j _ => sq_nonneg (a j)) ⟨i, Finset.mem_univ i, h_pos_term⟩
  have hσ_sq_ne : ∑ i, (a i)^2 ≠ 0 := ne_of_gt hσ_sq_pos
  have h_noAtoms := noAtoms_gaussianLinearForm n a hσ_sq_ne
  exact h_noAtoms.measure_singleton b

/-- **Functions equal off a hyperplane have equal Gaussian means.**

If `f` and `g` agree off the hyperplane `{⟨a,x⟩ = b}` with `a ≠ 0`, their Gaussian means are
equal, since the hyperplane is Gaussian-null. -/
lemma gaussianMean_eq_of_eq_off_hyperplane (f g : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0)
    (h_eq : ∀ x, ∑ i, a i * x i ≠ b → f x = g x) :
    gaussianMean n f = gaussianMean n g := by
  simp only [gaussianMean]
  apply MeasureTheory.integral_congr_ae
  -- f = g almost everywhere because they differ only on a null set (the hyperplane)
  have h_null := gaussianMeasure_hyperplane_eq_zero a b ha
  have h_ae : ∀ᵐ x ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)),
      f x = g x := by
    rw [MeasureTheory.ae_iff]
    -- {x | ¬(f x = g x)} ⊆ {x | ⟨a,x⟩ = b} which has measure 0
    apply MeasureTheory.measure_mono_null (t := {x | (∑ i, a i * x i : ℝ) = b})
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      by_contra h_ne
      exact hx (h_eq x h_ne)
    · exact h_null
  exact h_ae

/-- Finite products of measures inherit absolute continuity from their factors: if
`μ i ≪ ν i` for all `i : Fin n`, then `Measure.pi μ ≪ Measure.pi ν`.

The proof is by induction on `n`, splitting off the first factor with
`measurePreserving_piFinSuccAbove` and using `AbsolutelyContinuous.prod`. -/
lemma MeasureTheory.Measure.AbsolutelyContinuous.pi_fin {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)]
    {μ ν : ∀ i, MeasureTheory.Measure (α i)}
    [∀ i, MeasureTheory.SigmaFinite (μ i)] [∀ i, MeasureTheory.SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) :
    MeasureTheory.Measure.pi μ ≪ MeasureTheory.Measure.pi ν := by
  induction n with
  | zero =>
    -- For Fin 0, both pi measures are Dirac at the unique point, hence equal
    have : μ = ν := by ext i; exact (Fin.elim0 i)
    rw [this]
  | succ n ih =>
    -- Use piFinSuccAbove to decompose: pi μ ≃ (μ 0).prod (pi (μ ∘ Fin.succ))
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hμ := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    have hν := MeasureTheory.measurePreserving_piFinSuccAbove ν 0
    have h0 : μ 0 ≪ ν 0 := h 0
    have h_rest : ∀ j, μ (Fin.succAbove 0 j) ≪ ν (Fin.succAbove 0 j) := fun j => h _
    have ih_applied := ih h_rest
    have h_prod : (μ 0).prod (MeasureTheory.Measure.pi fun j => μ (Fin.succAbove 0 j)) ≪
                  (ν 0).prod (MeasureTheory.Measure.pi fun j => ν (Fin.succAbove 0 j)) :=
      MeasureTheory.Measure.AbsolutelyContinuous.prod h0 ih_applied
    have hμ_eq : MeasureTheory.Measure.pi μ =
        ((μ 0).prod (MeasureTheory.Measure.pi fun j => μ (Fin.succAbove 0 j))).map e.symm := by
      rw [← hμ.map_eq, MeasureTheory.Measure.map_map e.symm.measurable e.measurable]
      simp only [MeasurableEquiv.symm_comp_self, MeasureTheory.Measure.map_id]
    have hν_eq : MeasureTheory.Measure.pi ν =
        ((ν 0).prod (MeasureTheory.Measure.pi fun j => ν (Fin.succAbove 0 j))).map e.symm := by
      rw [← hν.map_eq, MeasureTheory.Measure.map_map e.symm.measurable e.measurable]
      simp only [MeasurableEquiv.symm_comp_self, MeasureTheory.Measure.map_id]
    rw [hμ_eq, hν_eq]
    exact h_prod.map e.symm.measurable

/-- For `t > 0`, if `f = g` almost everywhere under the Gaussian measure, then
`P_t f = P_t g` everywhere.

For fixed `x`, `P_t f(x)` integrates `f` against the law of `e^{-t}x + √(1-e^{-2t}) Z`, a product
of nondegenerate one-dimensional Gaussians, which is absolutely continuous with respect to the
standard Gaussian (`AbsolutelyContinuous.pi_fin`). -/
lemma ornsteinUhlenbeck'_ae_eq_of_ae_eq (f g : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (h_ae : ∀ᵐ x ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)),
        f x = g x) :
    ∀ x, ornsteinUhlenbeck' n t f x = ornsteinUhlenbeck' n t g x := by
  intro x
  simp only [ornsteinUhlenbeck', gaussianNoiseOp]
  apply MeasureTheory.integral_congr_ae
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let ρ := Real.exp (-t)
  let σ := Real.sqrt (1 - Real.exp (-t)^2)
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun z => fun i => ρ * x i + σ * z i

  have hσ_pos : 0 < σ := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have h1 : Real.exp (-t)^2 < 1 := by
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -t < 0)
      calc Real.exp (-t)^2 < 1^2 := sq_lt_sq' (by linarith [Real.exp_pos (-t)]) this
        _ = 1 := one_pow 2
    linarith

  have hT_meas : Measurable T := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_const.mul measurable_const).add
      (measurable_const.mul (measurable_pi_apply i))

  -- γn.map T ≪ γn, factor by factor: each factor N(ρ xᵢ, σ²) ≪ volume ≪ N(0, 1).
  have hT_ac : γn.map T ≪ γn := by

    let T_i : Fin n → (ℝ → ℝ) := fun i => fun z_i => ρ * x i + σ * z_i

    have hT_i_ae : ∀ i, AEMeasurable (T_i i) (ProbabilityTheory.gaussianReal 0 1) := by
      intro i
      exact ((measurable_const.mul measurable_const).add
        (measurable_const.mul measurable_id)).aemeasurable

    let hσ_sq_nnreal : NNReal := Real.toNNReal (σ^2)
    have hσ_sq_eq : (hσ_sq_nnreal : ℝ) = σ^2 := Real.coe_toNNReal _ (sq_nonneg σ)
    have hσ_sq_ne : hσ_sq_nnreal ≠ 0 := by
      intro h
      simp only [hσ_sq_nnreal] at h
      rw [Real.toNNReal_eq_zero] at h
      have : σ^2 ≤ 0 := h
      have hpos : 0 < σ^2 := sq_pos_of_pos hσ_pos
      linarith

    -- The mapped Gaussian is another Gaussian
    have h_map_eq : ∀ i, (ProbabilityTheory.gaussianReal 0 1).map (T_i i) =
        ProbabilityTheory.gaussianReal (ρ * x i) hσ_sq_nnreal := by
      intro i
      simp only [T_i]
      have h_eq : (fun z_i => ρ * x i + σ * z_i) = (fun z => ρ * x i + z) ∘ (fun z => σ * z) := by
        ext z; simp only [Function.comp_apply]
      rw [h_eq]
      rw [← MeasureTheory.Measure.map_map (by fun_prop : Measurable (fun z => ρ * x i + z))
          (by fun_prop : Measurable (fun z => σ * z))]
      rw [ProbabilityTheory.gaussianReal_map_const_mul σ]
      rw [ProbabilityTheory.gaussianReal_map_const_add (ρ * x i)]
      simp only [mul_zero, zero_add]
      congr 1
      ext
      simp only [NNReal.coe_mk, mul_one]
      rw [← hσ_sq_eq]

    have h_ac_component : ∀ i, (ProbabilityTheory.gaussianReal 0 1).map (T_i i) ≪
        ProbabilityTheory.gaussianReal 0 1 := by
      intro i
      rw [h_map_eq i]
      -- gaussianReal (ρ * x i) σ² ≪ volume ≪ gaussianReal 0 1
      exact (ProbabilityTheory.gaussianReal_absolutelyContinuous (ρ * x i) hσ_sq_ne).trans
        (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero)

    have h_T_eq : T = fun z i => T_i i (z i) := by ext z i; simp [T, T_i]
    rw [h_T_eq]
    rw [MeasureTheory.Measure.pi_map_pi hT_i_ae]
    exact MeasureTheory.Measure.AbsolutelyContinuous.pi_fin h_ac_component

  -- If g₁ =ᵐ[ν] g₂ and μ.map f ≪ ν, then g₁ ∘ f =ᵐ[μ] g₂ ∘ f
  exact MeasureTheory.ae_eq_comp' hT_meas.aemeasurable h_ae hT_ac

/-- For the shifted halfspace `B' = {⟨a,x⟩ ≥ e^{-t}b}` with `a ≠ 0`, the indicator of `B'ᶜ`
equals `1 - shiftedHalfspaceIndicator a b t` almost everywhere: they differ only on the
boundary hyperplane. -/
lemma gaussianIndicator_compl_eq_one_sub_shifted_ae (a : Fin n → ℝ) (b : ℝ) (t : ℝ) (ha : a ≠ 0) :
    let B' : Set (Fin n → ℝ) := {x | ∑ i, a i * x i ≥ Real.exp (-t) * b}
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∀ᵐ x ∂γn, gaussianIndicator B'ᶜ x = 1 - shiftedHalfspaceIndicator a b t x := by
  intro B' γn
  -- The two functions differ only on the hyperplane {⟨a,x⟩ = e^{-t}b}
  have h_null := gaussianMeasure_hyperplane_eq_zero a (Real.exp (-t) * b) ha
  rw [MeasureTheory.ae_iff]
  apply MeasureTheory.measure_mono_null
    (t := {x | (∑ i, a i * x i : ℝ) = Real.exp (-t) * b})
  · -- the difference set lies in the hyperplane
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_contra h_not_boundary
    have h_ne : (∑ i, a i * x i : ℝ) ≠ Real.exp (-t) * b := h_not_boundary
    rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
    · -- ⟨a,x⟩ < e^{-t}b: both functions are 1
      have hB'c : x ∈ B'ᶜ := by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B']; exact h_lt
      have h1 : gaussianIndicator B'ᶜ x = 1 := by simp [gaussianIndicator, setIndicator', hB'c]
      have h2 : shiftedHalfspaceIndicator a b t x = 0 := by
        simp only [shiftedHalfspaceIndicator]
        have : ¬(∑ i, a i * x i ≥ Real.exp (-t) * b) := not_le.mpr h_lt
        simp [this]
      rw [h1, h2, sub_zero] at hx
      exact hx rfl
    · -- ⟨a,x⟩ > e^{-t}b: both functions are 0
      have hB' : x ∈ B' := by simp only [Set.mem_ofPred_eq, B']; linarith
      have hB'c : x ∉ B'ᶜ := Set.notMem_compl_iff.mpr hB'
      have h1 : gaussianIndicator B'ᶜ x = 0 := by simp [gaussianIndicator, setIndicator', hB'c]
      have h2 : shiftedHalfspaceIndicator a b t x = 1 := by
        simp only [shiftedHalfspaceIndicator]
        have : ∑ i, a i * x i ≥ Real.exp (-t) * b := le_of_lt h_gt
        simp [this]
      rw [h1, h2, sub_self] at hx
      exact hx rfl
  · exact h_null

/-- `a² + b² ≥ (a + b)² / 2`. -/
lemma sum_sq_ge_half_sum_sq (a b : ℝ) : a^2 + b^2 ≥ (a + b)^2 / 2 := by
  have h : (a - b)^2 ≥ 0 := sq_nonneg _
  nlinarith

/-- `|1_S(x)| ≤ 1`. -/
lemma abs_gaussianIndicator_le_one (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    |gaussianIndicator S x| ≤ 1 := by
  simp only [gaussianIndicator, setIndicator']
  split_ifs <;> simp

/-- The indicator `gaussianIndicator S` of a measurable set is measurable. -/
lemma measurable_gaussianIndicator (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    Measurable (gaussianIndicator S) := by
  simp only [gaussianIndicator]
  exact measurable_const.indicator hS

/-- `P_t 1_S` is integrable under the Gaussian measure, for measurable `S`. -/
lemma ornsteinUhlenbeck'_gaussianIndicator_integrable
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (t : ℝ) :
    MeasureTheory.Integrable (ornsteinUhlenbeck' n t (gaussianIndicator S))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure γn := inferInstance
  have : MeasureTheory.IsFiniteMeasure γn := inferInstance
  have hOU_meas : Measurable (ornsteinUhlenbeck' n t (gaussianIndicator S)) := by
    change Measurable (gaussianNoiseOp n (Real.exp (-t)) (gaussianIndicator S))
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (gaussianIndicator S)
      (measurable_gaussianIndicator S hS)).measurable
  -- O-U of indicators stays in `[0,1]`.
  have hOU_range := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) S t
  have hOU_bdd : MeasureTheory.MemLp (ornsteinUhlenbeck' n t (gaussianIndicator S)) ⊤ γn := by
    apply MeasureTheory.memLp_top_of_bound hOU_meas.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro x
    simp only [norm_eq_abs]
    rcases hOU_range x with ⟨hx0, hx1⟩
    rw [abs_le]
    constructor <;> linarith
  exact hOU_bdd.integrable le_top

/-- The indicator `1_S` of a measurable set `S ⊆ ℝⁿ` is integrable under the standard Gaussian
measure, being bounded and measurable on a probability space. -/
lemma gaussianIndicator_integrable (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    MeasureTheory.Integrable (gaussianIndicator S)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure γn := inferInstance
  have : MeasureTheory.IsFiniteMeasure γn := inferInstance
  apply MeasureTheory.Integrable.of_bound (C := 1)
  · -- measurability
    have h_eq : gaussianIndicator S = Set.indicator S (fun _ => (1 : ℝ)) := by
      ext x; simp only [gaussianIndicator, setIndicator', Set.indicator]
    rw [h_eq]
    exact (stronglyMeasurable_const.indicator hS).aestronglyMeasurable
  · -- `|1_S x| ≤ 1`
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_gaussianIndicator_le_one S x

/-- `|a - b| = a + b - 2 min(a, b)` for all reals `a`, `b`. -/
lemma abs_sub_eq_add_sub_two_min {a b : ℝ} :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with hab | hba
  · simp [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
    ring
  · simp [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
    ring

/-- For integrable `f`, `g`: `l1Dist f g = E[f] + E[g] - 2 E[min(f, g)]`, from the
pointwise identity `|f - g| = f + g - 2 min(f, g)` and linearity of expectation. -/
lemma l1Dist_eq_sum_minus_two_min_of_nonneg
    (f g : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int : MeasureTheory.Integrable g
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    l1Dist f g = gaussianMean n f + gaussianMean n g -
      2 * gaussianMean n (fun x => min (f x) (g x)) := by
  simp only [l1Dist, gaussianL1Distance', gaussianMean]
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_pointwise : ∀ x, |f x - g x| = f x + g x - 2 * min (f x) (g x) := fun x =>
    abs_sub_eq_add_sub_two_min
  conv_lhs => arg 2; ext x; rw [h_pointwise x]
  have hmin_int : MeasureTheory.Integrable (fun x => min (f x) (g x)) γn := by
    have h := MeasureTheory.Integrable.inf hf_int hg_int
    change MeasureTheory.Integrable (f ⊓ g) γn
    exact h
  have hint_sum : MeasureTheory.Integrable (fun x => f x + g x) γn := hf_int.add hg_int
  have hint_min2 : MeasureTheory.Integrable (fun x => 2 * min (f x) (g x)) γn :=
    hmin_int.const_mul 2
  rw [MeasureTheory.integral_sub hint_sum hint_min2]
  rw [MeasureTheory.integral_add hf_int hg_int]
  rw [MeasureTheory.integral_const_mul]

/-- `(P_t 1_S) · 1_T` is integrable under the Gaussian measure, for measurable `S`, `T`: it is
bounded by `1` and measurable. -/
lemma ornsteinUhlenbeck'_indicator_mul_indicator_integrable
    (S T : Set (Fin n → ℝ)) (hS : MeasurableSet S) (hT : MeasurableSet T) (t : ℝ) :
    MeasureTheory.Integrable
      (fun x => ornsteinUhlenbeck' n t (gaussianIndicator S) x * gaussianIndicator T x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure γn := inferInstance
  have hOU_bdd : ∀ x, |ornsteinUhlenbeck' n t (gaussianIndicator S) x| ≤ 1 := by
    intro x
    exact abs_ornsteinUhlenbeck'_gaussianIndicator_le_one (n := n) S t x
  have hInd_bdd : ∀ x, |gaussianIndicator T x| ≤ 1 := abs_gaussianIndicator_le_one T
  have hProd_bdd : ∀ x, |ornsteinUhlenbeck' n t (gaussianIndicator S) x * gaussianIndicator T x| ≤ 1 := by
    intro x
    calc |ornsteinUhlenbeck' n t (gaussianIndicator S) x * gaussianIndicator T x|
        = |ornsteinUhlenbeck' n t (gaussianIndicator S) x| * |gaussianIndicator T x| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hOU_bdd x) (hInd_bdd x) (abs_nonneg _) (by linarith)
      _ = 1 := mul_one 1
  have hOU_meas : Measurable (ornsteinUhlenbeck' n t (gaussianIndicator S)) := by
    change Measurable (gaussianNoiseOp n (Real.exp (-t)) (gaussianIndicator S))
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (gaussianIndicator S)
      (measurable_gaussianIndicator S hS)).measurable
  have hInd_meas : Measurable (gaussianIndicator T) := measurable_gaussianIndicator T hT
  have hProd_meas : Measurable (fun x => ornsteinUhlenbeck' n t (gaussianIndicator S) x * gaussianIndicator T x) :=
    hOU_meas.mul hInd_meas
  apply MeasureTheory.Integrable.of_bound (C := 1)
  · exact hProd_meas.aestronglyMeasurable
  · filter_upwards with x; rw [Real.norm_eq_abs]; exact hProd_bdd x

/-- Integrated cross-flow bound: for measurable `T` and integrable measurable `f`, `g`,
`E[min(f, g)] ≤ E[1_T · f] + E[1_{Tᶜ} · g]`. -/
lemma gaussianMean_min_le_crossflow
    (f g : (Fin n → ℝ) → ℝ)
    (T : Set (Fin n → ℝ))
    (hT : MeasurableSet T)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : MeasureTheory.Integrable f
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int : MeasureTheory.Integrable g
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    gaussianMean n (fun x => min (f x) (g x)) ≤
    gaussianMean n (fun x => gaussianIndicator T x * f x) +
    gaussianMean n (fun x => gaussianIndicator Tᶜ x * g x) := by
  -- Pointwise: min(f, g) ≤ 1_T · f + 1_{Tᶜ} · g
  have h_pointwise : ∀ x, min (f x) (g x) ≤ gaussianIndicator T x * f x + gaussianIndicator Tᶜ x * g x := by
    intro x
    simp only [gaussianIndicator, setIndicator', Set.mem_compl_iff]
    by_cases hx : x ∈ T
    · simp only [hx, ↓reduceIte, not_true_eq_false, one_mul, zero_mul, add_zero]
      exact min_le_left _ _
    · simp only [hx, ↓reduceIte, not_false_eq_true, zero_mul, one_mul, zero_add]
      exact min_le_right _ _
  simp only [gaussianMean]
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hmin_int : MeasureTheory.Integrable (fun x => min (f x) (g x)) γn := by
    have h := MeasureTheory.Integrable.inf hf_int hg_int
    change MeasureTheory.Integrable (f ⊓ g) γn
    exact h
  have hTf_int : MeasureTheory.Integrable (fun x => gaussianIndicator T x * f x) γn := by
    have hInd_meas : Measurable (gaussianIndicator T) := measurable_gaussianIndicator T hT
    have hProd_meas : Measurable (fun x => gaussianIndicator T x * f x) := hInd_meas.mul hf_meas
    apply MeasureTheory.Integrable.mono hf_int hProd_meas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hbdd := abs_gaussianIndicator_le_one T x
    calc |gaussianIndicator T x| * |f x| ≤ 1 * |f x| := by nlinarith [abs_nonneg (f x)]
      _ = |f x| := one_mul _
  have hTcg_int : MeasureTheory.Integrable (fun x => gaussianIndicator Tᶜ x * g x) γn := by
    have hInd_meas : Measurable (gaussianIndicator Tᶜ) := measurable_gaussianIndicator Tᶜ hT.compl
    have hProd_meas : Measurable (fun x => gaussianIndicator Tᶜ x * g x) := hInd_meas.mul hg_meas
    apply MeasureTheory.Integrable.mono hg_int hProd_meas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hbdd := abs_gaussianIndicator_le_one Tᶜ x
    calc |gaussianIndicator Tᶜ x| * |g x| ≤ 1 * |g x| := by nlinarith [abs_nonneg (g x)]
      _ = |g x| := one_mul _
  have h_sum_int : MeasureTheory.Integrable
      (fun x => gaussianIndicator T x * f x + gaussianIndicator Tᶜ x * g x) γn :=
    hTf_int.add hTcg_int
  have hae : ∀ᵐ x ∂γn, min (f x) (g x) ≤ gaussianIndicator T x * f x + gaussianIndicator Tᶜ x * g x :=
    Filter.Eventually.of_forall h_pointwise
  have := MeasureTheory.integral_mono_ae hmin_int h_sum_int hae
  calc ∫ x, min (f x) (g x) ∂γn
      ≤ ∫ x, (gaussianIndicator T x * f x + gaussianIndicator Tᶜ x * g x) ∂γn := this
    _ = ∫ x, gaussianIndicator T x * f x ∂γn + ∫ x, gaussianIndicator Tᶜ x * g x ∂γn :=
        MeasureTheory.integral_add hTf_int hTcg_int

/-- If `a ≤ max(p, q)` and `b ≤ max(r, s)`, then `a + b ≤ max(p, q) + max(r, s)`. -/
lemma add_le_max_add_max {a b p q r s : ℝ}
    (ha : a ≤ max p q) (hb : b ≤ max r s) :
    a + b ≤ max p q + max r s :=
  add_le_add ha hb

/-- `(3/8)E ≤ (1/2)E` for `E ≥ 0`. -/
lemma three_eighths_le_half (E : ℝ) (hE : 0 ≤ E) : (3/8) * E ≤ (1/2) * E := by
  linarith

/-- `(1/2)E - c*E²/D ≤ (1/2)E` for `c > 0` and `D > 0`. -/
lemma deficit_term_le_half {E c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    (1/2) * E - c * E^2 / D ≤ (1/2) * E := by
  have h : 0 ≤ c * E^2 / D := by positivity
  linarith

/-- `max((1/2)E - c*E²/D, (3/8)E) ≤ (1/2)E` for `E ≥ 0`, `c > 0`, `D > 0`. -/
lemma max_mass_le_half {E c D : ℝ} (hE : 0 ≤ E) (hc : 0 < c) (hD : 0 < D) :
    max ((1/2) * E - c * E^2 / D) ((3/8) * E) ≤ (1/2) * E := by
  apply max_le
  · exact deficit_term_le_half hc hD
  · exact three_eighths_le_half E hE

/-- `c * a² ≤ c₁ * a²` when `c ≤ c₁`. -/
lemma mul_sq_mono_of_le {a c c₁ : ℝ} (hc : c ≤ c₁) : c * a^2 ≤ c₁ * a^2 := by
  nlinarith [sq_nonneg a]

/-- `c*(a² + b²) ≤ c₁*a² + c₂*b²` when `c ≤ c₁` and `c ≤ c₂`. -/
lemma min_mul_sum_sq_le {a b c c₁ c₂ : ℝ} (hc1 : c ≤ c₁) (hc2 : c ≤ c₂) :
    c * (a^2 + b^2) ≤ c₁ * a^2 + c₂ * b^2 := by
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- `a / D ≤ b / D` when `a ≤ b` and `D > 0`. -/
lemma div_le_div_of_le_of_pos {a b D : ℝ} (hab : a ≤ b) (hD : 0 < D) :
    a / D ≤ b / D :=
  div_le_div_of_nonneg_right hab (le_of_lt hD)

/-- `S - b/D ≤ S - a/D` when `a/D ≤ b/D`. -/
lemma sub_le_sub_of_div_le {S a b D : ℝ} (hab : a / D ≤ b / D) :
    S - b / D ≤ S - a / D := by
  linarith

/-- Adding two deficit-regime mass transport bounds: for `D > 0` and `c = min(c₁, c₂)`,
`((1/2)E_f - c₁E_f²/D) + ((1/2)E_g - c₂E_g²/D) ≤ (1/2)(E_f + E_g) - c(E_f² + E_g²)/D`. -/
lemma mass_transport_sum_bound_deficit {E_f E_g c₁ c₂ D : ℝ}
    (hD_pos : 0 < D) :
    let S := E_f + E_g
    let c := min c₁ c₂
    ((1/2) * E_f - c₁ * E_f^2 / D) + ((1/2) * E_g - c₂ * E_g^2 / D) ≤
    (1/2) * S - c * (E_f^2 + E_g^2) / D := by
  intro S c
  have hc1 : c ≤ c₁ := min_le_left _ _
  have hc2 : c ≤ c₂ := min_le_right _ _
  have h_ineq : c * (E_f^2 + E_g^2) ≤ c₁ * E_f^2 + c₂ * E_g^2 := min_mul_sum_sq_le hc1 hc2
  have h_div : c * (E_f^2 + E_g^2) / D ≤ (c₁ * E_f^2 + c₂ * E_g^2) / D :=
    div_le_div_of_le_of_pos h_ineq hD_pos
  have h_expand : (c₁ * E_f^2 + c₂ * E_g^2) / D = c₁ * E_f^2 / D + c₂ * E_g^2 / D := by ring
  linarith [h_expand]

/-- Adding two linear-regime mass transport bounds: if both maxima are attained by the
`(3/8)E` terms, their sum is at most `max((1/2)S - c(E_f² + E_g²)/D, (3/8)S)` with `S = E_f + E_g`
and `c = min(c₁, c₂)`. -/
lemma mass_transport_sum_bound_linear {E_f E_g c₁ c₂ D : ℝ}
    (h1_linear : (1/2) * E_f - c₁ * E_f^2 / D ≤ (3/8) * E_f)
    (h2_linear : (1/2) * E_g - c₂ * E_g^2 / D ≤ (3/8) * E_g) :
    let S := E_f + E_g
    let c := min c₁ c₂
    max ((1/2) * E_f - c₁ * E_f^2 / D) ((3/8) * E_f) +
    max ((1/2) * E_g - c₂ * E_g^2 / D) ((3/8) * E_g) ≤
    max ((1/2) * S - c * (E_f^2 + E_g^2) / D) ((3/8) * S) := by
  intro S c
  rw [max_eq_right h1_linear, max_eq_right h2_linear]
  have heq : (3/8) * E_f + (3/8) * E_g = (3/8) * S := by ring
  rw [heq]
  exact le_max_right _ _

/-- For `E_f ≥ 0`, `D > 0` and `c = min(c₁, c₂)`:
`(3/8)E_f + ((1/2)E_g - c₂E_g²/D) ≤ (1/2)(E_f + E_g) - cE_g²/D`. The difference of the two sides
is `(1/8)E_f + (c₂ - c)E_g²/D ≥ 0`. -/
lemma mass_transport_mixed_linear_deficit_direct {E_f E_g c₁ c₂ D : ℝ}
    (hEf_nonneg : 0 ≤ E_f)
    (hD_pos : 0 < D) :
    let S := E_f + E_g
    let c := min c₁ c₂
    let sum := (3/8) * E_f + ((1/2) * E_g - c₂ * E_g^2 / D)
    sum ≤ (1/2) * S - c * E_g^2 / D := by
  intro S c sum
  have hc_le_c₂ : c ≤ c₂ := min_le_right _ _
  have h_diff : (1/2) * S - c * E_g^2 / D - sum = (1/8) * E_f + (c₂ - c) * E_g^2 / D := by ring
  have h_nonneg : 0 ≤ (1/8) * E_f + (c₂ - c) * E_g^2 / D := by
    have h1 : 0 ≤ (1/8) * E_f := by linarith
    have h2 : 0 ≤ c₂ - c := by have := min_le_right c₁ c₂; linarith
    have h3 : 0 ≤ E_g^2 := sq_nonneg E_g
    have h4 : 0 ≤ (c₂ - c) * E_g^2 / D := by positivity
    linarith
  linarith

/-- For `c > 0` and `D > 0`, `(1/2)S - c(E_f² + E_g²)/D ≤ (1/2)S - cE_g²/D`. -/
lemma deficit_term_mono_sq {S E_f E_g c D : ℝ}
    (hc_pos : 0 < c) (hD_pos : 0 < D) :
    (1/2) * S - c * (E_f^2 + E_g^2) / D ≤ (1/2) * S - c * E_g^2 / D := by
  have h1 : c * E_f^2 ≥ 0 := by nlinarith [sq_nonneg E_f]
  have h2 : c * E_f^2 / D ≥ 0 := div_nonneg h1 (le_of_lt hD_pos)
  have h3 : c * (E_f^2 + E_g^2) / D = c * E_f^2 / D + c * E_g^2 / D := by ring
  linarith

/-- For `E_f ≥ 0`: `(3/8)E_f + ((1/2)E_g - c₂E_g²/D) ≤ (1/2)(E_f + E_g) - c₂E_g²/D`, the
difference of the two sides being `(1/8)E_f`. This handles the mixed case of adding mass
transport bounds (`f` in the linear regime, `g` in the deficit regime).

In that case the max form `sum ≤ max(deficit, (3/8)S)` can fail: with `c₁ = 1`, `c₂ = 2`,
`D = 1`, `E_f = 0.3`, `E_g = 0.05`, `f` is in the linear regime (`0.06 ≤ 0.1125`) and `g` in the
deficit regime (`0.01875 < 0.02`), but `sum = 0.1325 > 0.13125 = max(deficit, (3/8)S)`. -/
lemma mass_transport_sum_bound_mixed_linear_deficit {E_f E_g c₂ D : ℝ}
    (hEf_nonneg : 0 ≤ E_f) :
    let S := E_f + E_g
    (3/8) * E_f + ((1/2) * E_g - c₂ * E_g^2 / D) ≤ (1/2) * S - c₂ * E_g^2 / D := by
  intro S
  have h_diff : (1/2) * S - c₂ * E_g^2 / D - ((3/8) * E_f + ((1/2) * E_g - c₂ * E_g^2 / D)) =
                (1/8) * E_f := by ring
  have h_nonneg : 0 ≤ (1/8) * E_f := by linarith
  linarith

  end Gaussian
