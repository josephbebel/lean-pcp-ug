import Gaussian.Borell.Common
import Gaussian.RobustBorell.Poincare.ToSmoothedHalfspace
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Halfspace
import Gaussian.OU.Indicator
import Gaussian.RobustBorell.TimeReversal.Synchronize
import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# Slope normalization and time shift

Identifying an affine CDF with a smoothed halfspace,

`x ↦ Φ(⟨g,x⟩ + m) = P_t 1_B`,

requires the slope `g := E[∇v]` of `v := v_t t f` to satisfy `‖g‖₂ = k_t(t)` at the same time `t`
(see `Gaussian.RobustBorell.Poincare.ToSmoothedHalfspace`). In Mossel–Neeman, *Robust optimality
of Gaussian noise stability*, this matching is obtained approximately and then synchronized using
the norm/noise sensitivity estimate (Lemma 5.4 there, in Section 5.1).

This file contains the geometric part:

1. Any nonzero vector `g` can be written as `g = k_t(t') * a` with `∑ a_i^2 = 1` for an auxiliary
   time `t' = timeOfSlope ‖g‖₂ > 0` (explicit inversion of `k_t`).
2. Hence `Φ(⟨g,x⟩+m)` is `P_{t'} 1_B` for some halfspace `B`.
3. The `L²` triangle inequality for `[0,1]`-valued functions
   (`gaussianL2Distance'_triangle_of_range01`) then compares approximations at different times.

This file does not bound `|t' - t|`; see `Gaussian.RobustBorell.Slope.TimeShiftBound`.
-/

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-!
## Inverting `k_t`

For `t>0`, `k_t t = 1 / √(exp(2t) - 1)`. Solving for `t` gives the explicit inverse

`t = (1/2) * log (1 + 1/L^2)`  for any slope `L > 0`.
-/

/-- The time `t = (1/2) log(1 + 1/L²)` at which `k_t t = L`, for a slope `L > 0`. -/
def timeOfSlope (L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + 1 / (L ^ 2))

lemma timeOfSlope_pos {L : ℝ} (hL : 0 < L) : 0 < timeOfSlope L := by
  -- `1 + 1/L^2 > 1`, so its log is positive.
  unfold timeOfSlope
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have h_inv_pos : 0 < 1 / L ^ 2 := by positivity
  have h_gt_one : 1 < 1 + 1 / L ^ 2 := by linarith
  have h_log_pos : 0 < Real.log (1 + 1 / L ^ 2) := Real.log_pos h_gt_one
  linarith

lemma k_t_timeOfSlope {L : ℝ} (hL : 0 < L) :
    k_t (timeOfSlope L) = L := by
  have ht_pos : 0 < timeOfSlope L := timeOfSlope_pos hL
  -- For `t > 0`, `k_t t = 1 / √(exp(2t)-1)`.
  unfold k_t k_t'
  simp only [not_le.mpr ht_pos, ↓reduceIte]
  -- `exp (2 * timeOfSlope L) = 1 + 1/L^2`.
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have hL2_ne : L ^ 2 ≠ 0 := ne_of_gt hL2_pos
  have h_arg_pos : 0 < 1 + 1 / L ^ 2 := by linarith [one_div_pos.2 hL2_pos]
  have h_exp : Real.exp (2 * timeOfSlope L) = 1 + 1 / L ^ 2 := by
    unfold timeOfSlope
    have h_simp : 2 * (1 / 2 * Real.log (1 + 1 / L ^ 2)) = Real.log (1 + 1 / L ^ 2) := by ring
    rw [h_simp]
    exact Real.exp_log h_arg_pos
  -- Hence `exp(2t)-1 = 1/L^2` and `1/√(1/L^2) = L`.
  have h_diff : Real.exp (2 * timeOfSlope L) - 1 = 1 / L ^ 2 := by linarith [h_exp]
  rw [h_diff]
  have h_sqrt : Real.sqrt (1 / L ^ 2) = 1 / L := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq (le_of_lt hL), one_div]
  rw [h_sqrt, one_div_one_div]

/-!
## Normalizing a slope vector

Given a nonzero vector `g : Fin n → ℝ`, we set
`L := √(∑ i, (g i)^2) > 0` and `a := g / L`, so `∑ i, (a i)^2 = 1`.

Together with `t' := timeOfSlope L` and `k_t t' = L`, this yields
`g = k_t t' • a`, which is the normalization needed to identify an affine CDF as a smoothed
halfspace at time `t'`.
-/

/-- The Euclidean norm `√(∑ i, g_i²)` of a slope vector. -/
def slopeNorm (g : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (g i) ^ 2)

/-- The unit vector `g / ‖g‖₂` in the direction of `g` (the zero vector if `g = 0`). -/
def slopeUnit (g : Fin n → ℝ) : Fin n → ℝ :=
  fun i => g i / slopeNorm g

lemma slopeNorm_pos_of_ne_zero (g : Fin n → ℝ) (hg : g ≠ 0) : 0 < slopeNorm g := by
  -- `∑ i (g i)^2 > 0` from `hg`, hence its sqrt is positive.
  have hsum_pos : 0 < ∑ i : Fin n, (g i) ^ 2 := by
    simpa [pow_two] using (sum_sq_pos_of_ne_zero (n := n) g hg)
  simpa [slopeNorm] using Real.sqrt_pos.2 hsum_pos

lemma slopeUnit_sum_sq (g : Fin n → ℝ) (hg : g ≠ 0) :
    ∑ i : Fin n, (slopeUnit g i) ^ 2 = 1 := by
  -- Standard normalization computation: `∑ (g_i/L)^2 = (∑ g_i^2)/L^2 = 1`.
  have hL_pos : 0 < slopeNorm (n := n) g := slopeNorm_pos_of_ne_zero (n := n) g hg
  have hL_ne : slopeNorm (n := n) g ≠ 0 := ne_of_gt hL_pos
  have hL2_ne : (slopeNorm (n := n) g) ^ 2 ≠ 0 := pow_ne_zero 2 hL_ne
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (g i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (g i))
  have hL_sq : (slopeNorm (n := n) g) ^ 2 = ∑ i : Fin n, (g i) ^ 2 := by
    unfold slopeNorm
    exact Real.sq_sqrt hsum_nonneg
  calc
    ∑ i : Fin n, (slopeUnit g i) ^ 2
        = ∑ i : Fin n, (g i / slopeNorm (n := n) g) ^ 2 := by simp [slopeUnit]
    _ = ∑ i : Fin n, (g i) ^ 2 / (slopeNorm (n := n) g) ^ 2 := by simp [div_pow]
    _ = (∑ i : Fin n, (g i) ^ 2) / (slopeNorm (n := n) g) ^ 2 := by
        rw [Finset.sum_div]
    _ = 1 := by
        have hsum_ne : ∑ i : Fin n, (g i) ^ 2 ≠ 0 := hL_sq ▸ hL2_ne
        rw [hL_sq, div_self hsum_ne]

lemma slope_decomp_of_ne_zero (g : Fin n → ℝ) (hg : g ≠ 0) :
    ∃ t' : ℝ, 0 < t' ∧
      ∃ a : Fin n → ℝ, (∑ i : Fin n, (a i) ^ 2 = 1) ∧
        (∀ i : Fin n, g i = k_t t' * a i) := by
  classical
  let L : ℝ := slopeNorm g
  have hL : 0 < L := slopeNorm_pos_of_ne_zero (n := n) g hg
  refine ⟨timeOfSlope L, timeOfSlope_pos hL, slopeUnit g, ?_, ?_⟩
  · simpa [slopeUnit] using slopeUnit_sum_sq (n := n) g hg
  · intro i
    -- `g_i = (k_t t') * (g_i / L)` because `k_t t' = L`.
    have hk : k_t (timeOfSlope L) = L := k_t_timeOfSlope hL
    have hL_ne : L ≠ 0 := ne_of_gt hL
    simp only [slopeUnit, hk]
    rw [mul_comm, div_mul_cancel₀ _ hL_ne]

/-- `gaussianL2Distance' n f g` is the real `L²(γₙ)` norm `(eLpNorm (f - g) 2 γₙ).toReal`, when
`f - g ∈ L²`. This lets Minkowski's inequality for `eLpNorm` be applied. -/
lemma gaussianL2Distance'_eq_toReal_eLpNorm_sub (n : ℕ)
    (f g : (Fin n → ℝ) → ℝ)
    (hfg : MeasureTheory.MemLp (fun x => f x - g x) 2 (gaussianPi n)) :
    gaussianL2Distance' n f g =
      (MeasureTheory.eLpNorm (fun x => f x - g x) 2 (gaussianPi n)).toReal := by
  classical
  -- Work with the concrete product Gaussian measure used in both definitions.
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hfgμ : MeasureTheory.MemLp (fun x => f x - g x) 2 μ := by
    change MeasureTheory.MemLp (fun x => f x - g x) 2 (gaussianPi n)
    exact hfg
  have h_elpnorm :
      MeasureTheory.eLpNorm (fun x => f x - g x) (2 : ENNReal) μ =
        ENNReal.ofReal
          ((∫ x, ‖f x - g x‖ ^ ((2 : ENNReal).toReal) ∂μ) ^ ((2 : ENNReal).toReal)⁻¹) := by
    simpa using
      (MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm (μ := μ)
        (f := fun x => f x - g x) (p := (2 : ENNReal)) (hp1 := by norm_num) (hp2 := by norm_num)
        hfgμ)
  have h_int_nonneg :
      0 ≤ (∫ x, ‖f x - g x‖ ^ ((2 : ENNReal).toReal) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro x
    exact Real.rpow_nonneg (norm_nonneg _) _
  have h_arg_nonneg :
      0 ≤ ((∫ x, ‖f x - g x‖ ^ ((2 : ENNReal).toReal) ∂μ) ^ ((2 : ENNReal).toReal)⁻¹) :=
    Real.rpow_nonneg h_int_nonneg _
  have h_toReal :
      (MeasureTheory.eLpNorm (fun x => f x - g x) 2 μ).toReal =
        ((∫ x, ‖f x - g x‖ ^ ((2 : ENNReal).toReal) ∂μ) ^ ((2 : ENNReal).toReal)⁻¹) := by
    -- `MemLp` ensures finiteness, so `toReal (ofReal ·)` is definitional.
    rw [h_elpnorm, ENNReal.toReal_ofReal h_arg_nonneg]
  have h_int_eq :
      (∫ x, ‖f x - g x‖ ^ ((2 : ENNReal).toReal) ∂μ) = ∫ x, (f x - g x) ^ 2 ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simp [Real.norm_eq_abs, sq_abs]
  have h_inv : ((2 : ENNReal).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  -- Unfold both sides and use `Real.sqrt_eq_rpow`.
  unfold gaussianL2Distance'
  change Real.sqrt (∫ x : Fin n → ℝ, (f x - g x) ^ 2 ∂μ) =
    (MeasureTheory.eLpNorm (fun x => f x - g x) 2 μ).toReal
  rw [h_toReal, h_int_eq, h_inv]
  simp [μ]
  simp [Real.sqrt_eq_rpow]

/-- Triangle inequality for `gaussianL2Distance'` between integrable `[0,1]`-valued functions. -/
lemma gaussianL2Distance'_triangle_of_range01 (n : ℕ)
    (f g h : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f (gaussianPi n))
    (hg_int : MeasureTheory.Integrable g (gaussianPi n))
    (hh_int : MeasureTheory.Integrable h (gaussianPi n))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    gaussianL2Distance' n f h ≤ gaussianL2Distance' n f g + gaussianL2Distance' n g h := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) := gaussianPi n
  have : MeasureTheory.IsFiniteMeasure γn := by infer_instance

  have hfg_mem : MeasureTheory.MemLp (fun x => f x - g x) 2 γn := by
    refine MeasureTheory.MemLp.of_bound (μ := γn) (hf := hf_int.1.sub hg_int.1) (C := (1 : ℝ)) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have habs : |f x - g x| ≤ 1 :=
      abs_sub_le_one_of_bounds (hf x).1 (hf x).2 (hg x).1 (hg x).2
    simpa [Real.norm_eq_abs] using habs
  have hgh_mem : MeasureTheory.MemLp (fun x => g x - h x) 2 γn := by
    refine MeasureTheory.MemLp.of_bound (μ := γn) (hf := hg_int.1.sub hh_int.1) (C := (1 : ℝ)) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have habs : |g x - h x| ≤ 1 :=
      abs_sub_le_one_of_bounds (hg x).1 (hg x).2 (hh x).1 (hh x).2
    simpa [Real.norm_eq_abs] using habs
  have hfh_mem : MeasureTheory.MemLp (fun x => f x - h x) 2 γn := by
    refine MeasureTheory.MemLp.of_bound (μ := γn) (hf := hf_int.1.sub hh_int.1) (C := (1 : ℝ)) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have habs : |f x - h x| ≤ 1 :=
      abs_sub_le_one_of_bounds (hf x).1 (hf x).2 (hh x).1 (hh x).2
    simpa [Real.norm_eq_abs] using habs

  have hdecomp : (fun x => f x - h x) = fun x => (f x - g x) + (g x - h x) := by
    ext x; ring
  have h_mink :
      MeasureTheory.eLpNorm (fun x => f x - h x) 2 γn ≤
        MeasureTheory.eLpNorm (fun x => f x - g x) 2 γn +
        MeasureTheory.eLpNorm (fun x => g x - h x) 2 γn := by
    have := MeasureTheory.eLpNorm_add_le (μ := γn)
      (f := fun x => f x - g x) (g := fun x => g x - h x)
      (by norm_num : (1 : ENNReal) ≤ (2 : ENNReal))
    rw [hdecomp]
    change
      MeasureTheory.eLpNorm ((fun x => f x - g x) + fun x => g x - h x) 2 γn ≤
        MeasureTheory.eLpNorm (fun x => f x - g x) 2 γn +
        MeasureTheory.eLpNorm (fun x => g x - h x) 2 γn
    exact this

  have hfg_eq := gaussianL2Distance'_eq_toReal_eLpNorm_sub (n := n) f g hfg_mem
  have hgh_eq := gaussianL2Distance'_eq_toReal_eLpNorm_sub (n := n) g h hgh_mem
  have hfh_eq := gaussianL2Distance'_eq_toReal_eLpNorm_sub (n := n) f h hfh_mem

  have h_toReal_mink :
      (MeasureTheory.eLpNorm (fun x => f x - h x) 2 γn).toReal ≤
        (MeasureTheory.eLpNorm (fun x => f x - g x) 2 γn).toReal +
        (MeasureTheory.eLpNorm (fun x => g x - h x) 2 γn).toReal := by
    have hfh_ne : MeasureTheory.eLpNorm (fun x => f x - h x) 2 γn ≠ ⊤ :=
      ne_of_lt hfh_mem.eLpNorm_lt_top
    have hfg_ne : MeasureTheory.eLpNorm (fun x => f x - g x) 2 γn ≠ ⊤ :=
      ne_of_lt hfg_mem.eLpNorm_lt_top
    have hgh_ne : MeasureTheory.eLpNorm (fun x => g x - h x) 2 γn ≠ ⊤ :=
      ne_of_lt hgh_mem.eLpNorm_lt_top
    have hsum_ne :
        MeasureTheory.eLpNorm (fun x => f x - g x) 2 γn +
          MeasureTheory.eLpNorm (fun x => g x - h x) 2 γn ≠ ⊤ := by
      exact ENNReal.add_ne_top.2 ⟨hfg_ne, hgh_ne⟩
    have h_le :
        (MeasureTheory.eLpNorm (fun x => f x - h x) 2 γn).toReal ≤
          (MeasureTheory.eLpNorm (fun x => f x - g x) 2 γn +
            MeasureTheory.eLpNorm (fun x => g x - h x) 2 γn).toReal :=
      (ENNReal.toReal_le_toReal hfh_ne hsum_ne).2 h_mink
    simpa [ENNReal.toReal_add hfg_ne hgh_ne] using h_le

  have h_toReal_mink' :
      (MeasureTheory.eLpNorm (fun x => f x - h x) 2 (gaussianPi n)).toReal ≤
        (MeasureTheory.eLpNorm (fun x => f x - g x) 2 (gaussianPi n)).toReal +
          (MeasureTheory.eLpNorm (fun x => g x - h x) 2 (gaussianPi n)).toReal := by
    simpa [γn] using h_toReal_mink
  simpa [hfh_eq, hfg_eq, hgh_eq] using h_toReal_mink'

/-!
## Use in the time-reversal argument

The lemmas of `Gaussian.RobustBorell.Slope.AffineBridge` and
`Gaussian.RobustBorell.Slope.PoincareBridge` combine these steps:

* obtain that the vector `g := E[∇v]` is nonzero;
* define `t' := timeOfSlope ‖g‖₂`;
* from the Poincaré/CDF-affine bound `‖P_t f - Φ(⟨g,x⟩ + m)‖₂ ≤ ε`, conclude
  `‖P_t f - P_{t'} 1_B‖₂ ≤ ε` for a halfspace `B` (no estimate on `|t' - t|` is needed for this);
* if `|t' - t|` is small, bound `‖P_t 1_B - P_{t'} 1_B‖₂` by `O(|t-t'|)` (the norm/noise
  sensitivity estimate, Lemma 5.4 of the paper) to get an `L²` halfspace approximation at time `t`.
-/


end
end Gaussian.RobustBorell
