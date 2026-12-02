import Invariance.Mossel.CJ.Product.TaylorRemainder
import Invariance.Mossel.SmoothedTruncation.Clamp
import Invariance.Mossel.SmoothedTruncation.ClampC3Bounds
import ForMathlib.Analysis.SmoothTransitionDerivBounds

/-!
# Explicit derivative growth of the smooth clamp

This file proves explicit derivative bounds for `transitionSmoothClamp λ` with `0 < λ < 1`: the
first derivative is bounded by a constant, the second by `C/λ` and the third by `C/λ²`, where `C`
depends only on the derivative bounds `M₀, …, M₃` of `Real.smoothTransition`
(`SmoothTransitionC3DerivativeBounds`). These are the derivative bounds of the smoothing used in
Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation of functions*.

The proof uses the identity `smoothClampWidth λ = λ / 2` for `λ ≤ 1` and three regional formulas
for the clamp, with `s = Real.smoothTransition` and `δ` the width:

* lower transition: `x * s (x / δ)`;
* middle region: `x`;
* upper transition: `1 - (1 - x) * s ((1 - x) / δ)`.

Combined with the bounds of `ForMathlib.Analysis.SmoothTransitionDerivBounds` they give
`scalarProductC3Bounds_transitionSmoothClamp_of_profileBounds` and its existential form
`exists_scalarProductC3Bounds_transitionSmoothClamp_derivGrowth`.
-/

namespace Invariance.Mossel
open ForMathlib

open scoped BigOperators Topology

noncomputable section

/-- Lower transition model `x * s (x / δ)`. -/
def lowerSmoothClampRegion (delta x : ℝ) : ℝ :=
  x * Real.smoothTransition (x / delta)

/-- Upper transition model `1 - (1 - x) * s ((1 - x) / δ)`. -/
def upperSmoothClampRegion (delta x : ℝ) : ℝ :=
  1 - (1 - x) * Real.smoothTransition ((1 - x) / delta)

/-- The constant `max (M₀ + M₁ + 1) (max (2(2M₁ + M₂)) (4(3M₂ + M₃)))`, which bounds the first,
second and third derivative estimates of the three regions of the clamp simultaneously. -/
def transitionSmoothClampDerivativeGrowthConstant
    (M₀ M₁ M₂ M₃ : ℝ) : ℝ :=
  max (M₀ + M₁ + 1)
    (max (2 * (2 * M₁ + M₂)) (4 * (3 * M₂ + M₃)))

theorem transitionSmoothClampDerivativeGrowthConstant_nonneg
    {M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃) :
    0 ≤ transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃ := by
  unfold transitionSmoothClampDerivativeGrowthConstant
  exact (by nlinarith [H.value_nonneg, H.deriv1_nonneg] :
    0 ≤ M₀ + M₁ + 1).trans (le_max_left _ _)

theorem transitionSmoothClampDerivativeGrowthConstant_first_le
    (M₀ M₁ M₂ M₃ : ℝ) :
    M₀ + M₁ + 1 ≤
      transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃ := by
  unfold transitionSmoothClampDerivativeGrowthConstant
  exact le_max_left _ _

theorem transitionSmoothClampDerivativeGrowthConstant_second_le
    (M₀ M₁ M₂ M₃ : ℝ) :
    2 * (2 * M₁ + M₂) ≤
      transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃ := by
  unfold transitionSmoothClampDerivativeGrowthConstant
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem transitionSmoothClampDerivativeGrowthConstant_third_le
    (M₀ M₁ M₂ M₃ : ℝ) :
    4 * (3 * M₂ + M₃) ≤
      transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃ := by
  unfold transitionSmoothClampDerivativeGrowthConstant
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem abs_iteratedDeriv_one_smoothTransition_div_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) :
    |iteratedDeriv 1 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
      ≤ M₁ * (1 / delta) := by
  have hformula :=
    iteratedDeriv_scalarAffineLine_at
      (ψ := Real.smoothTransition)
      (hψ := (Real.smoothTransition.contDiff : ContDiff ℝ 3 Real.smoothTransition))
      1 (by norm_num) 0 (1 / delta) x
  have hformula' :
      iteratedDeriv 1 (fun y : ℝ => Real.smoothTransition (y / delta)) x =
        (1 / delta) *
          iteratedDeriv 1 Real.smoothTransition (x / delta) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hformula
  rw [hformula']
  have hinv0 : 0 ≤ 1 / delta := by positivity
  have hder : |iteratedDeriv 1 Real.smoothTransition (x / delta)| ≤ M₁ := by
    simpa [iteratedDeriv_one] using H.deriv1_le (x / delta)
  rw [abs_mul, abs_of_nonneg hinv0]
  calc
    (1 / delta) * |iteratedDeriv 1 Real.smoothTransition (x / delta)|
        ≤ (1 / delta) * M₁ := mul_le_mul_of_nonneg_left hder hinv0
    _ = M₁ * (1 / delta) := by ring

theorem abs_iteratedDeriv_two_smoothTransition_div_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) :
    |iteratedDeriv 2 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
      ≤ M₂ * (1 / delta) ^ (2 : ℕ) := by
  have hformula :=
    iteratedDeriv_scalarAffineLine_at
      (ψ := Real.smoothTransition)
      (hψ := (Real.smoothTransition.contDiff : ContDiff ℝ 3 Real.smoothTransition))
      2 (by norm_num) 0 (1 / delta) x
  have hformula' :
      iteratedDeriv 2 (fun y : ℝ => Real.smoothTransition (y / delta)) x =
        (1 / delta) ^ (2 : ℕ) *
          iteratedDeriv 2 Real.smoothTransition (x / delta) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hformula
  rw [hformula']
  have hinvpow0 : 0 ≤ (1 / delta) ^ (2 : ℕ) := by positivity
  have hder := H.deriv2_le (x / delta)
  rw [abs_mul, abs_of_nonneg hinvpow0]
  calc
    (1 / delta) ^ (2 : ℕ) *
        |iteratedDeriv 2 Real.smoothTransition (x / delta)|
        ≤ (1 / delta) ^ (2 : ℕ) * M₂ :=
          mul_le_mul_of_nonneg_left hder hinvpow0
    _ = M₂ * (1 / delta) ^ (2 : ℕ) := by ring

theorem abs_iteratedDeriv_three_smoothTransition_div_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) :
    |iteratedDeriv 3 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
      ≤ M₃ * (1 / delta) ^ (3 : ℕ) := by
  have hformula :=
    iteratedDeriv_scalarAffineLine_at
      (ψ := Real.smoothTransition)
      (hψ := (Real.smoothTransition.contDiff : ContDiff ℝ 3 Real.smoothTransition))
      3 (by norm_num) 0 (1 / delta) x
  have hformula' :
      iteratedDeriv 3 (fun y : ℝ => Real.smoothTransition (y / delta)) x =
        (1 / delta) ^ (3 : ℕ) *
          iteratedDeriv 3 Real.smoothTransition (x / delta) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hformula
  rw [hformula']
  have hinvpow0 : 0 ≤ (1 / delta) ^ (3 : ℕ) := by positivity
  have hder := H.deriv3_le (x / delta)
  rw [abs_mul, abs_of_nonneg hinvpow0]
  calc
    (1 / delta) ^ (3 : ℕ) *
        |iteratedDeriv 3 Real.smoothTransition (x / delta)|
        ≤ (1 / delta) ^ (3 : ℕ) * M₃ :=
          mul_le_mul_of_nonneg_left hder hinvpow0
    _ = M₃ * (1 / delta) ^ (3 : ℕ) := by ring

theorem abs_deriv_lowerSmoothClampRegion_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hx0 : 0 ≤ x) (hxδ : x ≤ delta) :
    |deriv (fun y : ℝ => lowerSmoothClampRegion delta y) x|
      ≤ M₀ + M₁ := by
  have hf : ContDiffAt ℝ 1 (fun y : ℝ => y) x := by fun_prop
  have hg : ContDiffAt ℝ 1
      (fun y : ℝ => Real.smoothTransition (y / delta)) x := by fun_prop
  have hf0 : |iteratedDeriv 0 (fun y : ℝ => y) x| ≤ delta := by
    simpa [abs_of_nonneg hx0] using hxδ
  have hf1 : |iteratedDeriv 1 (fun y : ℝ => y) x| ≤ 1 := by simp
  have hg0 :
      |iteratedDeriv 0 (fun y : ℝ => Real.smoothTransition (y / delta)) x| ≤ M₀ := by
    simpa using H.value_le (x / delta)
  have hg1 :
      |iteratedDeriv 1 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
        ≤ M₁ * (1 / delta) :=
    abs_iteratedDeriv_one_smoothTransition_div_le H hdelta0
  have hprod :=
    abs_iteratedDeriv_one_mul_le
      (f := fun y : ℝ => y)
      (g := fun y : ℝ => Real.smoothTransition (y / delta))
      (t := x) (A₀ := delta) (A₁ := 1)
      (B₀ := M₀) (B₁ := M₁ * (1 / delta))
      hf hg hf0 hf1 hg0 hg1 hdelta0.le (by norm_num)
  calc
    |deriv (fun y : ℝ => lowerSmoothClampRegion delta y) x|
        = |iteratedDeriv 1
            (fun y : ℝ => y * Real.smoothTransition (y / delta)) x| := by
          simp [lowerSmoothClampRegion, iteratedDeriv_one]
    _ ≤ 1 * M₀ + delta * (M₁ * (1 / delta)) := hprod
    _ = M₀ + M₁ := by
          field_simp [hdelta0.ne']

theorem abs_iteratedDeriv_two_lowerSmoothClampRegion_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hx0 : 0 ≤ x) (hxδ : x ≤ delta) :
    |iteratedDeriv 2 (fun y : ℝ => lowerSmoothClampRegion delta y) x|
      ≤ (2 * M₁ + M₂) * (1 / delta) := by
  have hf : ContDiffAt ℝ 2 (fun y : ℝ => y) x := by fun_prop
  have hg : ContDiffAt ℝ 2
      (fun y : ℝ => Real.smoothTransition (y / delta)) x := by fun_prop
  have hf0 : |iteratedDeriv 0 (fun y : ℝ => y) x| ≤ delta := by
    simpa [abs_of_nonneg hx0] using hxδ
  have hf1 : |iteratedDeriv 1 (fun y : ℝ => y) x| ≤ 1 := by simp
  have hf2 : |iteratedDeriv 2 (fun y : ℝ => y) x| ≤ 0 := by
    rw [iteratedDeriv_fun_id]
    norm_num
  have hg0 :
      |iteratedDeriv 0 (fun y : ℝ => Real.smoothTransition (y / delta)) x| ≤ M₀ := by
    simpa using H.value_le (x / delta)
  have hg1 :
      |iteratedDeriv 1 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
        ≤ M₁ * (1 / delta) :=
    abs_iteratedDeriv_one_smoothTransition_div_le H hdelta0
  have hg2 :
      |iteratedDeriv 2 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
        ≤ M₂ * (1 / delta) ^ (2 : ℕ) :=
    abs_iteratedDeriv_two_smoothTransition_div_le H hdelta0
  have hprod :=
    abs_iteratedDeriv_two_mul_le
      (f := fun y : ℝ => y)
      (g := fun y : ℝ => Real.smoothTransition (y / delta))
      (t := x) (A₀ := delta) (A₁ := 1) (A₂ := 0)
      (B₀ := M₀) (B₁ := M₁ * (1 / delta))
      (B₂ := M₂ * (1 / delta) ^ (2 : ℕ))
      hf hg hf0 hf1 hf2 hg0 hg1 hg2 hdelta0.le (by norm_num) (by norm_num)
  calc
    |iteratedDeriv 2 (fun y : ℝ => lowerSmoothClampRegion delta y) x|
        = |iteratedDeriv 2
            (fun y : ℝ => y * Real.smoothTransition (y / delta)) x| := by
          simp [lowerSmoothClampRegion]
    _ ≤
      0 * M₀ + 2 * 1 * (M₁ * (1 / delta)) +
        delta * (M₂ * (1 / delta) ^ (2 : ℕ)) := hprod
    _ = (2 * M₁ + M₂) * (1 / delta) := by
          field_simp [hdelta0.ne']
          ring

theorem abs_iteratedDeriv_three_lowerSmoothClampRegion_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hx0 : 0 ≤ x) (hxδ : x ≤ delta) :
    |iteratedDeriv 3 (fun y : ℝ => lowerSmoothClampRegion delta y) x|
      ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) := by
  have hf : ContDiffAt ℝ 3 (fun y : ℝ => y) x := by fun_prop
  have hg : ContDiffAt ℝ 3
      (fun y : ℝ => Real.smoothTransition (y / delta)) x := by fun_prop
  have hf0 : |iteratedDeriv 0 (fun y : ℝ => y) x| ≤ delta := by
    simpa [abs_of_nonneg hx0] using hxδ
  have hf1 : |iteratedDeriv 1 (fun y : ℝ => y) x| ≤ 1 := by simp
  have hf2 : |iteratedDeriv 2 (fun y : ℝ => y) x| ≤ 0 := by
    rw [iteratedDeriv_fun_id]
    norm_num
  have hf3 : |iteratedDeriv 3 (fun y : ℝ => y) x| ≤ 0 := by
    rw [iteratedDeriv_fun_id]
    norm_num
  have hg0 :
      |iteratedDeriv 0 (fun y : ℝ => Real.smoothTransition (y / delta)) x| ≤ M₀ := by
    simpa using H.value_le (x / delta)
  have hg1 :
      |iteratedDeriv 1 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
        ≤ M₁ * (1 / delta) :=
    abs_iteratedDeriv_one_smoothTransition_div_le H hdelta0
  have hg2 :
      |iteratedDeriv 2 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
        ≤ M₂ * (1 / delta) ^ (2 : ℕ) :=
    abs_iteratedDeriv_two_smoothTransition_div_le H hdelta0
  have hg3 :
      |iteratedDeriv 3 (fun y : ℝ => Real.smoothTransition (y / delta)) x|
        ≤ M₃ * (1 / delta) ^ (3 : ℕ) :=
    abs_iteratedDeriv_three_smoothTransition_div_le H hdelta0
  have hprod :=
    abs_iteratedDeriv_three_mul_le
      (f := fun y : ℝ => y)
      (g := fun y : ℝ => Real.smoothTransition (y / delta))
      (t := x) (A₀ := delta) (A₁ := 1) (A₂ := 0) (A₃ := 0)
      (B₀ := M₀) (B₁ := M₁ * (1 / delta))
      (B₂ := M₂ * (1 / delta) ^ (2 : ℕ))
      (B₃ := M₃ * (1 / delta) ^ (3 : ℕ))
      hf hg hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3
      hdelta0.le (by norm_num) (by norm_num) (by norm_num)
  calc
    |iteratedDeriv 3 (fun y : ℝ => lowerSmoothClampRegion delta y) x|
        = |iteratedDeriv 3
            (fun y : ℝ => y * Real.smoothTransition (y / delta)) x| := by
          simp [lowerSmoothClampRegion]
    _ ≤
      0 * M₀ + 3 * 0 * (M₁ * (1 / delta)) +
        3 * 1 * (M₂ * (1 / delta) ^ (2 : ℕ)) +
          delta * (M₃ * (1 / delta) ^ (3 : ℕ)) := hprod
    _ = (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) := by
          field_simp [hdelta0.ne']
          ring

theorem abs_iteratedDeriv_upperSmoothClampRegion_eq_lower
    (n : ℕ) (hn : 0 < n) (delta x : ℝ) :
    |iteratedDeriv n (fun y : ℝ => upperSmoothClampRegion delta y) x|
      =
    |iteratedDeriv n (fun y : ℝ => lowerSmoothClampRegion delta y) (1 - x)| := by
  let lower : ℝ → ℝ := fun y : ℝ => lowerSmoothClampRegion delta y
  have hcomp :=
    congrFun
      (iteratedDeriv_comp_const_sub (𝕜 := ℝ) (n := n) (f := lower) 1) x
  have hupper :
      (fun y : ℝ => upperSmoothClampRegion delta y) =
        fun y : ℝ => 1 - lower (1 - y) := by
    funext y
    simp [upperSmoothClampRegion, lowerSmoothClampRegion, lower]
  rw [hupper]
  rw [iteratedDeriv_const_sub (f := fun y : ℝ => lower (1 - y)) hn (1 : ℝ)]
  change |iteratedDeriv n (fun y : ℝ => -lower (1 - y)) x| =
    |iteratedDeriv n (fun y : ℝ => lowerSmoothClampRegion delta y) (1 - x)|
  rw [iteratedDeriv_fun_neg]
  rw [hcomp]
  simp [lower, abs_mul]

theorem abs_deriv_upperSmoothClampRegion_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hxδ : 1 - delta ≤ x) (hx1 : x ≤ 1) :
    |deriv (fun y : ℝ => upperSmoothClampRegion delta y) x|
      ≤ M₀ + M₁ := by
  have hy0 : 0 ≤ 1 - x := by linarith
  have hyδ : 1 - x ≤ delta := by linarith
  calc
    |deriv (fun y : ℝ => upperSmoothClampRegion delta y) x|
        = |iteratedDeriv 1 (fun y : ℝ => upperSmoothClampRegion delta y) x| := by
          simp [iteratedDeriv_one]
    _ =
      |iteratedDeriv 1 (fun y : ℝ => lowerSmoothClampRegion delta y) (1 - x)| :=
        abs_iteratedDeriv_upperSmoothClampRegion_eq_lower 1 (by norm_num) delta x
    _ ≤ M₀ + M₁ :=
        by
          simpa [iteratedDeriv_one] using
            abs_deriv_lowerSmoothClampRegion_le H hdelta0 hy0 hyδ

theorem abs_iteratedDeriv_two_upperSmoothClampRegion_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hxδ : 1 - delta ≤ x) (hx1 : x ≤ 1) :
    |iteratedDeriv 2 (fun y : ℝ => upperSmoothClampRegion delta y) x|
      ≤ (2 * M₁ + M₂) * (1 / delta) := by
  have hy0 : 0 ≤ 1 - x := by linarith
  have hyδ : 1 - x ≤ delta := by linarith
  calc
    |iteratedDeriv 2 (fun y : ℝ => upperSmoothClampRegion delta y) x|
        =
      |iteratedDeriv 2 (fun y : ℝ => lowerSmoothClampRegion delta y) (1 - x)| :=
        abs_iteratedDeriv_upperSmoothClampRegion_eq_lower 2 (by norm_num) delta x
    _ ≤ (2 * M₁ + M₂) * (1 / delta) :=
        abs_iteratedDeriv_two_lowerSmoothClampRegion_le H hdelta0 hy0 hyδ

theorem abs_iteratedDeriv_three_upperSmoothClampRegion_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hxδ : 1 - delta ≤ x) (hx1 : x ≤ 1) :
    |iteratedDeriv 3 (fun y : ℝ => upperSmoothClampRegion delta y) x|
      ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) := by
  have hy0 : 0 ≤ 1 - x := by linarith
  have hyδ : 1 - x ≤ delta := by linarith
  calc
    |iteratedDeriv 3 (fun y : ℝ => upperSmoothClampRegion delta y) x|
        =
      |iteratedDeriv 3 (fun y : ℝ => lowerSmoothClampRegion delta y) (1 - x)| :=
        abs_iteratedDeriv_upperSmoothClampRegion_eq_lower 3 (by norm_num) delta x
    _ ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) :=
        abs_iteratedDeriv_three_lowerSmoothClampRegion_le H hdelta0 hy0 hyδ

theorem smoothClampWidth_eq_half_of_le_one
    {lam : ℝ} (hlam : lam ≤ 1) :
    smoothClampWidth lam = lam / 2 := by
  unfold smoothClampWidth
  exact min_eq_left (by linarith)

theorem one_div_smoothClampWidth_eq_two_div
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    1 / smoothClampWidth lam = 2 / lam := by
  rw [smoothClampWidth_eq_half_of_le_one hlam1]
  field_simp [hlam0.ne']

theorem one_div_smoothClampWidth_sq_eq_four_div_sq
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    1 / smoothClampWidth lam ^ (2 : ℕ) = 4 / lam ^ (2 : ℕ) := by
  rw [smoothClampWidth_eq_half_of_le_one hlam1]
  field_simp [hlam0.ne']
  ring

theorem lowerSmoothClampRegion_eq_self_of_delta_le
    {delta x : ℝ} (hdelta0 : 0 < delta) (hx : delta ≤ x) :
    lowerSmoothClampRegion delta x = x := by
  have harg : 1 ≤ x / delta := by
    field_simp [hdelta0.ne']
    exact hx
  have hs : Real.smoothTransition (x / delta) = 1 :=
    Real.smoothTransition.one_of_one_le harg
  simp [lowerSmoothClampRegion, hs]

theorem upperSmoothClampRegion_eq_self_of_le_one_sub_delta
    {delta x : ℝ} (hdelta0 : 0 < delta) (hx : x ≤ 1 - delta) :
    upperSmoothClampRegion delta x = x := by
  have harg : 1 ≤ (1 - x) / delta := by
    field_simp [hdelta0.ne']
    linarith
  have hs : Real.smoothTransition ((1 - x) / delta) = 1 :=
    Real.smoothTransition.one_of_one_le harg
  simp [upperSmoothClampRegion, hs]

theorem transitionSmoothClampCore_eq_lower_region
    {delta x : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (hx : x ≤ delta) :
    transitionSmoothClampCore delta x =
      x * Real.smoothTransition (x / delta) := by
  have hright_arg : 1 ≤ (1 - x) / delta := by
    field_simp [hdelta0.ne']
    nlinarith
  have hright : Real.smoothTransition ((1 - x) / delta) = 1 :=
    Real.smoothTransition.one_of_one_le hright_arg
  simp [transitionSmoothClampCore, hright]

theorem transitionSmoothClampCore_eq_middle_region
    {delta x : ℝ} (hdelta0 : 0 < delta)
    (hleft : delta ≤ x) (hright : x ≤ 1 - delta) :
    transitionSmoothClampCore delta x = x := by
  have hleft_arg : 1 ≤ x / delta := by
    field_simp [hdelta0.ne']
    exact hleft
  have hright_arg : 1 ≤ (1 - x) / delta := by
    field_simp [hdelta0.ne']
    linarith
  have hleft_s : Real.smoothTransition (x / delta) = 1 :=
    Real.smoothTransition.one_of_one_le hleft_arg
  have hright_s : Real.smoothTransition ((1 - x) / delta) = 1 :=
    Real.smoothTransition.one_of_one_le hright_arg
  simp [transitionSmoothClampCore, hleft_s, hright_s]

theorem transitionSmoothClampCore_eq_upper_region
    {delta x : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (hx : 1 - delta ≤ x) :
    transitionSmoothClampCore delta x =
      1 - (1 - x) * Real.smoothTransition ((1 - x) / delta) := by
  have hdelta_le_x : delta ≤ x := by
    nlinarith
  have hleft_arg : 1 ≤ x / delta := by
    field_simp [hdelta0.ne']
    exact hdelta_le_x
  have hleft_s : Real.smoothTransition (x / delta) = 1 :=
    Real.smoothTransition.one_of_one_le hleft_arg
  simp [transitionSmoothClampCore, hleft_s]
  ring

theorem transitionSmoothClampCore_eq_lower_side
    {delta x : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (hx : x ≤ 1 - delta) :
    transitionSmoothClampCore delta x = lowerSmoothClampRegion delta x := by
  by_cases hx_lower : x ≤ delta
  · exact transitionSmoothClampCore_eq_lower_region hdelta0 hdelta_half hx_lower
  · have hdelta_le_x : delta ≤ x := le_of_lt (lt_of_not_ge hx_lower)
    have hcore := transitionSmoothClampCore_eq_middle_region hdelta0 hdelta_le_x hx
    have hlower := lowerSmoothClampRegion_eq_self_of_delta_le hdelta0 hdelta_le_x
    rw [hcore, hlower]

theorem transitionSmoothClampCore_eq_upper_side
    {delta x : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (hx : delta ≤ x) :
    transitionSmoothClampCore delta x = upperSmoothClampRegion delta x := by
  by_cases hx_upper : 1 - delta ≤ x
  · exact transitionSmoothClampCore_eq_upper_region hdelta0 hdelta_half hx_upper
  · have hx_le_upper : x ≤ 1 - delta := le_of_lt (lt_of_not_ge hx_upper)
    have hcore := transitionSmoothClampCore_eq_middle_region hdelta0 hx hx_le_upper
    have hupper := upperSmoothClampRegion_eq_self_of_le_one_sub_delta hdelta0 hx_le_upper
    rw [hcore, hupper]

theorem iteratedDeriv_transitionSmoothClampCore_eq_lower_of_lt_upperSide
    {delta x : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (hx : x < 1 - delta) (r : ℕ) :
    iteratedDeriv r (fun y : ℝ => transitionSmoothClampCore delta y) x =
      iteratedDeriv r (fun y : ℝ => lowerSmoothClampRegion delta y) x := by
  have hEq :
      (fun y : ℝ => transitionSmoothClampCore delta y) =ᶠ[𝓝 x]
        (fun y : ℝ => lowerSmoothClampRegion delta y) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact transitionSmoothClampCore_eq_lower_side hdelta0 hdelta_half hy.le
  exact hEq.iteratedDeriv_eq r

theorem iteratedDeriv_transitionSmoothClampCore_eq_upper_of_lowerSide_lt
    {delta x : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (hx : delta < x) (r : ℕ) :
    iteratedDeriv r (fun y : ℝ => transitionSmoothClampCore delta y) x =
      iteratedDeriv r (fun y : ℝ => upperSmoothClampRegion delta y) x := by
  have hEq :
      (fun y : ℝ => transitionSmoothClampCore delta y) =ᶠ[𝓝 x]
        (fun y : ℝ => upperSmoothClampRegion delta y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact transitionSmoothClampCore_eq_upper_side hdelta0 hdelta_half hy.le
  exact hEq.iteratedDeriv_eq r

theorem iteratedDeriv_transitionSmoothClampCore_eq_id_of_mem_middle
    {delta x : ℝ} (hdelta0 : 0 < delta)
    (hleft : delta < x) (hright : x < 1 - delta) (r : ℕ) :
    iteratedDeriv r (fun y : ℝ => transitionSmoothClampCore delta y) x =
      iteratedDeriv r (fun y : ℝ => y) x := by
  have hEq :
      (fun y : ℝ => transitionSmoothClampCore delta y) =ᶠ[𝓝 x]
        (fun y : ℝ => y) := by
    filter_upwards [lt_mem_nhds hleft, gt_mem_nhds hright] with y hy_left hy_right
    exact transitionSmoothClampCore_eq_middle_region hdelta0 hy_left.le hy_right.le
  exact hEq.iteratedDeriv_eq r

theorem abs_deriv_transitionSmoothClampCore_middle_region_eq_one
    {delta x : ℝ} (hdelta0 : 0 < delta)
    (hleft : delta < x) (hright : x < 1 - delta) :
    |deriv (fun y : ℝ => transitionSmoothClampCore delta y) x| = 1 := by
  calc
    |deriv (fun y : ℝ => transitionSmoothClampCore delta y) x|
        = |iteratedDeriv 1
            (fun y : ℝ => transitionSmoothClampCore delta y) x| := by
          simp [iteratedDeriv_one]
    _ = |iteratedDeriv 1 (fun y : ℝ => y) x| := by
          rw [iteratedDeriv_transitionSmoothClampCore_eq_id_of_mem_middle
            hdelta0 hleft hright 1]
    _ = 1 := by
          rw [iteratedDeriv_fun_id]
          norm_num

theorem abs_iteratedDeriv_two_transitionSmoothClampCore_middle_region_eq_zero
    {delta x : ℝ} (hdelta0 : 0 < delta)
    (hleft : delta < x) (hright : x < 1 - delta) :
    |iteratedDeriv 2 (fun y : ℝ => transitionSmoothClampCore delta y) x| = 0 := by
  rw [iteratedDeriv_transitionSmoothClampCore_eq_id_of_mem_middle
    hdelta0 hleft hright 2]
  rw [iteratedDeriv_fun_id]
  norm_num

theorem abs_iteratedDeriv_three_transitionSmoothClampCore_middle_region_eq_zero
    {delta x : ℝ} (hdelta0 : 0 < delta)
    (hleft : delta < x) (hright : x < 1 - delta) :
    |iteratedDeriv 3 (fun y : ℝ => transitionSmoothClampCore delta y) x| = 0 := by
  rw [iteratedDeriv_transitionSmoothClampCore_eq_id_of_mem_middle
    hdelta0 hleft hright 3]
  rw [iteratedDeriv_fun_id]
  norm_num

theorem abs_deriv_transitionSmoothClampCore_lower_region_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hx0 : 0 ≤ x) (hxδ : x ≤ delta) :
    |deriv (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ M₀ + M₁ := by
  have hdelta_half_le : delta ≤ 1 / 2 := le_of_lt hdelta_half
  have hx_upper : x < 1 - delta := by nlinarith
  calc
    |deriv (fun y : ℝ => transitionSmoothClampCore delta y) x|
        = |iteratedDeriv 1
            (fun y : ℝ => transitionSmoothClampCore delta y) x| := by
          simp [iteratedDeriv_one]
    _ =
      |iteratedDeriv 1 (fun y : ℝ => lowerSmoothClampRegion delta y) x| := by
        rw [iteratedDeriv_transitionSmoothClampCore_eq_lower_of_lt_upperSide
          hdelta0 hdelta_half_le hx_upper 1]
    _ ≤ M₀ + M₁ := by
        simpa [iteratedDeriv_one] using
          abs_deriv_lowerSmoothClampRegion_le H hdelta0 hx0 hxδ

theorem abs_iteratedDeriv_two_transitionSmoothClampCore_lower_region_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hx0 : 0 ≤ x) (hxδ : x ≤ delta) :
    |iteratedDeriv 2 (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ (2 * M₁ + M₂) * (1 / delta) := by
  have hdelta_half_le : delta ≤ 1 / 2 := le_of_lt hdelta_half
  have hx_upper : x < 1 - delta := by nlinarith
  calc
    |iteratedDeriv 2 (fun y : ℝ => transitionSmoothClampCore delta y) x|
        =
      |iteratedDeriv 2 (fun y : ℝ => lowerSmoothClampRegion delta y) x| := by
        rw [iteratedDeriv_transitionSmoothClampCore_eq_lower_of_lt_upperSide
          hdelta0 hdelta_half_le hx_upper 2]
    _ ≤ (2 * M₁ + M₂) * (1 / delta) :=
        abs_iteratedDeriv_two_lowerSmoothClampRegion_le H hdelta0 hx0 hxδ

theorem abs_iteratedDeriv_three_transitionSmoothClampCore_lower_region_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hx0 : 0 ≤ x) (hxδ : x ≤ delta) :
    |iteratedDeriv 3 (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) := by
  have hdelta_half_le : delta ≤ 1 / 2 := le_of_lt hdelta_half
  have hx_upper : x < 1 - delta := by nlinarith
  calc
    |iteratedDeriv 3 (fun y : ℝ => transitionSmoothClampCore delta y) x|
        =
      |iteratedDeriv 3 (fun y : ℝ => lowerSmoothClampRegion delta y) x| := by
        rw [iteratedDeriv_transitionSmoothClampCore_eq_lower_of_lt_upperSide
          hdelta0 hdelta_half_le hx_upper 3]
    _ ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) :=
        abs_iteratedDeriv_three_lowerSmoothClampRegion_le H hdelta0 hx0 hxδ

theorem abs_deriv_transitionSmoothClampCore_upper_region_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hxδ : 1 - delta ≤ x) (hx1 : x ≤ 1) :
    |deriv (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ M₀ + M₁ := by
  have hdelta_half_le : delta ≤ 1 / 2 := le_of_lt hdelta_half
  have hx_lower : delta < x := by nlinarith
  calc
    |deriv (fun y : ℝ => transitionSmoothClampCore delta y) x|
        = |iteratedDeriv 1
            (fun y : ℝ => transitionSmoothClampCore delta y) x| := by
          simp [iteratedDeriv_one]
    _ =
      |iteratedDeriv 1 (fun y : ℝ => upperSmoothClampRegion delta y) x| := by
        rw [iteratedDeriv_transitionSmoothClampCore_eq_upper_of_lowerSide_lt
          hdelta0 hdelta_half_le hx_lower 1]
    _ ≤ M₀ + M₁ := by
        simpa [iteratedDeriv_one] using
          abs_deriv_upperSmoothClampRegion_le H hdelta0 hxδ hx1

theorem abs_iteratedDeriv_two_transitionSmoothClampCore_upper_region_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hxδ : 1 - delta ≤ x) (hx1 : x ≤ 1) :
    |iteratedDeriv 2 (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ (2 * M₁ + M₂) * (1 / delta) := by
  have hdelta_half_le : delta ≤ 1 / 2 := le_of_lt hdelta_half
  have hx_lower : delta < x := by nlinarith
  calc
    |iteratedDeriv 2 (fun y : ℝ => transitionSmoothClampCore delta y) x|
        =
      |iteratedDeriv 2 (fun y : ℝ => upperSmoothClampRegion delta y) x| := by
        rw [iteratedDeriv_transitionSmoothClampCore_eq_upper_of_lowerSide_lt
          hdelta0 hdelta_half_le hx_lower 2]
    _ ≤ (2 * M₁ + M₂) * (1 / delta) :=
        abs_iteratedDeriv_two_upperSmoothClampRegion_le H hdelta0 hxδ hx1

theorem abs_iteratedDeriv_three_transitionSmoothClampCore_upper_region_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hxδ : 1 - delta ≤ x) (hx1 : x ≤ 1) :
    |iteratedDeriv 3 (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) := by
  have hdelta_half_le : delta ≤ 1 / 2 := le_of_lt hdelta_half
  have hx_lower : delta < x := by nlinarith
  calc
    |iteratedDeriv 3 (fun y : ℝ => transitionSmoothClampCore delta y) x|
        =
      |iteratedDeriv 3 (fun y : ℝ => upperSmoothClampRegion delta y) x| := by
        rw [iteratedDeriv_transitionSmoothClampCore_eq_upper_of_lowerSide_lt
          hdelta0 hdelta_half_le hx_lower 3]
    _ ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) :=
        abs_iteratedDeriv_three_upperSmoothClampRegion_le H hdelta0 hxδ hx1

theorem abs_deriv_transitionSmoothClampCore_inside_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |deriv (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ M₀ + M₁ + 1 := by
  by_cases hx_lower : x ≤ delta
  · have h :=
      abs_deriv_transitionSmoothClampCore_lower_region_le
        H hdelta0 hdelta_half hx0 hx_lower
    nlinarith [H.value_nonneg, H.deriv1_nonneg]
  · have hdelta_lt_x : delta < x := lt_of_not_ge hx_lower
    by_cases hx_middle : x < 1 - delta
    · rw [abs_deriv_transitionSmoothClampCore_middle_region_eq_one
        hdelta0 hdelta_lt_x hx_middle]
      nlinarith [H.value_nonneg, H.deriv1_nonneg]
    · have hx_upper : 1 - delta ≤ x := le_of_not_gt hx_middle
      have h :=
        abs_deriv_transitionSmoothClampCore_upper_region_le
          H hdelta0 hdelta_half hx_upper hx1
      nlinarith [H.value_nonneg, H.deriv1_nonneg]

theorem abs_iteratedDeriv_two_transitionSmoothClampCore_inside_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |iteratedDeriv 2 (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ (2 * M₁ + M₂) * (1 / delta) := by
  have hrhs0 : 0 ≤ (2 * M₁ + M₂) * (1 / delta) := by
    exact mul_nonneg (by nlinarith [H.deriv1_nonneg, H.deriv2_nonneg])
      (by positivity)
  by_cases hx_lower : x ≤ delta
  · exact
      abs_iteratedDeriv_two_transitionSmoothClampCore_lower_region_le
        H hdelta0 hdelta_half hx0 hx_lower
  · have hdelta_lt_x : delta < x := lt_of_not_ge hx_lower
    by_cases hx_middle : x < 1 - delta
    · rw [abs_iteratedDeriv_two_transitionSmoothClampCore_middle_region_eq_zero
        hdelta0 hdelta_lt_x hx_middle]
      exact hrhs0
    · have hx_upper : 1 - delta ≤ x := le_of_not_gt hx_middle
      exact
        abs_iteratedDeriv_two_transitionSmoothClampCore_upper_region_le
          H hdelta0 hdelta_half hx_upper hx1

theorem abs_iteratedDeriv_three_transitionSmoothClampCore_inside_le
    {delta x M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hdelta0 : 0 < delta) (hdelta_half : delta < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |iteratedDeriv 3 (fun y : ℝ => transitionSmoothClampCore delta y) x|
      ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) := by
  have hrhs0 : 0 ≤ (3 * M₂ + M₃) * (1 / delta) ^ (2 : ℕ) := by
    exact mul_nonneg (by nlinarith [H.deriv2_nonneg, H.deriv3_nonneg])
      (by positivity)
  by_cases hx_lower : x ≤ delta
  · exact
      abs_iteratedDeriv_three_transitionSmoothClampCore_lower_region_le
        H hdelta0 hdelta_half hx0 hx_lower
  · have hdelta_lt_x : delta < x := lt_of_not_ge hx_lower
    by_cases hx_middle : x < 1 - delta
    · rw [abs_iteratedDeriv_three_transitionSmoothClampCore_middle_region_eq_zero
        hdelta0 hdelta_lt_x hx_middle]
      exact hrhs0
    · have hx_upper : 1 - delta ≤ x := le_of_not_gt hx_middle
      exact
        abs_iteratedDeriv_three_transitionSmoothClampCore_upper_region_le
          H hdelta0 hdelta_half hx_upper hx1

/--
`C^3` bounds for the smooth clamp for `0 < λ < 1`: with
`C = transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃`, `transitionSmoothClamp λ`
satisfies `ScalarProductC3Bounds` with constants `C`, `C/λ` and `C/λ²`.
-/
theorem scalarProductC3Bounds_transitionSmoothClamp_of_profileBounds
    {lam M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let C := transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃
    ScalarProductC3Bounds (transitionSmoothClamp lam)
      C (C * (1 / lam)) (C * (1 / lam) ^ (2 : ℕ)) := by
  intro C
  have hC0 : 0 ≤ C :=
    transitionSmoothClampDerivativeGrowthConstant_nonneg H
  have hC_first :
      M₀ + M₁ + 1 ≤ C :=
    transitionSmoothClampDerivativeGrowthConstant_first_le M₀ M₁ M₂ M₃
  have hC_second :
      2 * (2 * M₁ + M₂) ≤ C :=
    transitionSmoothClampDerivativeGrowthConstant_second_le M₀ M₁ M₂ M₃
  have hC_third :
      4 * (3 * M₂ + M₃) ≤ C :=
    transitionSmoothClampDerivativeGrowthConstant_third_le M₀ M₁ M₂ M₃
  have hdelta0 : 0 < smoothClampWidth lam := smoothClampWidth_pos hlam0
  have hdelta_half_strict : smoothClampWidth lam < 1 / 2 := by
    rw [smoothClampWidth_eq_half_of_le_one (le_of_lt hlam1)]
    nlinarith
  have hdelta_inv : 1 / smoothClampWidth lam = 2 * (1 / lam) := by
    rw [smoothClampWidth_eq_half_of_le_one (le_of_lt hlam1)]
    field_simp [hlam0.ne']
  have hdelta_inv_sq :
      (1 / smoothClampWidth lam) ^ (2 : ℕ) =
        4 * (1 / lam) ^ (2 : ℕ) := by
    rw [smoothClampWidth_eq_half_of_le_one (le_of_lt hlam1)]
    field_simp [hlam0.ne']
    ring
  refine
    { contDiff := contDiff_transitionSmoothClamp lam
      value_le_one := ?_
      deriv_le := ?_
      deriv2_le := ?_
      deriv3_le := ?_
      deriv_nonneg := hC0
      deriv2_nonneg := mul_nonneg hC0 (by positivity)
      deriv3_nonneg := mul_nonneg hC0 (by positivity) }
  · intro x
    have hrange := transitionSmoothClamp_range hlam0 x
    rw [abs_of_nonneg hrange.1]
    exact hrange.2
  · intro x
    by_cases hxlt : x < 0
    · rw [show deriv (transitionSmoothClamp lam) x =
          iteratedDeriv 1 (transitionSmoothClamp lam) x by simp [iteratedDeriv_one]]
      rw [iteratedDeriv_transitionSmoothClamp_of_lt_zero hlam0 1 hxlt]
      simpa using hC0
    by_cases hxgt : 1 < x
    · rw [show deriv (transitionSmoothClamp lam) x =
          iteratedDeriv 1 (transitionSmoothClamp lam) x by simp [iteratedDeriv_one]]
      rw [iteratedDeriv_transitionSmoothClamp_of_one_lt hlam0 0 hxgt]
      simpa using hC0
    · have hx0 : 0 ≤ x := le_of_not_gt hxlt
      have hx1 : x ≤ 1 := le_of_not_gt hxgt
      have hinside :=
        abs_deriv_transitionSmoothClampCore_inside_le
          H hdelta0 hdelta_half_strict hx0 hx1
      have hle : M₀ + M₁ + 1 ≤ C := hC_first
      calc
        |deriv (transitionSmoothClamp lam) x|
            =
          |deriv (fun y : ℝ =>
              transitionSmoothClampCore (smoothClampWidth lam) y) x| := by
            rfl
        _ ≤ M₀ + M₁ + 1 := hinside
        _ ≤ C := hle
  · intro x
    by_cases hxlt : x < 0
    · rw [iteratedDeriv_transitionSmoothClamp_of_lt_zero hlam0 2 hxlt]
      have hD2_nonneg : 0 ≤ C * (1 / lam) :=
        mul_nonneg hC0 (by positivity)
      simpa using hD2_nonneg
    by_cases hxgt : 1 < x
    · rw [iteratedDeriv_transitionSmoothClamp_of_one_lt hlam0 1 hxgt]
      have hD2_nonneg : 0 ≤ C * (1 / lam) :=
        mul_nonneg hC0 (by positivity)
      simpa using hD2_nonneg
    · have hx0 : 0 ≤ x := le_of_not_gt hxlt
      have hx1 : x ≤ 1 := le_of_not_gt hxgt
      have hinside :=
        abs_iteratedDeriv_two_transitionSmoothClampCore_inside_le
          H hdelta0 hdelta_half_strict hx0 hx1
      have hscale :
          (2 * M₁ + M₂) * (1 / smoothClampWidth lam)
            ≤ C * (1 / lam) := by
        rw [hdelta_inv]
        have hinv0 : 0 ≤ 1 / lam := by positivity
        calc
          (2 * M₁ + M₂) * (2 * (1 / lam))
              = (2 * (2 * M₁ + M₂)) * (1 / lam) := by ring
          _ ≤ C * (1 / lam) :=
              mul_le_mul_of_nonneg_right hC_second hinv0
      calc
        |iteratedDeriv 2 (transitionSmoothClamp lam) x|
            =
          |iteratedDeriv 2
              (fun y : ℝ => transitionSmoothClampCore (smoothClampWidth lam) y) x| := by
            rfl
        _ ≤ (2 * M₁ + M₂) * (1 / smoothClampWidth lam) := hinside
        _ ≤ C * (1 / lam) := hscale
  · intro x
    by_cases hxlt : x < 0
    · rw [iteratedDeriv_transitionSmoothClamp_of_lt_zero hlam0 3 hxlt]
      have hD3_nonneg : 0 ≤ C * (1 / lam) ^ (2 : ℕ) :=
        mul_nonneg hC0 (by positivity)
      simpa using hD3_nonneg
    by_cases hxgt : 1 < x
    · rw [iteratedDeriv_transitionSmoothClamp_of_one_lt hlam0 2 hxgt]
      have hD3_nonneg : 0 ≤ C * (1 / lam) ^ (2 : ℕ) :=
        mul_nonneg hC0 (by positivity)
      simpa using hD3_nonneg
    · have hx0 : 0 ≤ x := le_of_not_gt hxlt
      have hx1 : x ≤ 1 := le_of_not_gt hxgt
      have hinside :=
        abs_iteratedDeriv_three_transitionSmoothClampCore_inside_le
          H hdelta0 hdelta_half_strict hx0 hx1
      have hscale :
          (3 * M₂ + M₃) * (1 / smoothClampWidth lam) ^ (2 : ℕ)
            ≤ C * (1 / lam) ^ (2 : ℕ) := by
        rw [hdelta_inv_sq]
        have hinvpow0 : 0 ≤ (1 / lam) ^ (2 : ℕ) := by positivity
        calc
          (3 * M₂ + M₃) * (4 * (1 / lam) ^ (2 : ℕ))
              = (4 * (3 * M₂ + M₃)) * (1 / lam) ^ (2 : ℕ) := by ring
          _ ≤ C * (1 / lam) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right hC_third hinvpow0
      calc
        |iteratedDeriv 3 (transitionSmoothClamp lam) x|
            =
          |iteratedDeriv 3
              (fun y : ℝ => transitionSmoothClampCore (smoothClampWidth lam) y) x| := by
            rfl
        _ ≤ (3 * M₂ + M₃) * (1 / smoothClampWidth lam) ^ (2 : ℕ) := hinside
        _ ≤ C * (1 / lam) ^ (2 : ℕ) := hscale

/-- For `0 < λ < 1` there is `C ≥ 0` such that `transitionSmoothClamp λ` satisfies
`ScalarProductC3Bounds` with constants `C`, `C/λ` and `C/λ²`. -/
theorem exists_scalarProductC3Bounds_transitionSmoothClamp_derivGrowth
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ScalarProductC3Bounds (transitionSmoothClamp lam)
        C (C * (1 / lam)) (C * (1 / lam) ^ (2 : ℕ)) := by
  rcases exists_smoothTransitionC3DerivativeBounds with ⟨M₀, M₁, M₂, M₃, H⟩
  let C := transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃
  exact ⟨C, transitionSmoothClampDerivativeGrowthConstant_nonneg H,
    scalarProductC3Bounds_transitionSmoothClamp_of_profileBounds H hlam0 hlam1⟩

end

end Invariance.Mossel
