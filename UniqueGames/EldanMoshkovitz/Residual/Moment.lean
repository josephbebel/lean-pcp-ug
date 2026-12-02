import Gaussian.Integrability.Basic

/-!
# The positive Gaussian moments in §6.3's residual estimate

In §6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*, squaring
the polynomial Lipschitz bound (24) leaves factors `|Γ₁|^m (2 + |Γ₁|)^(16k)`, `m = 2, 4, 6`, in a
standard Gaussian `Γ₁`. This file proves that these functions are integrable under the standard
Gaussian on `ℝ`. The inverse-radial moments of the independent Gaussian vector `Γ₃` are treated
in `integral_inv_sq_gaussianPi_mul_eq` and its fourth- and sixth-power analogues.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.EldanMoshkovitz
open Gaussian

noncomputable section

/-- `x ↦ |x|⁴ (2 + |x|)^(16k)` is integrable under the standard Gaussian on `ℝ`. -/
theorem integrable_eq24_gamma_one_weight (k : ℕ) :
    Integrable
      (fun x : ℝ => |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k))
      (gaussianReal 0 1) := by
  have hbase := gaussianReal_integrable_pow_one_add_abs (4 + 16 * k)
  have hdom :
      Integrable
        (fun x : ℝ => (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (4 + 16 * k))
        (gaussianReal 0 1) := by
    exact hbase.const_mul _
  apply hdom.mono'
  · fun_prop
  · filter_upwards [] with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k))]
    have hcoord : |x| ^ (4 : ℕ) ≤ (1 + |x|) ^ (4 : ℕ) := by
      exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) _
    have harg : 2 + |x| ≤ 2 * (1 + |x|) := by
      nlinarith [abs_nonneg x]
    have hshift : (2 + |x|) ^ (16 * k) ≤
        (2 * (1 + |x|)) ^ (16 * k) := by
      exact pow_le_pow_left₀ (by positivity) harg _
    calc
      |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k) ≤
          (1 + |x|) ^ (4 : ℕ) * (2 * (1 + |x|)) ^ (16 * k) := by
            exact mul_le_mul hcoord hshift (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (4 + 16 * k) := by
        rw [mul_pow]
        calc
          (1 + |x|) ^ (4 : ℕ) *
              ((2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (16 * k)) =
              (2 : ℝ) ^ (16 * k) *
                ((1 + |x|) ^ (4 : ℕ) * (1 + |x|) ^ (16 * k)) := by ring
          _ = (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (4 + 16 * k) := by
            rw [← pow_add]

/-- `x ↦ |x|⁶ (2 + |x|)^(16k)` is integrable under the standard Gaussian on `ℝ`; this factor is
paired with the cubic inverse-radial term. -/
theorem integrable_eq24_gamma_one_weight_sixth (k : ℕ) :
    Integrable
      (fun x : ℝ => |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k))
      (gaussianReal 0 1) := by
  have hbase := gaussianReal_integrable_pow_one_add_abs (6 + 16 * k)
  have hdom :
      Integrable
        (fun x : ℝ => (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (6 + 16 * k))
        (gaussianReal 0 1) := by
    exact hbase.const_mul _
  apply hdom.mono'
  · fun_prop
  · filter_upwards [] with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k))]
    have hcoord : |x| ^ (6 : ℕ) ≤ (1 + |x|) ^ (6 : ℕ) := by
      exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) _
    have harg : 2 + |x| ≤ 2 * (1 + |x|) := by
      nlinarith [abs_nonneg x]
    have hshift : (2 + |x|) ^ (16 * k) ≤
        (2 * (1 + |x|)) ^ (16 * k) := by
      exact pow_le_pow_left₀ (by positivity) harg _
    calc
      |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k) ≤
          (1 + |x|) ^ (6 : ℕ) * (2 * (1 + |x|)) ^ (16 * k) := by
            exact mul_le_mul hcoord hshift (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (6 + 16 * k) := by
        rw [mul_pow]
        calc
          (1 + |x|) ^ (6 : ℕ) *
              ((2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (16 * k)) =
              (2 : ℝ) ^ (16 * k) *
                ((1 + |x|) ^ (6 : ℕ) * (1 + |x|) ^ (16 * k)) := by ring
          _ = (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (6 + 16 * k) := by
            rw [← pow_add]

/-- `x ↦ |x|² (2 + |x|)^(16k)` is integrable under the standard Gaussian on `ℝ`; this factor is
paired with the `θ₁⁴` inverse-square term. -/
theorem integrable_eq24_gamma_one_weight_second (k : ℕ) :
    Integrable
      (fun x : ℝ => |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k))
      (gaussianReal 0 1) := by
  have hbase := gaussianReal_integrable_pow_one_add_abs (2 + 16 * k)
  have hdom :
      Integrable
        (fun x : ℝ => (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (2 + 16 * k))
        (gaussianReal 0 1) := by
    exact hbase.const_mul _
  apply hdom.mono'
  · fun_prop
  · filter_upwards [] with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k))]
    have hcoord : |x| ^ (2 : ℕ) ≤ (1 + |x|) ^ (2 : ℕ) := by
      exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) _
    have harg : 2 + |x| ≤ 2 * (1 + |x|) := by
      nlinarith [abs_nonneg x]
    have hshift : (2 + |x|) ^ (16 * k) ≤
        (2 * (1 + |x|)) ^ (16 * k) := by
      exact pow_le_pow_left₀ (by positivity) harg _
    calc
      |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k) ≤
          (1 + |x|) ^ (2 : ℕ) * (2 * (1 + |x|)) ^ (16 * k) := by
            exact mul_le_mul hcoord hshift (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (2 + 16 * k) := by
        rw [mul_pow]
        calc
          (1 + |x|) ^ (2 : ℕ) *
              ((2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (16 * k)) =
              (2 : ℝ) ^ (16 * k) *
                ((1 + |x|) ^ (2 : ℕ) * (1 + |x|) ^ (16 * k)) := by ring
          _ = (2 : ℝ) ^ (16 * k) * (1 + |x|) ^ (2 + 16 * k) := by
            rw [← pow_add]

end

end UniqueGames.EldanMoshkovitz
