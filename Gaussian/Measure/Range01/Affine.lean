import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Affine rescaling of `[0, 1]` into `[ε, 1 - ε]`

Scalar facts about the affine map `x ↦ ε + (1 - 2ε) x` for `0 ≤ ε ≤ 1/2`: it maps `[0, 1]` into
`[ε, 1 - ε]` (into `(0, 1)` when `ε > 0`), and moves each `x ∈ [0, 1]` by at most `ε`. It is used
to push `[0, 1]`-valued functions away from the endpoints.
-/

namespace Gaussian

lemma affine01_scale_nonneg {ε : ℝ} (hε_half : ε ≤ 1 / 2) :
    0 ≤ 1 - 2 * ε := by
  nlinarith

lemma affine01_scale_le_one {ε : ℝ} (hε0 : 0 ≤ ε) :
    1 - 2 * ε ≤ 1 := by
  nlinarith

lemma abs_one_sub_two_mul_le_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) :
    |1 - 2 * ε| ≤ 1 := by
  have hscale0 : 0 ≤ 1 - 2 * ε := affine01_scale_nonneg hε_half
  have hscale1 : 1 - 2 * ε ≤ 1 := affine01_scale_le_one hε0
  simpa [abs_of_nonneg hscale0] using hscale1

lemma affine01_range {ε x : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ε + (1 - 2 * ε) * x ∧ ε + (1 - 2 * ε) * x ≤ 1 := by
  have hscale0 : 0 ≤ 1 - 2 * ε := affine01_scale_nonneg hε_half
  constructor <;> nlinarith

lemma affine01_interior {ε x : ℝ}
    (hε_half : ε ≤ 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ε ≤ ε + (1 - 2 * ε) * x ∧ ε + (1 - 2 * ε) * x ≤ 1 - ε := by
  have hscale0 : 0 ≤ 1 - 2 * ε := affine01_scale_nonneg hε_half
  constructor <;> nlinarith

lemma affine01_pos_lt_one {ε x : ℝ}
    (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < ε + (1 - 2 * ε) * x ∧ ε + (1 - 2 * ε) * x < 1 := by
  have h := affine01_interior hε_half hx0 hx1
  exact ⟨lt_of_lt_of_le hε_pos h.1, lt_of_le_of_lt h.2 (by linarith)⟩

lemma affine01_sub_self (ε x : ℝ) :
    ε + (1 - 2 * ε) * x - x = ε * (1 - 2 * x) := by
  ring

lemma abs_affine01_sub_self_le {ε x : ℝ}
    (hε0 : 0 ≤ ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |ε + (1 - 2 * ε) * x - x| ≤ ε := by
  have hx_abs : |1 - 2 * x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  calc
    |ε + (1 - 2 * ε) * x - x| = |ε * (1 - 2 * x)| := by
      rw [affine01_sub_self]
    _ = ε * |1 - 2 * x| := by rw [abs_mul, abs_of_nonneg hε0]
    _ ≤ ε * 1 := by exact mul_le_mul_of_nonneg_left hx_abs hε0
    _ = ε := by ring

end Gaussian
