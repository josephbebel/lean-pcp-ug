import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.SmoothError.BoundCutoffPow4

/-!
# Square root of the sum-of-influences bound

`sqrt_enSmoothT_le`: for `0 < p < 1` and `d ≥ 1`, the sum-of-influences bound
`enSmoothT p d = 10d/(p(1-p))` satisfies `√(enSmoothT p d) ≤ d · √(10/(p(1-p)))`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section
open ForMathlib

/-- `√(10d/(p(1-p))) ≤ d · √(10/(p(1-p)))` for `0 < p < 1` and `d ≥ 1`, using `√d ≤ d`. -/
lemma sqrt_enSmoothT_le
    {p : ℝ} {d : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (hd_pos : 0 < d) :
    Real.sqrt (enSmoothT p d) ≤ (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := by
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have hT_eq : enSmoothT p d = (d : ℝ) * (10 / (p * (1 - p))) := by
    dsimp [enSmoothT]
    ring_nf
  have hconst_nonneg : 0 ≤ (10 / (p * (1 - p)) : ℝ) := by
    have hp1p_nonneg : 0 ≤ p * (1 - p) := by
      exact le_of_lt (mul_pos hp_pos (sub_pos.mpr hp_lt_one))
    exact div_nonneg (by norm_num) hp1p_nonneg
  have hsqrt_mul :
      Real.sqrt (enSmoothT p d) = Real.sqrt (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := by
    rw [hT_eq]
    simp [ ]
  have hsqrt_d_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) :=
    sqrt_le_self_of_one_le hd_nonneg hd_ge_one
  have hmul :=
    mul_le_mul_of_nonneg_right hsqrt_d_le (Real.sqrt_nonneg (10 / (p * (1 - p))))
  calc
    Real.sqrt (enSmoothT p d)
        = Real.sqrt (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := hsqrt_mul
    _ ≤ (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := hmul

end
end

end

end Invariance.FKMW
