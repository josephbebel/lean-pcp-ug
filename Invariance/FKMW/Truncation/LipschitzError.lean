import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Truncation.Lipschitz

/-!
# Pointwise truncation error for Lipschitz functions

If `ψ` is `C`-Lipschitz and `M > 0`, then truncating the centered function `ψ - ψ 0` at height
`M` changes its value at `z` by at most `(C²/M) z²`
(`LipschitzTruncation.abs_centeredAtZero_sub_truncate_le_sq`). Averaging this bound gives the
truncation errors in the Lipschitz invariance theorems of Filmus–Kindler–Mossel–Wimmer.
-/

namespace Invariance.FKMW

open Real

namespace LipschitzTruncation

noncomputable section

/-- Clamping `a` to `[-M, M]` (for `M ≥ 0`) moves it by at most `|a|`. -/
lemma abs_sub_truncate_le (M : ℝ) (hM : 0 ≤ M) (a : ℝ) :
    |a - max (-M) (min a M)| ≤ |a| := by
  by_cases ha_hi : M ≤ a
  · have ha0 : 0 ≤ a := le_trans hM ha_hi
    have htr : max (-M) (min a M) = M := by
      have : -M ≤ M := by linarith [hM]
      simp [min_eq_right ha_hi, max_eq_right this]
    -- `|a - M| = a - M` and `|a| = a`.
    have : a - M ≤ a := sub_le_self _ hM
    simpa [htr, abs_of_nonneg (sub_nonneg.mpr ha_hi), abs_of_nonneg ha0] using this
  · have ha_hi' : a < M := lt_of_not_ge ha_hi
    by_cases ha_lo : a ≤ -M
    · have ha0 : a ≤ 0 := le_trans ha_lo (by linarith [hM])
      have htr : max (-M) (min a M) = -M := by
        simp [min_eq_left (le_of_lt ha_hi'), max_eq_left ha_lo]
      -- Here `a - (-M) = a + M ≤ 0`.
      have ha_add : a + M ≤ 0 := by linarith [ha_lo]
      have hle : -a - M ≤ -a := sub_le_self _ hM
      have : |a - max (-M) (min a M)| ≤ |a| := by
        have hL : |a - max (-M) (min a M)| = -a - M := by
          calc
            |a - max (-M) (min a M)| = |a - (-M)| := by simp [htr]
            _ = |a + M| := by simp [sub_neg_eq_add]
            _ = -(a + M) := abs_of_nonpos ha_add
            _ = -a - M := by ring
        have hR : |a| = -a := abs_of_nonpos ha0
        simpa [hL, hR] using hle
      exact this
    · have ha_lo' : -M < a := lt_of_not_ge ha_lo
      have htr : max (-M) (min a M) = a := by
        simp [min_eq_left (le_of_lt ha_hi'), max_eq_right (le_of_lt ha_lo')]
      simp [htr]

/-- For `C`-Lipschitz `ψ` and `M > 0`, the centered function `ψ - ψ 0` and its truncation at
height `M` differ at `z` by at most `(C²/M) z²`. -/
lemma abs_centeredAtZero_sub_truncate_le_sq {C : NNReal} {ψ : ℝ → ℝ}
    (hψ : LipschitzWith C ψ) {M : ℝ} (hM : 0 < M) (z : ℝ) :
    |centeredAtZero ψ z - truncate M (centeredAtZero ψ) z|
      ≤ ((C : ℝ) ^ 2 / M) * z ^ 2 := by
  have hM_nonneg : 0 ≤ M := le_of_lt hM
  -- Write `a = centeredAtZero ψ z`.
  set a : ℝ := centeredAtZero ψ z
  have ha_le : |a| ≤ (C : ℝ) * |z| := by
    simpa [a] using abs_centeredAtZero_le_lipschitz_mul_abs (C := C) (ψ := ψ) hψ z
  by_cases ha_small : |a| ≤ M
  · -- Truncation is exact in `[-M,M]`.
    have ha_le' : -M ≤ a ∧ a ≤ M := by
      simpa [abs_le] using ha_small
    have hmin : min a M = a := min_eq_left ha_le'.2
    have hmax : max (-M) (min a M) = a := by
      simp [hmin, max_eq_right ha_le'.1]
    have : truncate M (centeredAtZero ψ) z = a := by
      simp [truncate, a, hmax]
    -- LHS is zero
    have hR_nonneg : 0 ≤ ((C : ℝ) ^ 2 / M) * z ^ 2 := by
      have : 0 ≤ (C : ℝ) ^ 2 / M := by
        exact div_nonneg (by positivity) (le_of_lt hM)
      exact mul_nonneg this (sq_nonneg z)
    simpa [this, a] using hR_nonneg
  · -- Use `|a - trunc| ≤ |a|`, and bound `|a|` by `(C^2/M) z^2` using `|a| > M`.
    have ha_large : M < |a| := lt_of_not_ge ha_small
    have habs_sub : |a - truncate M (centeredAtZero ψ) z| ≤ |a| := by
      simpa [truncate, a] using (abs_sub_truncate_le M hM_nonneg a)
    -- From `|a| ≤ C|z|` and `M < |a|`, we get `M < C|z|`.
    have hM_lt_Cabs : M < (C : ℝ) * |z| := lt_of_lt_of_le ha_large ha_le
    -- In particular `0 < (C:ℝ) * |z|`, so `C > 0` and `0 < |z|`.
    have hprod_pos : 0 < (C : ℝ) * |z| := lt_trans hM hM_lt_Cabs
    have hz_ne : |z| ≠ 0 := by
      intro hz0
      have : (C : ℝ) * |z| = 0 := by simp [hz0]
      exact (ne_of_gt hprod_pos) this
    have hz_pos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) (Ne.symm hz_ne)
    -- Multiply `M < C|z|` by `|z|` and divide by `M` to get `|z| ≤ (C/M) z^2`.
    have hz_le_sq : |z| ≤ (C : ℝ) / M * z ^ 2 := by
      have hzsq : |z| * |z| = z ^ 2 := by
        -- `|z|^2 = z^2` since `z^2 ≥ 0`.
        calc
          |z| * |z| = |z * z| := by simp [abs_mul]
          _ = |z ^ 2| := by simp [pow_two]
          _ = z ^ 2 := by simp
      have hM_le : M ≤ (C : ℝ) * |z| := le_of_lt hM_lt_Cabs
      have hmul0 : M * |z| ≤ (C : ℝ) * z ^ 2 := by
        -- Multiply `M ≤ C|z|` by `|z| ≥ 0` and rewrite `|z|*|z|` as `z^2`.
        have h := mul_le_mul_of_nonneg_right hM_le (abs_nonneg z)
        calc
          M * |z| ≤ ((C : ℝ) * |z|) * |z| := h
          _ = (C : ℝ) * |z| * |z| := by simp [mul_assoc]
          _ = (C : ℝ) * (|z| * |z|) := by ring
          _ = (C : ℝ) * z ^ 2 := by simp [hzsq]
      have hmul : |z| * M ≤ (C : ℝ) * z ^ 2 := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul0
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hM)
      have hleft : (|z| * M) / M = |z| := by
        have hM_ne : M ≠ 0 := ne_of_gt hM
        field_simp [hM_ne]
      have : |z| ≤ ((C : ℝ) * z ^ 2) / M := by
        simpa [hleft] using hdiv
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    -- Finally `|a| ≤ C|z| ≤ (C^2/M) z^2`.
    have ha_le_sq : |a| ≤ ((C : ℝ) ^ 2 / M) * z ^ 2 := by
      calc
        |a| ≤ (C : ℝ) * |z| := ha_le
        _ ≤ (C : ℝ) * ((C : ℝ) / M * z ^ 2) := by
              gcongr
        _ = ((C : ℝ) ^ 2 / M) * z ^ 2 := by
              simp [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
    exact le_trans habs_sub ha_le_sq

end

end LipschitzTruncation

end Invariance.FKMW
