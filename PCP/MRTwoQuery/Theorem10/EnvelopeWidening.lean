import PCP.MRTwoQuery.Theorem10.Statement

/-!
# Widening size and alphabet bounds for the Theorem 10 / Theorem 5 assemblies

Real-arithmetic lemmas for merging several regime-specific Label-Cover bounds into one uniform
bound: raising the hidden constant, the overhead exponent, or the polynomial exponent, and the sum
of two `o(log n)` overheads. They are used by the Theorem 10 assembly
(`theorem10_labelCover_reduction_of_lowRegimeFamily`) and by the Theorem 5 low-regime band
assembly (`PCP.MRTwoQuery.LowRegime.ErrorBands`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

/-- The sum of two `o(logInputSize)` functions is `o(logInputSize)`: apply each side's own
eventual bound at `c / 2` and take the max of the two thresholds. -/
theorem theorem10fa_sublog_add {f g : ℕ → ℝ}
    (hf : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ c * PCP.logInputSize n)
    (hg : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ c * PCP.logInputSize n) :
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n + g n ≤ c * PCP.logInputSize n := by
  intro c hc
  obtain ⟨N1, hN1⟩ := hf (c / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := hg (c / 2) (by linarith)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  linarith

/-- Widen a size bound `V ≤ nR * 2 ^ oSmall` (no polynomial `1/ε` factor) to
`V ≤ C * nR * 2 ^ oBig * x ^ p`, for `oSmall ≤ oBig`, `1 ≤ C`, `0 ≤ p` and `1 ≤ x`. -/
theorem theorem10fa_widen_size_zero_to_poly {nR V oSmall oBig x C p : ℝ} (hnR : 0 ≤ nR)
    (ho : oSmall ≤ oBig) (hC : 1 ≤ C) (hp : 0 ≤ p) (hx1 : 1 ≤ x)
    (hV : V ≤ nR * Real.rpow 2 oSmall) :
    V ≤ C * nR * Real.rpow 2 oBig * Real.rpow x p := by
  have hpow2 : Real.rpow 2 oSmall ≤ Real.rpow 2 oBig :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ho
  have hbase : nR * Real.rpow 2 oSmall ≤ nR * Real.rpow 2 oBig :=
    mul_le_mul_of_nonneg_left hpow2 hnR
  have hxpow : 1 ≤ Real.rpow x p := Real.one_le_rpow hx1 hp
  have hC_nonneg : 0 ≤ C := le_trans zero_le_one hC
  have hbig_nonneg : 0 ≤ nR * Real.rpow 2 oBig :=
    mul_nonneg hnR (Real.rpow_nonneg (by norm_num) _)
  have hCbig_nonneg : 0 ≤ C * nR * Real.rpow 2 oBig :=
    mul_nonneg (mul_nonneg hC_nonneg hnR) (Real.rpow_nonneg (by norm_num) _)
  calc V ≤ nR * Real.rpow 2 oSmall := hV
    _ ≤ nR * Real.rpow 2 oBig := hbase
    _ = 1 * (nR * Real.rpow 2 oBig) := (one_mul _).symm
    _ ≤ C * (nR * Real.rpow 2 oBig) := mul_le_mul_of_nonneg_right hC hbig_nonneg
    _ = C * nR * Real.rpow 2 oBig := by ring
    _ = C * nR * Real.rpow 2 oBig * 1 := (mul_one _).symm
    _ ≤ C * nR * Real.rpow 2 oBig * Real.rpow x p :=
      mul_le_mul_of_nonneg_left hxpow hCbig_nonneg

/-- Widen a low-regime polynomial size bound by increasing the hidden constant and the overhead.
The polynomial exponent is unchanged. -/
theorem theorem10fa_widen_size_poly {nR V oSmall oBig x Csmall Cbig p : ℝ} (hnR : 0 ≤ nR)
    (ho : oSmall ≤ oBig) (hCle : Csmall ≤ Cbig) (hCsmall : 0 ≤ Csmall) (hx1 : 1 ≤ x)
    (hV : V ≤ Csmall * nR * Real.rpow 2 oSmall * Real.rpow x p) :
    V ≤ Cbig * nR * Real.rpow 2 oBig * Real.rpow x p := by
  have hpow2 : Real.rpow 2 oSmall ≤ Real.rpow 2 oBig :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ho
  have hxpow_nonneg : 0 ≤ Real.rpow x p := Real.rpow_nonneg (by linarith) _
  have hCn_nonneg : 0 ≤ Csmall * nR := mul_nonneg hCsmall hnR
  have hstep_overhead :
      Csmall * nR * Real.rpow 2 oSmall ≤ Csmall * nR * Real.rpow 2 oBig :=
    mul_le_mul_of_nonneg_left hpow2 hCn_nonneg
  have hbase_nonneg : 0 ≤ nR * Real.rpow 2 oBig :=
    mul_nonneg hnR (Real.rpow_nonneg (by norm_num) _)
  have hstep_const :
      Csmall * nR * Real.rpow 2 oBig ≤ Cbig * nR * Real.rpow 2 oBig := by
    calc Csmall * nR * Real.rpow 2 oBig
        = Csmall * (nR * Real.rpow 2 oBig) := by ring
      _ ≤ Cbig * (nR * Real.rpow 2 oBig) :=
        mul_le_mul_of_nonneg_right hCle hbase_nonneg
      _ = Cbig * nR * Real.rpow 2 oBig := by ring
  calc V ≤ Csmall * nR * Real.rpow 2 oSmall * Real.rpow x p := hV
    _ ≤ Csmall * nR * Real.rpow 2 oBig * Real.rpow x p :=
      mul_le_mul_of_nonneg_right hstep_overhead hxpow_nonneg
    _ ≤ Cbig * nR * Real.rpow 2 oBig * Real.rpow x p :=
      mul_le_mul_of_nonneg_right hstep_const hxpow_nonneg

/-- Widen a polynomial size bound in the constant, the overhead **and** the polynomial exponent.
This is `theorem10fa_widen_size_poly` followed by monotonicity of `x ^ ·` at base `x ≥ 1`; it is
what merging two regime-specific envelopes with different `size_p` needs. -/
theorem theorem10fa_widen_size_poly_exp
    {nR V oSmall oBig x Csmall Cbig psmall pbig : ℝ} (hnR : 0 ≤ nR)
    (ho : oSmall ≤ oBig) (hCle : Csmall ≤ Cbig) (hCsmall : 0 ≤ Csmall) (hx1 : 1 ≤ x)
    (hple : psmall ≤ pbig)
    (hV : V ≤ Csmall * nR * Real.rpow 2 oSmall * Real.rpow x psmall) :
    V ≤ Cbig * nR * Real.rpow 2 oBig * Real.rpow x pbig := by
  have hstep := theorem10fa_widen_size_poly hnR ho hCle hCsmall hx1 hV
  have hbig_nonneg : 0 ≤ Cbig * nR * Real.rpow 2 oBig :=
    mul_nonneg (mul_nonneg (le_trans hCsmall hCle) hnR) (Real.rpow_nonneg (by norm_num) _)
  exact le_trans hstep
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hple) hbig_nonneg)

/-- Widen a left-alphabet bound `V ≤ Csmall * x ^ psmall` (for `x ≥ 1`) up to `V ≤ Cbig * x ^ pbig`,
given `Csmall ≤ Cbig`, `psmall ≤ pbig`, and `0 ≤ Cbig`. -/
theorem theorem10fa_widen_leftAlphabet {V x Csmall psmall Cbig pbig : ℝ} (hx1 : 1 ≤ x)
    (hCle : Csmall ≤ Cbig) (hple : psmall ≤ pbig) (hCbig : 0 ≤ Cbig)
    (hV : V ≤ Csmall * Real.rpow x psmall) :
    V ≤ Cbig * Real.rpow x pbig := by
  have hpow : Real.rpow x psmall ≤ Real.rpow x pbig := Real.rpow_le_rpow_of_exponent_le hx1 hple
  have hxp_nonneg : 0 ≤ Real.rpow x psmall := Real.rpow_nonneg (by linarith) _
  calc V ≤ Csmall * Real.rpow x psmall := hV
    _ ≤ Cbig * Real.rpow x psmall := mul_le_mul_of_nonneg_right hCle hxp_nonneg
    _ ≤ Cbig * Real.rpow x pbig := mul_le_mul_of_nonneg_left hpow hCbig

/-- Widen a right-alphabet bound `V ≤ Csmall * z` (for `z ≥ 0`) up to `V ≤ Cbig * z`, given
`Csmall ≤ Cbig`. -/
theorem theorem10fa_widen_rightAlphabet {V z Csmall Cbig : ℝ} (hz : 0 ≤ z) (hCle : Csmall ≤ Cbig)
    (hV : V ≤ Csmall * z) : V ≤ Cbig * z :=
  le_trans hV (mul_le_mul_of_nonneg_right hCle hz)
/-- `1 ≤ inverseErrorScale (ε n)` whenever `0 < ε n < 1`: the base needed for
`theorem10fa_widen_leftAlphabet`'s monotonicity-in-exponent step. -/
theorem theorem10fa_inverseErrorScale_ge_one {x : ℝ} (hx_pos : 0 < x) (hx_lt1 : x < 1) :
    (1 : ℝ) ≤ PCP.inverseErrorScale x := by
  unfold PCP.inverseErrorScale
  rw [le_div_iff₀ hx_pos]
  nlinarith

/-- `errorLogScale (ε n) > Real.log 2` whenever `0 < ε n`: used to dominate the fallback's fixed
`logNatSize 1 = Real.log 2` right-alphabet bound. -/
theorem theorem10fa_errorLogScale_gt_log2 {x : ℝ} (hx_pos : 0 < x) :
    Real.log 2 < errorLogScale x := by
  unfold errorLogScale PCP.inverseErrorScale
  apply Real.log_lt_log (by norm_num)
  have : (0 : ℝ) < 1 / x := by positivity
  linarith

/-- `errorLogScale (ε n) ≥ 0` whenever `0 < ε n`: needed as the nonnegativity side-condition for
`theorem10fa_widen_rightAlphabet`. -/
theorem theorem10fa_errorLogScale_nonneg {x : ℝ} (hx_pos : 0 < x) : 0 ≤ errorLogScale x :=
  le_of_lt (lt_trans (Real.log_pos (by norm_num)) (theorem10fa_errorLogScale_gt_log2 hx_pos))

end

end
end PCP.MRTwoQuery
