import Mathlib.Analysis.Complex.ExponentialBounds
import Invariance.Mossel.MIST.Theorem
import Invariance.Mossel.SmoothedTruncation.PowerLaw

/-!
# Paper cutoff versus smoothed-theorem cutoff

The low-influence assumption in Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of
functions*, is stated at degree `⌊log(1/τ) log(1/α)⌋`. The smoothed theorem uses the degree
`⌊c log(1/τ) / K⌋`. In the Majority Is Stablest (MIST) application `K = log(1/α)`, after
shrinking the smoothed-theorem exponent constant if necessary. This file proves that scalar
comparison.
-/

namespace Invariance.Mossel

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

/--
For `0 < α ≤ 1/2`, the range of atom masses in Mossel's Theorem 6.3, the fixed smoothed-theorem
cutoff constant `1/6` is at most `log(1/α)^2`, so it is small enough for the paper's low-degree
cutoff.
-/
theorem one_six_le_log_inv_sq_of_le_half
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) :
    (1 / 6 : ℝ) ≤ (Real.log (1 / α)) ^ (2 : ℕ) := by
  have htwo_le_inv : (2 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have hlog_mono : Real.log 2 ≤ Real.log (1 / α) :=
    Real.log_le_log (by norm_num) htwo_le_inv
  have hlog_two_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    exact le_of_lt
      (lt_trans (by norm_num : (1 / 2 : ℝ) < 0.6931471803)
        Real.log_two_gt_d9)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log (1 / α) :=
    hlog_two_half.trans hlog_mono
  nlinarith [sq_nonneg (Real.log (1 / α) - 1 / 2)]

/--
The paper cutoff dominates the smoothed-theorem cutoff when
`K = log(1/α)` and the smoothed-theorem exponent constant has been chosen no
larger than `log(1/α)^2`.
-/
theorem smoothedTruncationPowerDegree_le_mistPaperLowDegreeCutoff
    {α τ c : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ)
    (hτhalf : τ < 1 / 2)
    (hc : c ≤ (Real.log (1 / α)) ^ (2 : ℕ)) :
    smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
      ≤ mistPaperLowDegreeCutoff α τ := by
  let K : ℝ := Real.log (1 / α)
  let T : ℝ := Real.log (1 / τ)
  have hKpos : 0 < K := by
    have htwo_le_inv : (2 : ℝ) ≤ 1 / α := by
      rw [le_div_iff₀ hα0]
      nlinarith
    have hone_lt_inv : (1 : ℝ) < 1 / α := by
      nlinarith
    dsimp [K]
    exact Real.log_pos hone_lt_inv
  have hTpos : 0 < T := by
    have hτlt1 : τ < 1 := by linarith
    have hone_lt_inv : (1 : ℝ) < 1 / τ :=
      one_lt_one_div hτ0 hτlt1
    dsimp [T]
    exact Real.log_pos hone_lt_inv
  have hmain : c * T / K ≤ T * K := by
    rw [div_le_iff₀ hKpos]
    have hcK : c ≤ K * K := by
      simpa [K, pow_two] using hc
    nlinarith [mul_le_mul_of_nonneg_left hcK hTpos.le]
  simpa [smoothedTruncationPowerDegree, mistPaperLowDegreeCutoff, K, T,
    mul_comm, mul_left_comm, mul_assoc] using Nat.floor_mono hmain

/--
Specialization of the cutoff comparison to the fixed `1/6` constant used by
the scalar smoothing optimization.
-/
theorem smoothedTruncationPowerDegree_oneSix_le_mistPaperLowDegreeCutoff
    {α τ : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ)
    (hτhalf : τ < 1 / 2) :
    smoothedTruncationPowerDegree (1 / 6) (Real.log (1 / α)) τ
      ≤ mistPaperLowDegreeCutoff α τ :=
  smoothedTruncationPowerDegree_le_mistPaperLowDegreeCutoff
    hα0 hαhalf hτ0 hτhalf
    (one_six_le_log_inv_sq_of_le_half hα0 hαhalf)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
