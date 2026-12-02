import Gaussian.RobustBorell.TimeReversal.SmallS.NormNoise
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.BoundByS

/-!
# Uniform bounds for time-reversal constants on compact time windows

In the final step of the Mossel–Neeman argument, the time-reversal constants are needed only
for times `t` in a compact interval bounded away from `0` (determined by the fixed window of
correlations `ρ`).

For `t ∈ [tMin, tMax]` with `tMin > 0`, this module bounds

* `norm_noise_sens_paper_C t` (`norm_noise_sens_paper_C_le_of_mem_Icc`), and
* `small_s_synchronization_paper_C t` (`small_s_synchronization_paper_C_le_of_mem_Icc`)

by expressions in `tMin` and `tMax`, using that `k_t`, `FppUb` and `t ↦ 2/(1 - e^{-2t})` are
antitone on `t > 0`.
-/

namespace Gaussian.RobustBorell

open Real

noncomputable section

namespace BorellTexUniform

/-- For `t ∈ [tMin, tMax]` with `tMin > 0`, `norm_noise_sens_paper_C t` is at most the same
expression with `k_t (t+1)` replaced by `k_t (tMax+1)` and `2t` by `2 tMin` elsewhere. -/
lemma norm_noise_sens_paper_C_le_of_mem_Icc
    {t tMin tMax : ℝ}
    (htMin : 0 < tMin)
    (ht_mem : t ∈ Set.Icc tMin tMax) :
    norm_noise_sens_paper_C t ≤
      max
        (max
          ((2 * Real.pi) / k_t (tMax + 1))
          ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1))))
        (2 / (1 - Real.exp (-2 * tMin))) := by
  have ht_pos : 0 < t := lt_of_lt_of_le htMin ht_mem.1
  have ht1_pos : 0 < t + 1 := by linarith
  have htMax1_pos : 0 < tMax + 1 := by
    have htMax_pos : 0 < tMax := by
      have htMin_le_tMax : tMin ≤ tMax := le_trans ht_mem.1 ht_mem.2
      exact lt_of_lt_of_le htMin htMin_le_tMax
    linarith

  have hk_le : k_t (tMax + 1) ≤ k_t (t + 1) := by
    have ht_mem' : t + 1 ∈ Set.Ioi (0 : ℝ) := by
      simpa [Set.mem_Ioi] using ht1_pos
    have htMax_mem' : tMax + 1 ∈ Set.Ioi (0 : ℝ) := by
      simpa [Set.mem_Ioi] using htMax1_pos
    have hle : t + 1 ≤ tMax + 1 := by linarith [ht_mem.2]
    -- `k_t` is antitone on positive times.
    exact k_t_antitoneOn_Ioi ht_mem' htMax_mem' hle

  have hk_pos : 0 < k_t (t + 1) := k_t_pos (t + 1) ht1_pos
  have hkMax_pos : 0 < k_t (tMax + 1) := k_t_pos (tMax + 1) htMax1_pos

  have hterm1 :
      (2 * Real.pi) / k_t (t + 1) ≤ (2 * Real.pi) / k_t (tMax + 1) := by
    have h2pi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
    -- Invert (`k_t (tMax+1) ≤ k_t (t+1)`).
    have hle_one_div : (1 / k_t (t + 1)) ≤ (1 / k_t (tMax + 1)) := by
      exact one_div_le_one_div_of_le hkMax_pos hk_le
    -- Multiply by `2π > 0`.
    simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hle_one_div h2pi_pos.le

  have hFpp_le :
      NormNoiseSensPaper.FppUb (2 * t) ≤ NormNoiseSensPaper.FppUb (2 * tMin) := by
    have ht2_mem : (2 * t) ∈ Set.Ioi (0 : ℝ) := by
      have : 0 < 2 * t := by nlinarith [ht_pos]
      simpa [Set.mem_Ioi] using this
    have htMin2_mem : (2 * tMin) ∈ Set.Ioi (0 : ℝ) := by
      have : 0 < 2 * tMin := by nlinarith [htMin]
      simpa [Set.mem_Ioi] using this
    have hle : (2 * tMin) ≤ (2 * t) := by nlinarith [ht_mem.1]
    -- `FppUb` is antitone on positive times.
    exact NormNoiseSensPaper.FppUb_antitoneOn_Ioi htMin2_mem ht2_mem hle

  have hterm2 :
      (Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t))) * ((2 * Real.pi) / k_t (t + 1)) ≤
        (Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1)) := by
    have hsqrt_le :
        Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t)) ≤
          Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin)) := by
      refine Real.sqrt_le_sqrt ?_
      have : 0 ≤ (2 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_left hFpp_le this
    have hterm1' :
        ((2 * Real.pi) / k_t (t + 1)) ≤ ((2 * Real.pi) / k_t (tMax + 1)) := hterm1
    have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t)) := by
      exact Real.sqrt_nonneg _
    exact mul_le_mul hsqrt_le hterm1' (by positivity) (by positivity)

  have hexp_term :
      2 / (1 - Real.exp (-2 * t)) ≤ 2 / (1 - Real.exp (-2 * tMin)) := by
    have hden_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos t ht_pos
    have hdenMin_pos : 0 < 1 - Real.exp (-2 * tMin) := one_sub_exp_neg_two_t_pos tMin htMin
    have hden_le : (1 - Real.exp (-2 * tMin)) ≤ (1 - Real.exp (-2 * t)) := by
      have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-2 * tMin) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [ht_mem.1]
      linarith
    have hle_one_div :
        (1 / (1 - Real.exp (-2 * t))) ≤ (1 / (1 - Real.exp (-2 * tMin))) := by
      exact one_div_le_one_div_of_le hdenMin_pos hden_le
    have h2_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hle_one_div h2_nonneg

  -- Combine by max-dominance.
  have hle1 : (2 * Real.pi) / k_t (t + 1) ≤
      max
        (max
          ((2 * Real.pi) / k_t (tMax + 1))
          ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1))))
        (2 / (1 - Real.exp (-2 * tMin))) := by
    exact le_trans hterm1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hle2 : (Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * t))) * ((2 * Real.pi) / k_t (t + 1)) ≤
      max
        (max
          ((2 * Real.pi) / k_t (tMax + 1))
          ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1))))
        (2 / (1 - Real.exp (-2 * tMin))) := by
    exact le_trans hterm2 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hle3 : (2 / (1 - Real.exp (-2 * t))) ≤
      max
        (max
          ((2 * Real.pi) / k_t (tMax + 1))
          ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1))))
        (2 / (1 - Real.exp (-2 * tMin))) := by
    exact le_trans hexp_term (le_max_right _ _)

  -- Unfold `norm_noise_sens_paper_C` and bound termwise using `max_le_iff`.
  dsimp [norm_noise_sens_paper_C]
  refine (max_le_iff.2 ?_)
  refine ⟨?_, hle3⟩
  refine (max_le_iff.2 ?_)
  exact ⟨hle1, hle2⟩

/-- For `t ∈ [tMin, tMax]` with `tMin > 0`, `small_s_synchronization_paper_C t` is at most
`max 4 (4 M + 4)`, with `M` the bound of `norm_noise_sens_paper_C_le_of_mem_Icc`. -/
lemma small_s_synchronization_paper_C_le_of_mem_Icc
    {t tMin tMax : ℝ}
    (htMin : 0 < tMin)
    (ht_mem : t ∈ Set.Icc tMin tMax) :
    small_s_synchronization_paper_C t ≤
      max 4 (4 *
        (max
          (max
            ((2 * Real.pi) / k_t (tMax + 1))
            ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1))))
          (2 / (1 - Real.exp (-2 * tMin)))) + 4) := by
  have hC :
      norm_noise_sens_paper_C t ≤
        max
          (max
            ((2 * Real.pi) / k_t (tMax + 1))
            ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1))))
          (2 / (1 - Real.exp (-2 * tMin))) :=
    norm_noise_sens_paper_C_le_of_mem_Icc (t := t) (tMin := tMin) (tMax := tMax) htMin ht_mem
  dsimp [small_s_synchronization_paper_C]
  refine max_le_max (le_rfl) ?_
  have : 4 * norm_noise_sens_paper_C t + 4 ≤
      4 *
        (max
          (max
            ((2 * Real.pi) / k_t (tMax + 1))
            ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * tMin))) * ((2 * Real.pi) / k_t (tMax + 1))))
          (2 / (1 - Real.exp (-2 * tMin)))) + 4 := by
    nlinarith
  exact this

end BorellTexUniform

end

end Gaussian.RobustBorell
