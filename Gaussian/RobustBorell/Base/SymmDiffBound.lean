import Gaussian.RobustBorell.TimeReversal.Crossflow.Reversal
import Gaussian.Perimeter.Coarea.LayerCake

/-!
# Superlevel symmetric-difference bound from per-level time reversal

If, for every level `u ∈ (0,1]`, the Ornstein–Uhlenbeck smoothings of `1_{f > u}` and of a
halfspace indicator `1_B` are `η`-close in `L¹`, then the time-reversal bound gives
`γ({f > u} △ B) ≤ C0 * max η ((e^{2t} - 1)^{1/4} * sqrt η)` for every such level.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- If for every level `u ∈ (0,1]` the smoothings `P_t 1_{f > u}` and `P_t 1_B` of the superlevel
set and of the halfspace `B` are within `η` in `L¹`, then there is `C0 > 0` (namely `8`) with
`γ({f > u} △ B) ≤ C0 * max η ((e^{2t} - 1)^{1/4} * sqrt η)` for every such level. The proof
applies the time-reversal bound `time_reversal_l1_C8` at each level. -/
lemma superlevel_symmDiff_bound_of_perlevel_l1Dist
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (B : Set (Fin n → ℝ))
    (hB : IsHalfspace B)
    (t : ℝ) (ht : 0 < t)
    (η : ℝ)
    (hδ :
      ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (superlevelSet (n := n) f u)))
              (ornsteinUhlenbeck' n t (gaussianIndicator B)) ≤ η) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ≤
          C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
  refine ⟨8, by norm_num, ?_⟩
  intro u hu
  have hAu_meas : MeasurableSet (superlevelSet (n := n) f u) :=
    measurableSet_superlevelSet (n := n) hf_meas u
  have hTR :=
    time_reversal_l1_C8 (n := n) (A := superlevelSet (n := n) f u) (B := B) hAu_meas hB t ht

  have hδu_le : l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (superlevelSet (n := n) f u)))
      (ornsteinUhlenbeck' n t (gaussianIndicator B)) ≤ η :=
    hδ u hu

  set δu : ℝ :=
      l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator B)) with hδu_def

  have hδu_le' : δu ≤ η := by simpa [hδu_def] using hδu_le

  have hbase_nonneg : 0 ≤ Real.exp (2 * t) - 1 := by
    have h2t_pos : 0 < 2 * t := by nlinarith [ht]
    have h_exp_gt_one : 1 < Real.exp (2 * t) := by
      simpa using (Real.one_lt_exp_iff.mpr h2t_pos)
    linarith
  have hD_nonneg : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg hbase_nonneg _

  have hsqrt : Real.sqrt δu ≤ Real.sqrt η := by
    exact Real.sqrt_le_sqrt hδu_le'

  have hmax :
      max δu ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δu) ≤
        max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
    refine max_le_max hδu_le' ?_
    exact mul_le_mul_of_nonneg_left hsqrt hD_nonneg

  have h8_nonneg : 0 ≤ (8 : ℝ) := by norm_num

  -- Replace the `max` term from `time_reversal_l1_C8` using `hmax`.
  have hTR' :
      gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ≤
        8 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
    -- Rewrite `hTR` in terms of `δu` so that `hmax` applies.
    have hTRδ :
        gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ≤
          8 * max δu ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δu) := by
      simpa [δu, hδu_def] using hTR
    exact le_trans hTRδ (mul_le_mul_of_nonneg_left hmax h8_nonneg)

  simpa [mul_assoc] using hTR'

end Gaussian.RobustBorell
