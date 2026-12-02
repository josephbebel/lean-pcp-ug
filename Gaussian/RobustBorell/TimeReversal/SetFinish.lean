import Gaussian.RobustBorell.TimeReversal.Crossflow.Reversal
import Gaussian.RobustBorell.TimeReversal.Integrated
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff
import Gaussian.NoiseStability.Lemmas
import Gaussian.OU.Indicator
import Gaussian.Borell.Common
import Gaussian.OU.Measurable

/-!
# Time reversal for sets from `L²` closeness of the smoothed indicators

Time reversal for a set against a halfspace, from `L²` closeness of the smoothed indicators:
if `A ⊆ ℝⁿ` is measurable, `B` is a halfspace, `t > 0` and

`‖P_t 1_A - P_t 1_B‖₂ ≤ ε`,

then

`γⁿ(A △ B) ≤ 8 * max ε (D(t) * √ε)`, with `D(t) = (e^{2t} - 1)^{1/4}`.

This is Proposition 5.1 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, with
the constant `C = 8` and with the `L¹` distance `E|P_t 1_A - P_t 1_B|` of the paper replaced by
the larger `L²` distance.

Unlike the function-level lemmas of `Gaussian.RobustBorell.TimeReversal.Integrated`, this needs
no layer-cake integration over levels, since both functions are indicators.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-! ## Measurability of halfspaces -/

lemma measurable_linear_halfspace (a : Fin n → ℝ) (b : ℝ) :
    MeasurableSet ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) := by
  exact measurableSet_halfspace_ge' a b

lemma measurableSet_of_IsHalfspace (B : Set (Fin n → ℝ)) (hB : IsHalfspace B) :
    MeasurableSet B := by
  rcases hB with ⟨a, b, rfl⟩
  exact measurable_linear_halfspace (n := n) a b

/-! ## Time reversal for a set against a halfspace -/

/-- If `A` is measurable, `B` is a halfspace, `t > 0` and `‖P_t 1_A - P_t 1_B‖₂ ≤ ε`, then
`γⁿ(A △ B) ≤ 8 max(ε, (e^{2t} - 1)^{1/4} √ε)`. -/
theorem symmDiff_bound_of_l2Dist_smoothed_indicators
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    (t : ℝ) (ht : 0 < t)
    (ε : ℝ)
    (h_close :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤ ε) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 * max ε ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
  classical
  have hB_meas : MeasurableSet B := measurableSet_of_IsHalfspace (n := n) B hB
  have hIndA_meas : Measurable (gaussianIndicator (n := n) A) :=
    Gaussian.measurable_gaussianIndicator (n := n) A hA
  have hIndB_meas : Measurable (gaussianIndicator (n := n) B) :=
    Gaussian.measurable_gaussianIndicator (n := n) B hB_meas

  have hPtA_meas :
      Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A)) :=
    measurable_ornsteinUhlenbeck' (n := n) t (gaussianIndicator (n := n) A) hIndA_meas
  have hPtB_meas :
      Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) :=
    measurable_ornsteinUhlenbeck' (n := n) t (gaussianIndicator (n := n) B) hIndB_meas

  have hPtA01 :
      ∀ x, 0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x ∧
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t
  have hPtB01 :
      ∀ x, 0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x ∧
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := B) t

  have hδ_le :
      l1Dist (n := n)
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
        ≤ ε := by
    have hL1_le_L2 :
        l1Dist (n := n)
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤
          l2Dist (n := n)
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) :=
      gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
        (g := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (h := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
        (hg01 := hPtA01) (hh01 := hPtB01)
        (hg_meas := hPtA_meas) (hh_meas := hPtB_meas)
    exact le_trans hL1_le_L2 h_close

  set δ : ℝ :=
      l1Dist (n := n)
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) with hδ_def

  have hδ_le' : δ ≤ ε := by simpa [hδ_def] using hδ_le
  have hδ0 : 0 ≤ δ := by
    -- `l1Dist` is an integral of an absolute value.
    dsimp [δ, l1Dist, gaussianL1Distance']
    positivity

  have hbase_nonneg : 0 ≤ Real.exp (2 * t) - 1 := by
    have h2t_pos : 0 < 2 * t := by nlinarith [ht]
    have h_exp_gt_one : 1 < Real.exp (2 * t) := by
      simpa using (Real.one_lt_exp_iff.mpr h2t_pos)
    linarith
  have hD_nonneg : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg hbase_nonneg _

  have hsqrt : Real.sqrt δ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hδ_le'

  have hmax :
      max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) ≤
        max ε ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
    refine max_le_max hδ_le' ?_
    exact mul_le_mul_of_nonneg_left hsqrt hD_nonneg

  have hTR :
      gaussianMeasure' n (symmDiff A B) ≤
        8 * max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
    simpa [δ, hδ_def] using (time_reversal_l1_C8 (n := n) (A := A) (B := B) hA hB t ht)

  have h8_nonneg : 0 ≤ (8 : ℝ) := by norm_num
  exact le_trans hTR (mul_le_mul_of_nonneg_left hmax h8_nonneg)

end

end Gaussian.RobustBorell

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The bound of `symmDiff_bound_of_l2Dist_smoothed_indicators` with the constant `8` replaced by
some `C > 0`. -/
theorem symmDiff_bound_of_l2Dist_smoothed_indicators_existsC
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    (t : ℝ) (ht : 0 < t)
    (ε : ℝ)
    (h_close :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤ ε) :
    ∃ C : ℝ, 0 < C ∧
      gaussianMeasure' n (symmDiff A B) ≤
        C * max ε ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
  refine ⟨8, by norm_num, ?_⟩
  simpa using symmDiff_bound_of_l2Dist_smoothed_indicators (n := n)
    (A := A) (B := B) hA hB t ht ε h_close

end

end Gaussian.RobustBorell
