import Gaussian.Halfspace.MassTransportBound
import Gaussian.NoiseStability.Indicator

/-!
# The trivial norm/noise-sensitivity bound

The bound `‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ 1` for measurable sets `B`, used in the small-`s`
synchronization step of Mossel–Neeman, *Robust optimality of Gaussian noise stability*. The
quantitative halfspace estimate is in `Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Sharp`.
-/

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- A basic `L²` bound for smoothed set indicators: since `P_t 1_B` is `[0,1]`-valued,
the `L²` distance between two such smoothed indicators is at most `1`. -/
lemma l2Dist_ornsteinUhlenbeck'_gaussianIndicator_le_one
    (B : Set (Fin n → ℝ)) (hB_meas : MeasurableSet B) (t s : ℝ) :
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator B))
      (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) ≤ 1 := by
  simp only [l2Dist, gaussianL2Distance']
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hB_int : MeasureTheory.Integrable (gaussianIndicator B) γn :=
    gaussianIndicator_integrable B hB_meas
  have hPt_int : MeasureTheory.Integrable (ornsteinUhlenbeck' n t (gaussianIndicator B)) γn :=
    ornsteinUhlenbeck'_gaussianIndicator_integrable B hB_meas t
  have hPts_int : MeasureTheory.Integrable (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) γn :=
    ornsteinUhlenbeck'_gaussianIndicator_integrable B hB_meas (t + s)
  have hsub_int :
      MeasureTheory.Integrable
        (fun x =>
          ornsteinUhlenbeck' n t (gaussianIndicator B) x -
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) γn :=
    hPt_int.sub hPts_int
  have hsq_int :
      MeasureTheory.Integrable
        (fun x =>
          (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2) γn := by
    refine ⟨?_, ?_⟩
    · -- `AEStronglyMeasurable` is stable under pointwise powers.
      simp only [pow_two]
      change MeasureTheory.AEStronglyMeasurable
        ((fun x =>
          ornsteinUhlenbeck' n t (gaussianIndicator B) x -
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) *
          fun x =>
            ornsteinUhlenbeck' n t (gaussianIndicator B) x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) γn
      exact hsub_int.1.mul hsub_int.1
    · -- The squared difference is a.e. bounded by `1`, hence has finite integral.
      refine MeasureTheory.HasFiniteIntegral.of_bounded (C := (1 : ℝ)) ?_
      filter_upwards with x
      -- `|(f-g)| ≤ 1` implies `‖(f-g)^2‖ ≤ 1`.
      have hPt01 :=
        ornsteinUhlenbeck'_range_01 (n := n) (f := gaussianIndicator B)
          (hf := fun y => gaussianIndicator_range01 (n := n) B y) t x
      have hPts01 :=
        ornsteinUhlenbeck'_range_01 (n := n) (f := gaussianIndicator B)
          (hf := fun y => gaussianIndicator_range01 (n := n) B y) (t + s) x
      have habs : |ornsteinUhlenbeck' n t (gaussianIndicator B) x -
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x| ≤ 1 := by
        refine abs_le.2 ?_
        constructor
        · -- lower bound
          linarith [hPt01.1, hPts01.2]
        · -- upper bound
          linarith [hPt01.2, hPts01.1]
      have hsq :
          (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        (sq_le_sq).2 (by simpa using habs)
      simpa [Real.norm_eq_abs, abs_pow, pow_two] using hsq
  have h_one_int : MeasureTheory.Integrable (fun _x : Fin n → ℝ => (1 : ℝ)) γn :=
    MeasureTheory.integrable_const 1
  have h_integral_le :
      (∫ x, (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ∂γn) ≤
        ∫ _x : Fin n → ℝ, (1 : ℝ) ∂γn := by
    refine MeasureTheory.integral_mono hsq_int h_one_int ?_
    intro x
    have hPt01 :=
      ornsteinUhlenbeck'_range_01 (n := n) (f := gaussianIndicator B)
        (hf := fun y => gaussianIndicator_range01 (n := n) B y) t x
    have hPts01 :=
      ornsteinUhlenbeck'_range_01 (n := n) (f := gaussianIndicator B)
        (hf := fun y => gaussianIndicator_range01 (n := n) B y) (t + s) x
    have habs : |ornsteinUhlenbeck' n t (gaussianIndicator B) x -
          ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x| ≤ 1 := by
      refine abs_le.2 ?_
      constructor
      · -- lower bound
        linarith [hPt01.1, hPts01.2]
      · -- upper bound
        linarith [hPt01.2, hPts01.1]
    have hsq :
        (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      (sq_le_sq).2 (by simpa using habs)
    simpa [one_pow] using hsq
  have h_one : (∫ _x : Fin n → ℝ, (1 : ℝ) ∂γn) = 1 := by
    simp [γn, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have h_integral_le_one :
      (∫ x, (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ∂γn) ≤ 1 := by
    simpa [h_one] using h_integral_le
  -- take square roots
  have h0 :
      0 ≤ ∫ x, (ornsteinUhlenbeck' n t (gaussianIndicator B) x -
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator B) x) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  exact sqrt_le_one_of_nonneg_of_le_one h0 (by simpa [one_pow] using h_integral_le_one)

/--
A weak form of the norm/noise-sensitivity lemma of Mossel–Neeman: for each `t` there is `C > 0`
with `‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ C` for every measurable set `B` and every `s`.

The constant is the trivial `1`. The paper's lemma gives a sharper bound, which is not proved
here; for halfspaces see `l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp_min`.
-/
theorem norm_noise_sens (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : Set (Fin n → ℝ)), MeasurableSet B →
        ∀ (s : ℝ),
        l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator B))
          (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) ≤ C := by
  refine ⟨1, by norm_num, ?_⟩
  intro B hB_meas s
  simpa using l2Dist_ornsteinUhlenbeck'_gaussianIndicator_le_one (n := n) B hB_meas t s

end Gaussian.RobustBorell
