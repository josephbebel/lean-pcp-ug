import Gaussian.RobustBorell.SmoothedHalfspace.ThresholdFromMeasureGap
import Gaussian.RobustBorell.Halfspace.OUThresholdLipschitz
import Gaussian.RobustBorell.SmoothedHalfspace.MeanMatched

/-!
# Linear mean-matching for halfspaces after OU smoothing (Gaussian `L²`)

At the end of the argument of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, a
halfspace threshold is adjusted to match a prescribed Gaussian volume `μ`. At positive time
`t > 0`, Ornstein–Uhlenbeck (OU) smoothing makes halfspace indicators Lipschitz in the threshold,
and the threshold is Lipschitz in the measure gap. Combining the two gives mean-matching bounds
in Gaussian `L²` that are linear in the measure gap `E` (no square root): near volume `1/2`, for
small gaps around a general `μ ∈ (0,1)`, and for all gaps.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BorellTexUniform

/-- If a normalized halfspace has measure within `E < 1/8` of `1/2`, then after OU smoothing at
positive time `t` it is `L²`-close to the `1/2`-halfspace (threshold `0`), with a bound linear in
`E`. -/
lemma gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_to_half_le_of_gap_lt_one_eighth
    (a : Fin n → ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1)
    (t : ℝ) (ht : 0 < t) (b E : ℝ)
    (hgap : |gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) - (1 / 2 : ℝ)| ≤ E)
    (hE_lt : E < (1 / 8 : ℝ)) :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ 0})) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) * (8 * E) := by
  have hgap' :
      |gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) - (2⁻¹ : ℝ)| ≤ E := by
    have hhalf : (1 / 2 : ℝ) = (2⁻¹ : ℝ) := by norm_num
    simpa [hhalf] using hgap
  have hb : |b| ≤ 8 * E :=
    abs_halfspace_threshold_le_eight_mul_abs_measure_gap_of_lt_one_eighth
      (n := n) (a := a) ha_norm (b := b) (E := E) hgap' hE_lt
  have hL2 :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ 0})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) * |b - 0| :=
    gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_le_of_normalized
      (n := n) (a := a) ha_norm (t := t) ht (b₁ := b) (b₂ := 0)
  have hb0 : |b - 0| = |b| := by simp
  have hL2' :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ 0})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) * (8 * E) := by
    -- Apply the threshold-Lipschitz bound and then multiply by the threshold-from-gap estimate.
    refine le_trans (by simpa [hb0] using hL2) ?_
    have hfac_nonneg :
        0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) := by
      refine mul_nonneg ?_ ?_
      · exact inv_nonneg.2 (Real.sqrt_nonneg _)
      · exact one_div_nonneg.2 (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left hb hfac_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  simpa [mul_assoc, mul_left_comm, mul_comm] using hL2'

/-- If a normalized halfspace `{⟨a, x⟩ ≥ b}` has Gaussian measure within
`E ≤ min μ (1 - μ) / 2` of `μ ∈ (0,1)`, then at time `t > 0` its OU smoothing is within
`(1 - e^{-2t})^{-1/2} · exp(q² / 2) · E` in `L²` of the smoothed mean-matched halfspace
`{⟨a, x⟩ ≥ meanMatchedThreshold a μ}`, where `q = max |Φ⁻¹(1 - μ - E)| |Φ⁻¹(1 - μ + E)|`. -/
lemma gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_to_meanMatched_le_of_gap_small
    (a : Fin n → ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1)
    (t : ℝ) (ht : 0 < t) (b μ E : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hE_nonneg : 0 ≤ E)
    (hE_small : E ≤ min μ (1 - μ) / 2)
    (hgap : |gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) - μ| ≤ E) :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n t
          (gaussianIndicator
            {x : Rn(n) |
              ∑ i : Fin n, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ})) ≤
      (1 / Real.sqrt (1 - Real.exp (-2 * t))) *
        Real.exp
          ((max
              |stdNormalQuantile (1 - μ - E)|
              |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2) * E := by
  have hthresh :
      |b - Section6.meanMatchedThreshold (n := n) a μ| ≤
        (Real.sqrt (2 * Real.pi) *
          Real.exp
            ((max
                |stdNormalQuantile (1 - μ - E)|
                |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2)) * E :=
    abs_halfspace_threshold_sub_meanMatched_le_of_gap_small
      (n := n) (a := a) ha_norm (b := b) (μ := μ) (E := E)
      hμ0 hμ1 hE_nonneg hE_small hgap
  have hL2 :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}))
          (ornsteinUhlenbeck' n t
            (gaussianIndicator
              {x : Rn(n) |
                ∑ i : Fin n, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * t))) *
          |b - Section6.meanMatchedThreshold (n := n) a μ| := by
    simpa using
      gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_le_of_normalized
        (n := n) (a := a) ha_norm (t := t) ht
        (b₁ := b) (b₂ := Section6.meanMatchedThreshold (n := n) a μ)
  refine le_trans hL2 ?_
  have hfac_nonneg :
      0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) := by
    refine mul_nonneg ?_ ?_
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · exact one_div_nonneg.2 (Real.sqrt_nonneg _)
  have hmul :=
    mul_le_mul_of_nonneg_left hthresh hfac_nonneg
  have hcancel :
      (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * t))) *
          ((Real.sqrt (2 * Real.pi) *
            Real.exp
              ((max
                  |stdNormalQuantile (1 - μ - E)|
                  |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2)) * E) =
        (1 / Real.sqrt (1 - Real.exp (-2 * t))) *
          Real.exp
            ((max
                |stdNormalQuantile (1 - μ - E)|
                |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2) * E := by
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by
      positivity
    field_simp [hsqrt_ne]
  exact hcancel ▸ hmul

/-- The mean-matching bound for every gap `E ≥ 0`: the `L²` distance between the OU smoothings of
`{⟨a, x⟩ ≥ b}` and of the mean-matched halfspace is at most
`max ((1 - e^{-2t})^{-1/2} · exp(q² / 2)) (2 / min μ (1 - μ)) · E`, with `q` as in
`gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_to_meanMatched_le_of_gap_small`. -/
lemma gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_to_meanMatched_le_of_gap
    (a : Fin n → ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1)
    (t : ℝ) (ht : 0 < t) (b μ E : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hE_nonneg : 0 ≤ E)
    (hgap : |gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) - μ| ≤ E) :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t (gaussianIndicator {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n t
          (gaussianIndicator
            {x : Rn(n) |
              ∑ i : Fin n, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ})) ≤
      max
        ((1 / Real.sqrt (1 - Real.exp (-2 * t))) *
          Real.exp
            ((max
                |stdNormalQuantile (1 - μ - E)|
                |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2))
        (2 / min μ (1 - μ)) * E := by
  by_cases hsmall : E ≤ min μ (1 - μ) / 2
  · refine le_trans
        (gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_to_meanMatched_le_of_gap_small
          (n := n) (a := a) ha_norm (t := t) ht (b := b) (μ := μ) (E := E)
          hμ0 hμ1 hE_nonneg hsmall hgap) ?_
    gcongr
    exact le_max_left _ _
  · have hle1 :
        l2Dist (ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ b}))
          (ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n)
              {x : Fin n → ℝ | ∑ i, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ})) ≤ 1 := by
      refine gaussianL2Distance'_le_one_of_range01 (n := n)
        (g := ornsteinUhlenbeck' n t
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ b}))
        (h := ornsteinUhlenbeck' n t
          (gaussianIndicator (n := n)
            {x : Fin n → ℝ | ∑ i, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ}))
        (hg01 := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n)
          (A := {x : Fin n → ℝ | ∑ i, a i * x i ≥ b}) t)
        (hh01 := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n)
          (A := {x : Fin n → ℝ | ∑ i, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ}) t)
        (hg_meas := by
          have hmeas_b :
              MeasurableSet {x : Fin n → ℝ | ∑ i, a i * x i ≥ b} := by
            let f : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
            have hf : Continuous f := by
              fun_prop
            simpa [f, Set.preimage, Set.Ici, ge_iff_le] using
              (isClosed_Ici.measurableSet.preimage hf.measurable)
          exact measurable_ornsteinUhlenbeck' (n := n) (t := t)
            (f := gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ b})
            (measurable_gaussianIndicator (n := n)
              {x : Fin n → ℝ | ∑ i, a i * x i ≥ b}
              hmeas_b))
        (hh_meas := by
          have hmeas_match :
              MeasurableSet
                {x : Fin n → ℝ | ∑ i, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ} := by
            let f : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
            have hf : Continuous f := by
              fun_prop
            simpa [f, Set.preimage, Set.Ici, ge_iff_le] using
              (isClosed_Ici.measurableSet.preimage hf.measurable)
          exact measurable_ornsteinUhlenbeck' (n := n) (t := t)
            (f := gaussianIndicator (n := n)
              {x : Fin n → ℝ | ∑ i, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ})
            (measurable_gaussianIndicator (n := n)
              {x : Fin n → ℝ | ∑ i, a i * x i ≥ Section6.meanMatchedThreshold (n := n) a μ}
              hmeas_match))
    have hmin_pos : 0 < min μ (1 - μ) := by
      refine lt_min hμ0 ?_
      linarith
    have hsmall_ge : min μ (1 - μ) / 2 ≤ E := le_of_not_ge hsmall
    have h1_le :
        (1 : ℝ) ≤ (2 / min μ (1 - μ)) * E := by
      have hmul :
          1 ≤ (2 / min μ (1 - μ)) * (min μ (1 - μ) / 2) := by
        have hmin_ne : min μ (1 - μ) ≠ 0 := ne_of_gt hmin_pos
        field_simp [hmin_ne]
        exact le_rfl
      have hmono :
          (2 / min μ (1 - μ)) * (min μ (1 - μ) / 2) ≤
            (2 / min μ (1 - μ)) * E := by
        exact mul_le_mul_of_nonneg_left hsmall_ge (by positivity)
      exact le_trans hmul hmono
    have hcoeff_le :
        (2 / min μ (1 - μ)) ≤
          max
            ((1 / Real.sqrt (1 - Real.exp (-2 * t))) *
              Real.exp
                ((max
                    |stdNormalQuantile (1 - μ - E)|
                    |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2))
            (2 / min μ (1 - μ)) := by
      exact le_max_right _ _
    have hmax_ge :
        (2 / min μ (1 - μ)) * E ≤
          max
            ((1 / Real.sqrt (1 - Real.exp (-2 * t))) *
              Real.exp
                ((max
                    |stdNormalQuantile (1 - μ - E)|
                    |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2))
            (2 / min μ (1 - μ)) * E := by
      exact mul_le_mul_of_nonneg_right hcoeff_le hE_nonneg
    exact le_trans hle1 (le_trans h1_le hmax_ge)

end BorellTexUniform

end

end Gaussian.RobustBorell
