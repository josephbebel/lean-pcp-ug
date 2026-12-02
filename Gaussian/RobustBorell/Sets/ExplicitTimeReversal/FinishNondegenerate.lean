import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Basics
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Helpers
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Payload

/-!
# The time-reversal witness from an `L²` bound for a halfspace

Given a halfspace `B` with `γ(B) = γ(A)`, a shift `s ≥ 0` and the bound
`‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ εcloseTR` at the base time `t = -log ρ`, this file produces the
time-reversal witness. For `s = 0` it uses the same-time bound on `γ(A △ B)`
(`symmDiff_bound_same_time_of_closeTR`, Proposition 5.1 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*); for `s > 0` it uses the small-`s` bound
(`smallS_symmDiff_bound_of_section6TargetHalfspace`, Proposition 5.3), which also needs the noise
stability deficit `δ` of `A`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- `ExplicitTimeReversalWitnessOfMean A μ ρ α t₀ η δ` for a measurable `A` with
`γ(A) = μ ∈ (0,1)` and noise stability at least `J(μ, μ; ρ) - δ`, from a halfspace
`B = {x | ⟪a, x⟫ ≥ b}` with `γ(B) = μ`, a shift `s ≥ 0`, and
`‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ εcloseTR` at `t = section6_paperBaseTime ρ`. The witness is the first
case if `s = 0` and the second if `s > 0`. -/
theorem explicitTimeReversalWitness_finish_of_nonzeroSlope_of_mean
    (μ : ℝ)
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (α : ℝ)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (t₀ η : ℝ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (a : Fin n → ℝ) (b s εcloseTR : ℝ)
    (hμB :
      gaussianMeasure' n (section6TargetHalfspace (n := n) a b) = μ)
    (hs_nonneg : 0 ≤ s)
    (hcloseTR :
      l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + s)
          (gaussianIndicator (n := n) (section6TargetHalfspace (n := n) a b))) ≤ εcloseTR)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ) :
    ExplicitTimeReversalWitnessOfMean A μ ρ α t₀ η δ := by
  let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) a b
  have hB_meas : MeasurableSet B := measurableSet_halfspace_ge' (n := n) a b
  have hB : IsHalfspace B := ⟨a, b, rfl⟩
  by_cases hs0 : s = 0
  · refine ⟨a, b, s, εcloseTR, ht₀.1, ht₀.2, hs_nonneg, ?_, ?_⟩
    · simpa [B, section6TargetHalfspace] using hμB
    · left
      have hclose_same :
          l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n (section6_paperBaseTime ρ)
              (gaussianIndicator (n := n) B)) ≤ εcloseTR := by
        simpa [B, hs0, add_zero] using hcloseTR
      have hTR :=
        symmDiff_bound_same_time_of_closeTR (n := n)
          (A := A) (B := B) hA hB (section6_paperBaseTime ρ)
          (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
          εcloseTR hclose_same
      exact explicitBranchWitnessKminMixed_sameTime_payload
        (A := A) (a := a) (b := b) (tBase := section6_paperBaseTime ρ)
        (s := s) (εcloseTR := εcloseTR) hs0
        (by simpa [B, section6TargetHalfspace, hs0, add_zero] using hclose_same)
        (by simpa [B, section6TargetHalfspace] using hTR)
  · have hs : 0 < s := lt_of_le_of_ne hs_nonneg (by simpa [eq_comm] using hs0)
    have hμB_gauss : gaussianMeasure (n := n) B = μ := by
      simpa [gaussianMeasure, B] using hμB
    have hcrossflow :
        gaussianMean n (fun x => gaussianIndicator (n := n) A x *
          ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A) x) ≥
          gaussianMean n (fun x => gaussianIndicator (n := n) B x *
            ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) B) x) - δ := by
      exact gaussianMean_mul_ou_indicator_ge_halfspace_minus_delta_of_near_opt_of_measure (n := n)
        (A := A) (B := B) hA hB_meas hB hμIoo hμB_gauss ρ (section6_paperBaseTime ρ) hρ
        (by simp [section6_paperBaseTime, Real.exp_log hρ.1]) δ
        h_near_opt
    have hεclose_nonneg : 0 ≤ εcloseTR := by
      exact le_trans
        (by
          simpa [l2Dist] using
            gaussianL2Distance'_nonneg n
              (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + s)
                (gaussianIndicator (n := n) B)))
        hcloseTR
    have h_symm_bound :
        gaussianMeasure' n (symmDiff A B) ≤
          8 *
            max (smallSSetWitness (section6_paperBaseTime ρ) μ μ εcloseTR δ)
              ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt (smallSSetWitness (section6_paperBaseTime ρ) μ μ εcloseTR δ)) := by
      simpa [B] using smallS_symmDiff_bound_of_section6TargetHalfspace
        (n := n) (A := A) (a := a) (b := b) (μ := μ)
        (t := section6_paperBaseTime ρ) (s := s)
        (εcloseTR := εcloseTR) (δ := δ)
        hA hμ hμIoo
        (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
        hs hεclose_nonneg hδ.le (by simpa [hμ, B] using hμB.symm) hcloseTR hcrossflow
    refine ⟨a, b, s, εcloseTR, ht₀.1, ht₀.2, hs_nonneg, ?_, ?_⟩
    · simpa [B, section6TargetHalfspace] using hμB
    · right
      left
      exact explicitBranchWitnessKminMixed_smallS_payload (μ := μ)
        (A := A) (a := a) (b := b) (tBase := section6_paperBaseTime ρ)
        (s := s) (εcloseTR := εcloseTR) (δ := δ)
        hs
        (by simpa [B, section6TargetHalfspace] using hcloseTR)
        (by simpa [B, section6TargetHalfspace] using h_symm_bound)

/-- `ExplicitTimeReversalWitness A ρ α t₀ η δ` for `γ(A) = 1/2`, as
`explicitTimeReversalWitness_finish_of_nonzeroSlope_of_mean`, when `εcloseTR` has the value
`section6SameTimePrefactor t₀ s α * section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ`
required by the witness. -/
theorem explicitTimeReversalWitness_finish_of_nonzeroSlope
    (α : ℝ)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (t₀ η : ℝ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (a : Fin n → ℝ) (b s εcloseTR : ℝ)
    (hμB :
      gaussianMeasure' n (section6TargetHalfspace (n := n) a b) = (1 / 2 : ℝ))
    (hs_nonneg : 0 ≤ s)
    (hεcloseTR :
      εcloseTR =
        section6SameTimePrefactor t₀ s α *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ)
    (hcloseTR :
      l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + s)
          (gaussianIndicator (n := n) (section6TargetHalfspace (n := n) a b))) ≤ εcloseTR)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1 / 2) (1 / 2) ρ - δ) :
    ExplicitTimeReversalWitness A ρ α t₀ η δ := by
  let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) a b
  have hB_meas : MeasurableSet B := measurableSet_halfspace_ge' (n := n) a b
  have hB : IsHalfspace B := ⟨a, b, rfl⟩
  have hμIoo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  by_cases hs0 : s = 0
  · refine ⟨a, b, s, εcloseTR, ht₀.1, ht₀.2, hs_nonneg, ?_, hεcloseTR, ?_⟩
    · simpa [B, section6TargetHalfspace] using hμB
    · left
      have hclose_same :
          l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n (section6_paperBaseTime ρ)
              (gaussianIndicator (n := n) B)) ≤ εcloseTR := by
        simpa [B, hs0, add_zero] using hcloseTR
      have hTR :=
        symmDiff_bound_same_time_of_closeTR (n := n)
          (A := A) (B := B) hA hB (section6_paperBaseTime ρ)
          (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
          εcloseTR hclose_same
      exact explicitBranchWitnessKminMixed_sameTime_payload
        (A := A) (a := a) (b := b) (tBase := section6_paperBaseTime ρ)
        (s := s) (εcloseTR := εcloseTR) hs0
        (by simpa [B, section6TargetHalfspace, hs0, add_zero] using hclose_same)
        (by simpa [B, section6TargetHalfspace] using hTR)
  · have hs : 0 < s := lt_of_le_of_ne hs_nonneg (by simpa [eq_comm] using hs0)
    have hμB_gauss : gaussianMeasure (n := n) B = (1 / 2 : ℝ) := by
      simpa [gaussianMeasure, B] using hμB
    have hcrossflow :
        gaussianMean n (fun x => gaussianIndicator (n := n) A x *
          ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A) x) ≥
          gaussianMean n (fun x => gaussianIndicator (n := n) B x *
            ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) B) x) - δ := by
      exact gaussianMean_mul_ou_indicator_ge_halfspace_minus_delta_of_near_opt_of_measure (n := n)
        (A := A) (B := B) hA hB_meas hB hμIoo hμB_gauss ρ (section6_paperBaseTime ρ) hρ
        (by simp [section6_paperBaseTime, Real.exp_log hρ.1]) δ
        h_near_opt
    have hεclose_nonneg : 0 ≤ εcloseTR := by
      exact le_trans
        (by
          simpa [l2Dist] using
            gaussianL2Distance'_nonneg n
              (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + s)
                (gaussianIndicator (n := n) B)))
        hcloseTR
    have h_symm_bound :
        gaussianMeasure' n (symmDiff A B) ≤
          8 *
            max (smallSSetWitness (section6_paperBaseTime ρ) (1 / 2 : ℝ) (1 / 2 : ℝ) εcloseTR δ)
              ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt (smallSSetWitness (section6_paperBaseTime ρ) (1 / 2 : ℝ) (1 / 2 : ℝ) εcloseTR δ)) := by
      simpa [B] using smallS_symmDiff_bound_of_section6TargetHalfspace
        (n := n) (A := A) (a := a) (b := b) (μ := (1 / 2 : ℝ))
        (t := section6_paperBaseTime ρ) (s := s)
        (εcloseTR := εcloseTR) (δ := δ)
        hA hμ hμIoo
        (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
        hs hεclose_nonneg hδ.le (by simpa [hμ, B] using hμB.symm) hcloseTR hcrossflow
    refine ⟨a, b, s, εcloseTR, ht₀.1, ht₀.2, hs_nonneg, ?_, hεcloseTR, ?_⟩
    · simpa [B, section6TargetHalfspace] using hμB
    · right
      left
      exact explicitBranchWitnessKminMixed_smallS_payload (μ := (1 / 2 : ℝ))
        (A := A) (a := a) (b := b) (tBase := section6_paperBaseTime ρ)
        (s := s) (εcloseTR := εcloseTR) (δ := δ)
        hs
        (by simpa [B, section6TargetHalfspace] using hcloseTR)
        (by simpa [B, section6TargetHalfspace] using h_symm_bound)

end

end Gaussian.RobustBorell
