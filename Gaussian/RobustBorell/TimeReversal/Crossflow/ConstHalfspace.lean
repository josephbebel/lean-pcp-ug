import Gaussian.RobustBorell.TimeReversal.Crossflow.Facts

/-!
# Time reversal against the trivial halfspaces

The time-reversal bound `γ(A △ B) ≤ 8 max(δ, (e^{2t}-1)^{1/4} √δ)`, with
`δ = ‖P_t 1_A - P_t 1_B‖₁`, in the degenerate cases `B = univ` (`time_reversal_l1_C8_univ`) and
`B = ∅` (`time_reversal_l1_C8_empty`).
-/

open Finset

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

open Classical

variable {n : ℕ}

/-- For Gaussian-integrable `f, g`, `|E[f] - E[g]| ≤ ‖f - g‖₁`. -/
lemma abs_gaussianMean_sub_le_l1Dist
    (f g : (Fin n → ℝ) → ℝ)
    (hf_int :
      MeasureTheory.Integrable f
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int :
      MeasureTheory.Integrable g
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    |gaussianMean n f - gaussianMean n g| ≤ l1Dist f g := by
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have habs :
      |∫ x, (f x - g x) ∂γn| ≤ ∫ x, |f x - g x| ∂γn :=
    MeasureTheory.abs_integral_le_integral_abs (μ := γn)
  have hmean_sub :
      gaussianMean n f - gaussianMean n g = ∫ x, (f x - g x) ∂γn := by
    change (∫ x, f x ∂γn) - ∫ x, g x ∂γn = ∫ x, (f x - g x) ∂γn
    rw [MeasureTheory.integral_sub hf_int hg_int]
  have hl1 :
      l1Dist f g = ∫ x, |f x - g x| ∂γn := by
    simp [l1Dist, gaussianL1Distance', γn]
  simpa [hmean_sub, hl1] using habs

/-- `γ(A △ ℝⁿ) = 1 - γ(A)`, written with the Gaussian mean of `1_A`. -/
lemma gaussianMeasure'_symmDiff_univ_eq_one_sub_gaussianMean_indicator
    (A : Set (Fin n → ℝ)) (hA_meas : MeasurableSet A) :
    gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ))) =
      1 - gaussianMean n (gaussianIndicator A) := by
  have h :=
    symmDiff_measure_eq_gaussianMean (n := n) A (Set.univ : Set (Fin n → ℝ))
      hA_meas MeasurableSet.univ
  have hempty : gaussianMean n (gaussianIndicator (∅ : Set (Fin n → ℝ))) = 0 := by
    change (∫ x, gaussianIndicator (∅ : Set (Fin n → ℝ)) x ∂
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 0
    simp [gaussianIndicator, setIndicator']
  have hpoint :
      gaussianIndicator ((Set.univ : Set (Fin n → ℝ)) \ A) = fun x => 1 - gaussianIndicator A x := by
    funext x
    by_cases hx : x ∈ A
    · have : x ∉ (Set.univ \ A) := by
        intro hmem
        exact hmem.2 hx
      simp [gaussianIndicator, setIndicator', hx, this]
    · have : x ∈ (Set.univ \ A) := ⟨by simp, hx⟩
      simp [gaussianIndicator, setIndicator', hx, this]
  have hA_int :
      MeasureTheory.Integrable (gaussianIndicator A)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa using gaussianIndicator_integrable (n := n) A hA_meas
  have hmean_one : gaussianMean n (fun _ : Fin n → ℝ => (1 : ℝ)) = 1 := by
    change (∫ _x : Fin n → ℝ, (1 : ℝ) ∂
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 1
    simp
  have hsub' :
      gaussianMean n (fun x => 1 - gaussianIndicator A x) =
        gaussianMean n (fun _ : Fin n → ℝ => (1 : ℝ)) - gaussianMean n (gaussianIndicator A) := by
    change (∫ x, (1 - gaussianIndicator A x) ∂
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        (∫ _x : Fin n → ℝ, (1 : ℝ) ∂
          MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) -
        ∫ x, gaussianIndicator A x ∂
          MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hA_int]
  calc
    gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ)))
        = gaussianMean n (gaussianIndicator ((Set.univ : Set (Fin n → ℝ)) \ A)) := by
            simpa [Set.sdiff_univ, hempty, zero_add] using h
    _ = gaussianMean n (fun x => 1 - gaussianIndicator A x) := by
          simp [hpoint]
    _ = gaussianMean n (fun _ : Fin n → ℝ => (1 : ℝ)) - gaussianMean n (gaussianIndicator A) := hsub'
    _ = 1 - gaussianMean n (gaussianIndicator A) := by
          simp [hmean_one]

/-- `γ(A △ ∅) = γ(A)`, written with the Gaussian mean of `1_A`. -/
lemma gaussianMeasure'_symmDiff_empty_eq_gaussianMean_indicator
    (A : Set (Fin n → ℝ)) (hA_meas : MeasurableSet A) :
    gaussianMeasure' n (symmDiff A (∅ : Set (Fin n → ℝ))) =
      gaussianMean n (gaussianIndicator A) := by
  have h :=
    symmDiff_measure_eq_gaussianMean (n := n) A (∅ : Set (Fin n → ℝ))
      hA_meas MeasurableSet.empty
  have hempty : gaussianMean n (gaussianIndicator (∅ : Set (Fin n → ℝ))) = 0 := by
    change (∫ x, gaussianIndicator (∅ : Set (Fin n → ℝ)) x ∂
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 0
    simp [gaussianIndicator, setIndicator']
  simpa [Set.sdiff_empty, Set.empty_sdiff, hempty, add_zero, zero_add] using h

/-- Time reversal against `B = ℝⁿ`: for measurable `A` and `t > 0`,
`γ(A △ ℝⁿ) ≤ 8 max(δ, (e^{2t} - 1)^{1/4} √δ)` with `δ = ‖P_t 1_A - P_t 1_{ℝⁿ}‖₁`. -/
theorem time_reversal_l1_C8_univ
    (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (t : ℝ) (ht : 0 < t) :
    gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ))) ≤
      8 * max
        (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
          (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ)))))
        ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt
            (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
              (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ)))))) := by
  let δ := l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
    (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))))
  have hA_int :
      MeasureTheory.Integrable (gaussianIndicator A)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa using gaussianIndicator_integrable (n := n) A hA_meas
  have hmean_PtA :
      gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) = gaussianMean n (gaussianIndicator A) :=
    ornsteinUhlenbeck'_preserves_mean (n := n) (f := gaussianIndicator A) hA_int t (le_of_lt ht)
  have hPt_univ :
      ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))) =
        (fun _x : Fin n → ℝ => (1 : ℝ)) := by
    funext x
    simp [ornsteinUhlenbeck', gaussianNoiseOp, gaussianIndicator, setIndicator',
      MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hPtB_mean :
      gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ)))) = 1 := by
    change (∫ x, ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))) x ∂
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 1
    simp [hPt_univ]
  have hPtA_int :
      MeasureTheory.Integrable (ornsteinUhlenbeck' n t (gaussianIndicator A))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa using ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) A hA_meas t
  have hPtB_int :
      MeasureTheory.Integrable (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simp [hPt_univ]
  have habs :
      |gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
          gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))))| ≤ δ := by
    simpa [δ] using abs_gaussianMean_sub_le_l1Dist
      (n := n)
      (ornsteinUhlenbeck' n t (gaussianIndicator A))
      (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))))
      hPtA_int hPtB_int
  have hleft :
      gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ))) ≤ δ := by
    have hsymm :
        gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ))) =
          1 - gaussianMean n (gaussianIndicator A) :=
      gaussianMeasure'_symmDiff_univ_eq_one_sub_gaussianMean_indicator (n := n) A hA_meas
    have hle_abs :
        gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ))) ≤
          |gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
            gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))))| := by
      have :
          gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ))) =
            gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ)))) -
              gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) := by
        simp [hsymm, hmean_PtA, hPtB_mean]
      have hneg_le :
          gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ)))) -
              gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) ≤
            |gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
              gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))))| := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (neg_le_abs
            (gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
              gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (Set.univ : Set (Fin n → ℝ))))))
      simpa [this] using hneg_le
    exact le_trans hle_abs habs
  have hmax_ge :
      δ ≤ max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) :=
    le_max_left _ _
  have hmax_nonneg :
      0 ≤ max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
    have hδ_nonneg : 0 ≤ δ := by
      dsimp [δ, l1Dist]
      exact gaussianL1Distance'_nonneg (n := n) _ _
    exact le_trans hδ_nonneg hmax_ge
  calc
    gaussianMeasure' n (symmDiff A (Set.univ : Set (Fin n → ℝ)))
      ≤ max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
          exact le_trans hleft hmax_ge
    _ ≤ 8 * max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
          nlinarith [hmax_nonneg]

/-- Time reversal against `B = ∅`: for measurable `A` and `t > 0`,
`γ(A △ ∅) ≤ 8 max(δ, (e^{2t} - 1)^{1/4} √δ)` with `δ = ‖P_t 1_A - P_t 1_∅‖₁`. -/
theorem time_reversal_l1_C8_empty
    (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (t : ℝ) (ht : 0 < t) :
    gaussianMeasure' n (symmDiff A (∅ : Set (Fin n → ℝ))) ≤
      8 * max
        (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
          (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ)))))
        ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt
            (l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
              (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ)))))) := by
  let δ := l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
    (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))))
  have hA_int :
      MeasureTheory.Integrable (gaussianIndicator A)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa using gaussianIndicator_integrable (n := n) A hA_meas
  have hmean_PtA :
      gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) = gaussianMean n (gaussianIndicator A) :=
    ornsteinUhlenbeck'_preserves_mean (n := n) (f := gaussianIndicator A) hA_int t (le_of_lt ht)
  have hPt_empty :
      ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))) =
        (fun _x : Fin n → ℝ => (0 : ℝ)) := by
    funext x
    simp [ornsteinUhlenbeck', gaussianNoiseOp, gaussianIndicator, setIndicator']
  have hPtB_mean :
      gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ)))) = 0 := by
    change (∫ x, ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))) x ∂
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 0
    simp [hPt_empty]
  have hPtA_int :
      MeasureTheory.Integrable (ornsteinUhlenbeck' n t (gaussianIndicator A))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa using ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) A hA_meas t
  have hPtB_int :
      MeasureTheory.Integrable (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simp [hPt_empty]
  have habs :
      |gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
          gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))))| ≤ δ := by
    simpa [δ] using abs_gaussianMean_sub_le_l1Dist
      (n := n)
      (ornsteinUhlenbeck' n t (gaussianIndicator A))
      (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))))
      hPtA_int hPtB_int
  have hleft :
      gaussianMeasure' n (symmDiff A (∅ : Set (Fin n → ℝ))) ≤ δ := by
    have hsymm :
        gaussianMeasure' n (symmDiff A (∅ : Set (Fin n → ℝ))) =
          gaussianMean n (gaussianIndicator A) :=
      gaussianMeasure'_symmDiff_empty_eq_gaussianMean_indicator (n := n) A hA_meas
    have hle_abs :
        gaussianMeasure' n (symmDiff A (∅ : Set (Fin n → ℝ))) ≤
          |gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
            gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))))| := by
      have :
          gaussianMeasure' n (symmDiff A (∅ : Set (Fin n → ℝ))) =
            gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
              gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ)))) := by
        simp [hsymm, hmean_PtA, hPtB_mean]
      have hle :
          gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
              gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ)))) ≤
            |gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator A)) -
              gaussianMean n (ornsteinUhlenbeck' n t (gaussianIndicator (∅ : Set (Fin n → ℝ))))| :=
        le_abs_self _
      simpa [this] using hle
    exact le_trans hle_abs habs
  have hmax_ge :
      δ ≤ max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) :=
    le_max_left _ _
  have hmax_nonneg :
      0 ≤ max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
    have hδ_nonneg : 0 ≤ δ := by
      dsimp [δ, l1Dist]
      exact gaussianL1Distance'_nonneg (n := n) _ _
    exact le_trans hδ_nonneg hmax_ge
  calc
    gaussianMeasure' n (symmDiff A (∅ : Set (Fin n → ℝ)))
      ≤ max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
          exact le_trans hleft hmax_ge
    _ ≤ 8 * max δ ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
          nlinarith [hmax_nonneg]

end Gaussian.RobustBorell
