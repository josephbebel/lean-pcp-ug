import UniqueGames.LongCode.Soundness.SingleFunction
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Local soundness from a smoothed invariance hypothesis

Smoothed invariance and clipping assumptions for local soundness on the `q`-ary cube.

This file defines the hypothesis `SmoothedInvarianceClipWitnessQary`, which measures the clipping
error through the distance to `[0, 1]`, shows it implies `SingleFunctionGaussianApproxQary`, and
derives local soundness from it through the Borell reduction in
`UniqueGames.LongCode.Soundness.SingleFunction`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

lemma gaussianMean_abs_le_sqrt_gaussianMean_sq
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_sq_int : MeasureTheory.Integrable
      (fun x => (f x) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    gaussianMean n (fun x => |f x|) ≤
      Real.sqrt (gaussianMean n (fun x => (f x) ^ 2)) := by
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure γn := inferInstance
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h_nonneg : 0 ≤ᵐ[γn] fun x => |f x| := by
    filter_upwards with x
    exact abs_nonneg _
  have h_one_nonneg : 0 ≤ᵐ[γn] fun _x : Fin n → ℝ => (1 : ℝ) := by
    filter_upwards with _x
    exact zero_le_one
  have h_memLp_abs' : MeasureTheory.MemLp (fun x => |f x|) 2 γn := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq]
    · simpa [pow_two, abs_mul_abs_self] using hf_sq_int
    · simpa only [Real.norm_eq_abs] using hf_meas.norm.aestronglyMeasurable
  have h_memLp_abs : MeasureTheory.MemLp (fun x => |f x|) (ENNReal.ofReal 2) γn := by
    convert h_memLp_abs' using 1
    norm_num
  have h_memLp_one' : MeasureTheory.MemLp (fun _x : Fin n → ℝ => (1 : ℝ)) 2 γn := by
    simpa using
      (MeasureTheory.memLp_const (μ := γn) (p := (2 : ENNReal)) (c := (1 : ℝ)))
  have h_memLp_one : MeasureTheory.MemLp (fun _x : Fin n → ℝ => (1 : ℝ)) (ENNReal.ofReal 2) γn := by
    convert h_memLp_one' using 1
    norm_num
  have h_holder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := γn) (p := 2) (q := 2) hpq
      h_nonneg h_one_nonneg h_memLp_abs h_memLp_one
  have h_one_int : (∫ _x : Fin n → ℝ, (1 : ℝ) ^ (2 : ℝ) ∂γn) = 1 := by
    simp [MeasureTheory.integral_const]
  have h_le :
      ∫ x : Fin n → ℝ, |f x| ∂γn ≤
        (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂γn) ^ (1 / (2 : ℝ)) := by
    simpa [mul_one, h_one_int] using h_holder
  have h_abs_sq :
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂γn) =
        ∫ x : Fin n → ℝ, (f x) ^ 2 ∂γn := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simp [pow_two]
  have h_le' :
      ∫ x : Fin n → ℝ, |f x| ∂γn ≤
        (∫ x : Fin n → ℝ, (f x) ^ 2 ∂γn) ^ (1 / (2 : ℝ)) := by
    simpa [h_abs_sq] using h_le
  simpa [gaussianMean, γn, Real.sqrt_eq_rpow] using h_le'

lemma clamp_l2sq_diff_eq_distToInterval_sq
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    gaussianMean n (fun x => (f x - Gaussian.clampFunction f x) ^ 2) =
      gaussianMean n (fun x => (Gaussian.distToUnitInterval (f x)) ^ 2) := by
  congr with x
  simp [Gaussian.clampFunction, Gaussian.distToUnitInterval_eq_abs_sub_clamp, sq_abs]

lemma integrable_distToUnitInterval_sq_of_integrable_clampDiffSq
    {n : ℕ} {s : (Fin n → ℝ) → ℝ}
    (hs_sq_int : MeasureTheory.Integrable
      (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    MeasureTheory.Integrable
      (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  refine MeasureTheory.Integrable.congr hs_sq_int ?_
  filter_upwards with x
  simp [Gaussian.distToUnitInterval_eq_abs_sub_clamp, Gaussian.clampFunction, sq_abs]

lemma gaussianMean_distToUnitInterval_le_sqrt_sq_of_integrable_clampDiffSq
    {n : ℕ} {s : (Fin n → ℝ) → ℝ}
    (hs_meas : Measurable s)
    (hs_sq_int : MeasureTheory.Integrable
      (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    gaussianMean n (fun x => Gaussian.distToUnitInterval (s x))
      ≤ Real.sqrt (gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)) := by
  have hs_dist_sq_int :
      MeasureTheory.Integrable
        (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_distToUnitInterval_sq_of_integrable_clampDiffSq hs_sq_int
  simpa [abs_of_nonneg (Gaussian.distToUnitInterval_nonneg _)] using
    (gaussianMean_abs_le_sqrt_gaussianMean_sq
      (n := n)
      (f := fun x => Gaussian.distToUnitInterval (s x))
      (hf_meas := _root_.Gaussian.distToUnitInterval_lipschitz.continuous.measurable.comp hs_meas)
      (hf_sq_int := hs_dist_sq_int))

lemma gaussianMean_distToUnitInterval_le_of_sq_le_sq
    {n : ℕ} {s : (Fin n → ℝ) → ℝ} {η : ℝ}
    (hη : 0 < η)
    (hs_meas : Measurable s)
    (hs_sq_int : MeasureTheory.Integrable
      (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hsq_le :
      gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2) ≤ η ^ 2) :
    gaussianMean n (fun x => Gaussian.distToUnitInterval (s x)) ≤ η := by
  have hsqrt :
      gaussianMean n (fun x => Gaussian.distToUnitInterval (s x))
        ≤ Real.sqrt (gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)) :=
    gaussianMean_distToUnitInterval_le_sqrt_sq_of_integrable_clampDiffSq hs_meas hs_sq_int
  have hsqrt_le :
      Real.sqrt (gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)) ≤ η := by
    exact (Real.sqrt_le_iff).2 ⟨le_of_lt hη, by simpa [pow_two] using hsq_le⟩
  exact le_trans hsqrt hsqrt_le

/-- The smoothed invariance hypothesis at noise rate `ρ`: for every `η > 0` there are `τ > 0` and
`L` such that every `h : (Fin R → ZMod q) → [0, 1]` of mean `1/q` with all degree-`≤ L`
influences at most `τ` admits a measurable Gaussian function `s` on some `ℝⁿ` whose noise
stability is within `η` of that of `h`, whose distance to `[0, 1]` has mean and mean square at
most `η`, and whose mean is within `η` of `1/q`. This is the conclusion of an invariance
principle, taken as a hypothesis. -/
def SmoothedInvarianceClipWitnessQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) L h i ≤ τ) →
        ∃ n : ℕ, ∃ s : (Fin n → ℝ) → ℝ,
          Measurable s ∧
          MeasureTheory.Integrable
            (fun x => s x - Gaussian.clampFunction s x)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          |longCodeInner (q := q) (R := R) h
              (longCodeNoise (q := q) (R := R) ρ h) -
              Gaussian.gaussianNoiseStability n ρ s| ≤ η ∧
          gaussianMean n (fun x => Gaussian.distToUnitInterval (s x)) ≤ η ∧
          gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2) ≤ η ∧
          |gaussianMean n s - 1 / q| ≤ η

/-- The smoothed invariance hypothesis implies the Gaussian approximation hypothesis
`SingleFunctionGaussianApproxQary`: the distance to `[0, 1]` is the clamping error. -/
theorem singleFunctionGaussianApproxQary_of_smoothedInvarianceClip
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hclip : SmoothedInvarianceClipWitnessQary q ρ) :
    SingleFunctionGaussianApproxQary q ρ := by
  intro η hη
  rcases hclip η hη with ⟨τ, L, hτ, hclip'⟩
  refine ⟨τ, L, hτ, ?_⟩
  intro R _ h h0 h1 hmean hinf
  rcases hclip' (R := R) h h0 h1 hmean hinf with
    ⟨n, s, hs_meas, hs_diff_int, hs_diff_sq_int, hstab, hdist, hdistsq, hs_mean⟩
  refine ⟨n, s, hs_meas, hs_diff_int, hs_diff_sq_int, hstab, ?_, ?_, hs_mean⟩
  · simpa [Gaussian.clamp_l1_diff_eq_distToInterval] using hdist
  · simpa [clamp_l2sq_diff_eq_distToInterval_sq] using hdistsq

theorem singleFunctionLocalSoundness_qary_of_smoothedInvarianceClip
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hclip : SmoothedInvarianceClipWitnessQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_gaussianApprox
    (q := q) ρ hρ
    (singleFunctionGaussianApproxQary_of_smoothedInvarianceClip
      (q := q) ρ hclip)

theorem localSoundness_partition_qary_of_smoothedInvarianceClip
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hclip : SmoothedInvarianceClipWitnessQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ {R : ℕ} [NeZero R] (h : LongCodePartitionFamily q R),
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ a : LongCodeValue q, ∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i ≤ τ) →
        ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h a)
            (longCodeNoise (q := q) (R := R) ρ (h a))
          ≤
        (q : ℝ) * Gaussian.borelGamma ρ (1 / q) + δ := by
  exact localSoundness_partition_qary_of_gaussianApprox (q := q) ρ hρ
    (singleFunctionGaussianApproxQary_of_smoothedInvarianceClip
      (q := q) ρ hclip)
    δ hδ

theorem foldedLongCodeLocalSoundness_of_smoothedInvarianceClip
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hclip : SmoothedInvarianceClipWitnessQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_gaussianApprox (q := q) (R := R) ρ hρ
    (singleFunctionGaussianApproxQary_of_smoothedInvarianceClip
      (q := q) ρ hclip)
    δ hδ

/-- For `0 < ρ < 1`, under the smoothed invariance hypothesis, a left cloud of a folded proof
family accepting with probability above `q · Γ_ρ(1/q) + δ` has a nonempty candidate list for some
threshold `τ > 0` and degree `L`. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_smoothedInvarianceClip
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hclip : SmoothedInvarianceClipWitnessQary q ρ)
    (δ : ℝ) (hδ : 0 < δ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc :
      ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) + δ <
        longCodeCloudAcceptance (q := q) G ρ F u) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      (longCodeCandidateSet
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_of_gaussianApprox
    (q := q) (R := R) G ρ hρ
    (singleFunctionGaussianApproxQary_of_smoothedInvarianceClip
      (q := q) ρ hclip)
    δ hδ F hF hacc

end

end
end UniqueGames
