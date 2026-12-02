import UniqueGames.LongCodeMOO.Analytic.Targets
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic

/-!
# Bounded-degree witnesses imply the fixed-degree invariance hypothesis

This file shows that a bounded-degree Gaussian witness statement, `MooBoundedDegreeWitnessQary`,
implies `MooRawLowDegreeClippedApproxQary`, and hence the soundness consequences of
`UniqueGames.LongCodeMOO.Analytic.Targets`. It also bounds the smoothed high-degree Fourier
mass of a `[0, 1]`-valued function by `exp(-γ d)`, using the deterministic tail estimate
`longCodeSmoothedHighDegreeFourierMass_le_exp` and `Var h ≤ 1`.
-/

namespace UniqueGames
section

noncomputable section

/-- Bounded-degree Gaussian witness hypothesis for the long-code test.

There is `A > 1` such that for all `0 < γ < 1`, degrees `d` and `0 < τ < 1/2`, every
`[0, 1]`-valued `h` on `[q]^R` with mean `1/q` whose degree-`≤ d` influences are at most `τ` has
a Gaussian function `s` with noise-stability error, squared distance to `[0, 1]` and mean error
all at most `A^d τ^(1/3)`. This is the low-degree part of the argument, before the Fourier tail
`exp(-γ d)` is added back. The parameter `γ` does not enter the conclusion. -/
def MooBoundedDegreeWitnessQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∃ A : ℝ, 1 < A ∧
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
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
              Gaussian.gaussianNoiseStability n ρ s| ≤ A ^ d * τ ^ (1 / 3 : ℝ) ∧
          gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)
            ≤ A ^ d * τ ^ (1 / 3 : ℝ) ∧
          |gaussianMean n s - 1 / (q : ℝ)| ≤ A ^ d * τ ^ (1 / 3 : ℝ)

/-- The smoothed high-degree Fourier mass is nonnegative for `γ ≤ 1`. -/
lemma longCodeSmoothedHighDegreeFourierMass_nonneg
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ1 : γ ≤ 1) :
    0 ≤ longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h := by
  unfold longCodeSmoothedHighDegreeFourierMass
  refine Finset.sum_nonneg ?_
  intro α hα
  refine mul_nonneg ?_ (Complex.normSq_nonneg _)
  have hρ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  exact pow_nonneg hρ _

/-- For `0 ≤ γ ≤ 1` and `[0, 1]`-valued `h`, the high-degree Fourier mass of `h` smoothed at
`1 - γ` is at most `exp(-γ d)`. -/
lemma longCodeSmoothedHighDegreeFourierMass_le_noteExp
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h
      ≤
    Real.exp (-γ * d) := by
  have htail :
      longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h
        ≤
      Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := by
    exact longCodeSmoothedHighDegreeFourierMass_le_exp
      (q := q) (R := R) γ d h hγ0 hγ1
  have hvar : longCodeVariance h ≤ 1 :=
    longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
  have hexp :
      Real.exp (-2 * γ * (d + 1)) ≤ Real.exp (-γ * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h
      ≤ Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := htail
    _ ≤ Real.exp (-2 * γ * (d + 1)) * 1 := by
          gcongr
    _ ≤ Real.exp (-γ * d) := by
          simpa using hexp

/-- The bounded-degree witness hypothesis implies the fixed-degree hypothesis with truncation
tail, since the added term `exp(-γ d)` is nonnegative. -/
theorem mooRawLowDegreeClippedApproxQary_of_boundedDegreeWitness
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hw : MooBoundedDegreeWitnessQary q ρ) :
    MooRawLowDegreeClippedApproxQary q ρ := by
  rcases hw with ⟨A, hA, hw⟩
  refine ⟨A, hA, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hw γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf with
    ⟨n, s, hs_meas, hs_int, hs_sq_int, hstab, hdistsq, hs_mean⟩
  refine ⟨n, s, hs_meas, hs_int, hs_sq_int, ?_, ?_, ?_⟩
  · have hexp_nonneg : 0 ≤ Real.exp (-γ * d) := by positivity
    linarith
  · have hexp_nonneg : 0 ≤ Real.exp (-γ * d) := by positivity
    linarith
  · have hexp_nonneg : 0 ≤ Real.exp (-γ * d) := by positivity
    linarith

/-- Single-function local soundness from the bounded-degree witness hypothesis. -/
theorem singleFunctionLocalSoundness_qary_of_boundedDegreeWitness_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hw : MooBoundedDegreeWitnessQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_rawLowDegreeApprox_of_two_le
    (q := q) ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_boundedDegreeWitness (q := q) ρ hw)

/-- Folded partition-family local soundness, with bound `q Γ_ρ(1/q)`, from the bounded-degree
witness hypothesis. -/
theorem foldedLongCodeLocalSoundness_of_boundedDegreeWitness_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hw : MooBoundedDegreeWitnessQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_rawLowDegreeApprox_of_two_le
    (q := q) (R := R) ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_boundedDegreeWitness (q := q) ρ hw)
    δ hδ

/-- Acceptance above `q Γ_ρ(1/q) + δ` at an outer vertex yields a nonempty candidate set of
high-influence coordinates, assuming the bounded-degree witness hypothesis. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_boundedDegreeWitness_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hw : MooBoundedDegreeWitnessQary q ρ)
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
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_of_rawLowDegreeApprox_of_two_le
    (q := q) (R := R) G ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_boundedDegreeWitness (q := q) ρ hw)
    δ hδ F hF hacc

end

end
end UniqueGames
