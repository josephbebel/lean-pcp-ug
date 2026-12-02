import UniqueGames.LongCode.Soundness.SmoothedClip

/-!
# Power-law invariance hypothesis for the long-code test

This file states the analytic input of the soundness analysis of the `q`-ary long-code test via
the invariance principle of Mossel, O'Donnell and Oleszkiewicz (MOO, "Noise stability of
functions with low influences"), and derives its deterministic consequences. The analytic
statement itself is not proved here; it is the hypothesis `SmoothedInvarianceClipPowerLawQary`.
What is proved is:

* `smoothedInvarianceClipWitnessQary_of_powerLaw`: a choice of `γ = 1/2` and of a small `τ`
  turns the power-law statement into `SmoothedInvarianceClipWitnessQary`, the hypothesis of
  `UniqueGames.LongCode.Soundness.SmoothedClip`;
* the resulting single-function, folded-partition and cloud-candidate soundness statements.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Power-law form of the MOO invariance statement for the `q`-ary long-code test.

There are constants `c, C > 0` such that for every smoothing parameter `0 < γ < 1` and every
influence threshold `0 < τ < 1/2` there is a degree `L` with the following property: every
`[0, 1]`-valued `h` on `[q]^R` with mean `1/q` whose degree-`≤ L` influences are all at most `τ`
has a measurable Gaussian function `s` on `ℝ^n` with

* `|⟨h, T_ρ h⟩ - S_ρ(s)| ≤ C τ^(c γ / log q)` (noise stabilities),
* `E[dist(s, [0, 1])²] ≤ C τ^(c γ / log q)`,
* `|E[s] - 1/q| ≤ C τ^(c γ / log q)`,

together with integrability of `s - clamp s` and its square. -/
def SmoothedInvarianceClipPowerLawQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∃ c C : ℝ,
    0 < c ∧
    0 < C ∧
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      ∃ L : ℕ,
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
                Gaussian.gaussianNoiseStability n ρ s| ≤ C * τ ^ (c * γ / Real.log q) ∧
            gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)
              ≤ C * τ ^ (c * γ / Real.log q) ∧
            |gaussianMean n s - 1 / q| ≤ C * τ ^ (c * γ / Real.log q)

/-- For `a, C, η > 0` there is `τ ∈ (0, 1/2)` with `C τ^a ≤ η`. -/
lemma exists_small_tau_of_rpow
    {a C η : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧ C * τ ^ a ≤ η := by
  let τ0 : ℝ := min (1 / 4) ((η / C) ^ (1 / a))
  refine ⟨τ0, ?_, ?_, ?_⟩
  · unfold τ0
    apply lt_min
    · norm_num
    · have hηC : 0 < η / C := by positivity
      exact Real.rpow_pos_of_pos hηC _
  · unfold τ0
    calc
      min (1 / 4) ((η / C) ^ (1 / a)) ≤ 1 / 4 := min_le_left _ _
      _ < 1 / 2 := by norm_num
  · have hηC_nonneg : 0 ≤ η / C := by positivity
    have hτ0_nonneg : 0 ≤ τ0 := by
      have hτ0_pos : 0 < τ0 := by
        unfold τ0
        apply lt_min
        · norm_num
        · have hηC : 0 < η / C := by positivity
          exact Real.rpow_pos_of_pos hηC _
      linarith
    have hτ0_le : τ0 ≤ (η / C) ^ (1 / a) := by
      unfold τ0
      exact min_le_right _ _
    have hpow :
        τ0 ^ a ≤ ((η / C) ^ (1 / a)) ^ a := by
      exact Real.rpow_le_rpow hτ0_nonneg hτ0_le (le_of_lt ha)
    have hinv : (1 / a) * a = 1 := by field_simp [ha.ne']
    have hmain :
        ((η / C) ^ (1 / a)) ^ a = η / C := by
      rw [← Real.rpow_mul hηC_nonneg]
      rw [hinv, Real.rpow_one]
    calc
      C * τ0 ^ a ≤ C * (((η / C) ^ (1 / a)) ^ a) := by
        gcongr
      _ = η := by
        rw [hmain]
        field_simp [hC.ne']

/-- The power-law invariance statement implies the `η`-witness form
`SmoothedInvarianceClipWitnessQary`, for `q ≥ 2`: take `γ = 1/2` and `τ` so small that
`C τ^(c γ / log q) ≤ min η η²`; the bound on `E[dist(s, [0, 1])]` follows from the one on its
square. -/
theorem smoothedInvarianceClipWitnessQary_of_powerLaw
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  rcases hpow with ⟨c, C, hc, hC, hpow⟩
  intro η hη
  let η' : ℝ := min η (η ^ 2)
  have hη'0 : 0 < η' := by
    unfold η'
    apply lt_min hη
    positivity
  have hq_real : (1 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hq)
  have hlogq : 0 < Real.log q := Real.log_pos hq_real
  let γ : ℝ := 1 / 2
  have hγ0 : 0 < γ := by unfold γ; norm_num
  have hγ1 : γ < 1 := by unfold γ; norm_num
  have hexp : 0 < c * γ / Real.log q := by
    unfold γ
    positivity
  rcases exists_small_tau_of_rpow
      (a := c * γ / Real.log q) (C := C) (η := η')
      hexp hC hη'0 with ⟨τ, hτ0, hτ1, hτbound⟩
  rcases hpow γ τ hγ0 hγ1 hτ0 hτ1 with ⟨L, hpow'⟩
  refine ⟨τ, L, hτ0, ?_⟩
  intro R _ h h0 h1 hmean hinf
  rcases hpow' (R := R) h h0 h1 hmean hinf with
    ⟨n, s, hs_meas, hs_int, hs_sq_int, hstab, hdistsq, hs_mean⟩
  have hη'_le_η : η' ≤ η := by
    exact min_le_left _ _
  have hη'_le_sq : η' ≤ η ^ 2 := by
    exact min_le_right _ _
  have hL1 :
      gaussianMean n (fun x => Gaussian.distToUnitInterval (s x)) ≤ η := by
    have hsq_le : gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2) ≤ η ^ 2 := by
      exact le_trans hdistsq (le_trans hτbound hη'_le_sq)
    exact gaussianMean_distToUnitInterval_le_of_sq_le_sq hη hs_meas hs_sq_int hsq_le
  refine ⟨n, s, hs_meas, hs_int, hs_sq_int, ?_, ?_, ?_, ?_⟩
  · exact le_trans hstab (le_trans hτbound hη'_le_η)
  · exact hL1
  · exact le_trans hdistsq (le_trans hτbound hη'_le_η)
  · exact le_trans hs_mean (le_trans hτbound hη'_le_η)

/-- The power-law invariance statement gives the single-function Gaussian approximation
`SingleFunctionGaussianApproxQary`. -/
theorem singleFunctionGaussianApproxQary_of_powerLaw
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ) :
    SingleFunctionGaussianApproxQary q ρ := by
  exact singleFunctionGaussianApproxQary_of_smoothedInvarianceClip
    (q := q) ρ
    (smoothedInvarianceClipWitnessQary_of_powerLaw
      (q := q) ρ hq hpow)

/-- Single-function local soundness from the power-law invariance statement: for `q ≥ 2` and
`0 < ρ < 1`, a `[0, 1]`-valued function of mean `1/q` with small low-degree influences has noise
stability at most `Γ_ρ(1/q) + ε`. -/
theorem singleFunctionLocalSoundness_qary_of_powerLaw
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_smoothedInvarianceClip
    (q := q) ρ hρ
    (smoothedInvarianceClipWitnessQary_of_powerLaw
      (q := q) ρ hq hpow)

/-- Partition-family local soundness from the power-law invariance statement: if `h_a`
(`a ∈ [q]`) are nonnegative, sum to `1`, are folded, and have small low-degree influences, then
`∑_a ⟨h_a, T_ρ h_a⟩ ≤ q Γ_ρ(1/q) + δ`. -/
theorem localSoundness_partition_qary_of_powerLaw
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ)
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
  exact localSoundness_partition_qary_of_smoothedInvarianceClip
    (q := q) ρ hρ
    (smoothedInvarianceClipWitnessQary_of_powerLaw
      (q := q) ρ hq hpow)
    δ hδ

/-- `LongCodeFoldedLocalSoundness` with bound `q Γ_ρ(1/q)`, from the power-law invariance
statement. -/
theorem foldedLongCodeLocalSoundness_of_powerLaw
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_smoothedInvarianceClip
    (q := q) (R := R) ρ hρ
    (smoothedInvarianceClipWitnessQary_of_powerLaw
      (q := q) ρ hq hpow)
    δ hδ

/-- If the long-code test at outer vertex `u` accepts with probability more than
`q Γ_ρ(1/q) + δ`, then some fiber `longCodeCloudFiber G F u a` has a coordinate of low-degree
influence at least `τ`: the candidate set is nonempty. Assumes the power-law invariance
statement. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_powerLaw
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpow : SmoothedInvarianceClipPowerLawQary q ρ)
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
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_of_smoothedInvarianceClip
    (q := q) (R := R) G ρ hρ
    (smoothedInvarianceClipWitnessQary_of_powerLaw
      (q := q) ρ hq hpow)
    δ hδ F hF hacc

end

end
end UniqueGames
