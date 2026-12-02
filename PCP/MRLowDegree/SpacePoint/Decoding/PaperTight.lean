import PCP.MRLowDegree.SpacePoint.Decoding.Final
import PCP.MRLowDegree.DimensionInduction.ExactPaperTheta

/-!
# Lemma 10.2 of Moshkovitz–Raz at the paper's constant

This file proves the degree consolidation step, Lemma 10.2 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*, with the paper's own soundness error
`384 · Δ_paper`, where `Δ_paper = mrTheorem21DeltaLowerBoundPaper` has coefficient `1` on both
root terms.  (Declarations prefixed `plowDim`/`PlowDim` follow the numbering of MR.)

`PCP.MRLowDegree.SpacePoint.Decoding.Final` proves Lemma 10.2 with the larger threshold
`Δ = mrTheorem21DeltaLowerBound`, whose root terms have coefficients `8` and `4`.  Its
Lemma 10.1 hypothesis `PlowDimLemma10_1SpacePointDecoder` gives decoding error
`2⁷ · Δ ≥ 2⁹ · Δ_paper`, which already exceeds `mrSubspacePointSoundnessConstant · Δ_paper =
384 · Δ_paper`, so the paper's constant cannot be reached from it.  Here the Lemma 10.1
hypothesis is `PlowDimLemma10_1SpacePointDecoderPaper`, with error `2⁷ · Δ_paper`, and the
pointwise and Chebyshev consolidation is redone with every parameter taken from `Δ_paper`.

## Main results

* `lemma10_1SpacePointDecoderPaper_of_lemma9Paper`: Lemma 9.1 at the paper's error implies
  Lemma 10.1 at the paper's error.
* `plowDim_lemma9_1_planePoint_paperTight_of_claim2Exact`: Lemma 9.1 at the paper's error from
  Claim 2 at the paper's scale `θ_k`.
* `plowDim_lemma10_2_degreeConsolidation_of_lemma10_1Paper_of_paperSamplerBudget` and
  `plowDim_lemma10_2_degreeConsolidation_of_lemma10_1Paper_of_formalMR21QuarticFieldBudget`:
  Lemma 10.2 at the paper's error, from Lemma 10.1 at the paper's error.

## The constants

Write `δp = Δ_paper`, `δ = Δ`, `a = m d₀/|F|`, `ε₀ = √a`, `invF = 1/|F|`.  The parameters are

```
list threshold        τp        = 2⁷·δp/4 = 32·δp
list-decoder error    listError = 2⁷·δp + τp + (m d₀+1)/|F| = 160·δp + a + invF
pruning loss          δPrune    = listError + invF + card·spot ≤ 160δp + a + 2invF + ε₀
sampler radius        rad       = 2⁷·δp/2 = 64·δp
```

and the selection step needs `2·rad + 4δ + δPrune + ε₀ ≤ 384·δp`.  With
`ε₀ ≤ δp` (`sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBoundPaper`),
`a ≤ ε₀`, `invF ≤ a` and `δ ≤ 8·δp` the left side is at most

```
128δp + 32δp + 160δp + δp + 2δp + 2δp = 325·δp ≤ 384·δp.
```
-/

namespace PCP.MRLowDegree
section

open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The paper-tight MR Theorem 21 threshold is nonnegative. -/
theorem mrTheorem21DeltaLowerBoundPaper_nonneg' :
    0 ≤ mrTheorem21DeltaLowerBoundPaper K F m d0 := by
  have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hF : 0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  unfold mrTheorem21DeltaLowerBoundPaper
  nlinarith

/-! ### The paper-tight Lemma 10.1 decoder -/

/-- MR Lemma 10.1 with the paper's error: for `m ≥ 3`, every point function `B` and every
space oracle `A` there is a polynomial of total degree at most `m · d0` whose agreement with `B`
is at least the space-vs-point acceptance probability minus `2⁷ · Δ_paper`, where
`Δ_paper = mrTheorem21DeltaLowerBoundPaper`.  It differs from
`PlowDimLemma10_1SpacePointDecoder` only in using `Δ_paper` instead of
`mrTheorem21DeltaLowerBound`. -/
def PlowDimLemma10_1SpacePointDecoderPaper
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ) : Prop :=
  ∀ (_ : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0),
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBoundPaper K F m d0) ≤
            lowDegreeAgreementProb B P

/-- Lemma 10.1 at the paper's error implies Lemma 10.1 at the threshold
`mrTheorem21DeltaLowerBound`, since `Δ_paper ≤ Δ`. -/
theorem PlowDimLemma10_1SpacePointDecoderPaper.toNonPaper
    (H : PlowDimLemma10_1SpacePointDecoderPaper K F m d0) :
    PlowDimLemma10_1SpacePointDecoder K F m d0 := by
  intro hm3 B A
  obtain ⟨P, hdeg, hbd⟩ := H hm3 B A
  refine ⟨P, hdeg, ?_⟩
  have hle := mrTheorem21DeltaLowerBoundPaper_le (K := K) (F := F) (m := m) (d := d0)
  have hmul :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 := by
    unfold mrPlanePointSoundnessConstant
    linarith
  linarith

/-- MR Lemma 9.1 with the paper's error, in the form used for Lemma 10.1: for `m ≥ 3`, every
point function `B`, every space oracle `A` and every fixed core `c`, the plane-vs-point oracle obtained from `A` by patching at `c` has a decoding polynomial of
total degree at most `m · d0` with error `2⁷ · Δ_paper`.  It differs from
`PlowDimLemma9_1PlanePointDecoder` only in using `Δ_paper`. -/
def PlowDimLemma9_1PlanePointDecoderPaper
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ) : Prop :=
  ∀ (_ : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F),
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBoundPaper K F m d0) ≤
            lowDegreeAgreementProb B P

/--
Lemma 9.1 at the paper's error implies Lemma 10.1 at the paper's error.  As in
`plowDim_lemma10_1_spacePointNonzero_highDegree_decoding_of_lemma9`, some fixed core has
patched plane-vs-point acceptance at least the space-vs-point acceptance
(`exists_core_eventProb_nonzeroAccepts_le_patchedPlanePointAccepts`), so the error is not
increased; when the error is at least `1` the statement is trivial. -/
theorem lemma10_1SpacePointDecoderPaper_of_lemma9Paper
    (H9P : PlowDimLemma9_1PlanePointDecoderPaper K F m d0) :
    PlowDimLemma10_1SpacePointDecoderPaper K F m d0 := by
  intro hm3 B A
  by_cases hlarge :
      1 ≤ mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0
  · exact exists_decoder_of_one_le_error
      (F := F) (m := m) B
      (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R)
      (D := m * d0) hlarge
  · rcases
        exists_core_eventProb_nonzeroAccepts_le_patchedPlanePointAccepts
          (K := K) (F := F) (m := m) (d0 := d0) B A with
      ⟨c, hc⟩
    rcases H9P hm3 B A c with ⟨P, hPdeg, hPdecode⟩
    exact ⟨P, hPdeg, by linarith⟩

omit [DecidableEq F] [Fintype Fˣ] in
/--
MR Lemma 9.1 at the paper's error, from Claim 2 at the paper's scale
`θ_k = 2⁴·(⁴√(k d/|F|) + ⁸√(1/|K|))` (`mrLemma9DimensionThetaExact`): if every
`0 < γ ≤ c`, with `c` the patched fixed-core consistency, admits a polynomial of degree at most
`m · d0` with agreement at least `γ − (8m − 10)·θ_m`, then some such polynomial has agreement
at least `c − 2⁷ · Δ_paper`.

The only arithmetic needed is `(8m − 10)·θ_m ≤ 2⁷·Δ_paper` for `m ≥ 2`
(`lemma9_claimTwo_loss_le_planePointSoundnessScale_exact`), so no hypothesis beyond Claim 2 is
required. -/
theorem plowDim_lemma9_1_planePoint_paperTight_of_claim2Exact
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hclaim2 :
      ∀ {γ : ℝ}, 0 < γ →
        γ ≤ plowDimLemma9FixedCorePatchedConsistency
              (K := K) (F := F) (m := m) (d0 := d0) B A c →
        ∃ P : MvPolynomial (Fin m) F,
          P.totalDegree ≤ m * d0 ∧
            γ - (8 * (m : ℝ) - 10) * mrLemma9DimensionThetaExact K F m d0 ≤
              lowDegreeAgreementProb B P) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        plowDimLemma9FixedCorePatchedConsistency
            (K := K) (F := F) (m := m) (d0 := d0) B A c -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBoundPaper K F m d0) ≤
            lowDegreeAgreementProb B P := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide : 2 ≤ 3) hm3
  have hloss_nonneg :
      0 ≤ mrPlanePointSoundnessConstant *
        mrTheorem21DeltaLowerBoundPaper K F m d0 := by
    have hnn : 0 ≤ mrTheorem21DeltaLowerBoundPaper K F m d0 :=
      mrTheorem21DeltaLowerBoundPaper_nonneg' (K := K) (F := F) (m := m) (d0 := d0)
    unfold mrPlanePointSoundnessConstant
    linarith
  by_cases hweak :
      plowDimLemma9FixedCorePatchedConsistency
          (K := K) (F := F) (m := m) (d0 := d0) B A c ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0
  · refine ⟨0, by simp, ?_⟩
    have hagree_nonneg :
        0 ≤ lowDegreeAgreementProb B (0 : MvPolynomial (Fin m) F) :=
      eventProb_nonneg _
    linarith
  · have hpositive := lt_of_not_ge hweak
    have hcons_pos :
        0 < plowDimLemma9FixedCorePatchedConsistency
          (K := K) (F := F) (m := m) (d0 := d0) B A c :=
      lt_of_le_of_lt hloss_nonneg hpositive
    rcases hclaim2 hcons_pos (le_refl _) with ⟨P, hPdeg, hPagree⟩
    refine ⟨P, hPdeg, ?_⟩
    have hclaimLoss :
        (8 * (m : ℝ) - 10) * mrLemma9DimensionThetaExact K F m d0 ≤
          mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 :=
      lemma9_claimTwo_loss_le_planePointSoundnessScale_exact
        (K := K) (F := F) (m := m) (d := d0) hm2
    linarith

/-- The Lemma 10.1 high-degree decoding certificate at the paper-tight error. -/
theorem highDegreeDecodingCertificate_of_lemma10_1Paper
    (H : PlowDimLemma10_1SpacePointDecoderPaper K F m d0) (hm3 : 3 ≤ m) :
    DeterministicSpacePointNonzeroGlobalDecodingCertificate
      K F m d0 (m * d0)
        (mrPlanePointSoundnessConstant *
          mrTheorem21DeltaLowerBoundPaper K F m d0) where
  decodes := by
    intro B A
    exact H hm3 B A

/-! ### Paper-tight parameter arithmetic -/

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The paper-tight MR Theorem 21 threshold is positive in positive dimension. -/
theorem mrTheorem21DeltaLowerBoundPaper_pos' (hm : 0 < m) :
    0 < mrTheorem21DeltaLowerBoundPaper K F m d0 := by
  have hcardK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
  have hK : 0 < mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrEighthRoot_pos (by positivity)
  have hF : 0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  unfold mrTheorem21DeltaLowerBoundPaper
  nlinarith

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- `mrTheorem21DeltaLowerBound` is at most `8` times `mrTheorem21DeltaLowerBoundPaper`. -/
theorem mrTheorem21DeltaLowerBound_le_eight_mul_paper' :
    mrTheorem21DeltaLowerBound K F m d0 ≤
      8 * mrTheorem21DeltaLowerBoundPaper K F m d0 := by
  have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hF : 0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  unfold mrTheorem21DeltaLowerBound mrTheorem21DeltaLowerBoundPaper
  nlinarith


omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
If `384·Δ_paper < 1` then `Δ < 2`: indeed `Δ_paper < 1/384`, hence
`Δ ≤ 8·Δ_paper < 1/48`. -/
theorem mrTheorem21DeltaLowerBound_lt_two_of_paperSubspaceLoss_lt_one
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < 1) :
    mrTheorem21DeltaLowerBound K F m d0 < 2 := by
  have hle :=
    mrTheorem21DeltaLowerBound_le_eight_mul_paper'
      (K := K) (F := F) (m := m) (d0 := d0)
  unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant at hsmall
  linarith

/-- The heaviness threshold of MR Lemma 10.2 at the paper's constants:
`ε_paper / 4 = 2⁵ · Δ_paper`. -/
def plowDimLemma10_2HighDegreeHeavyThresholdPaper
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  plowDimLemma10_2PaperEpsilon K F m d0 / 4

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The paper-tight heaviness threshold is positive in positive dimension. -/
theorem plowDimLemma10_2HighDegreeHeavyThresholdPaper_pos (hm : 0 < m) :
    0 < plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0 := by
  have h := mrTheorem21DeltaLowerBoundPaper_pos' (K := K) (F := F) (m := m) (d0 := d0) hm
  unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper plowDimLemma10_2PaperEpsilon
  unfold mrPlanePointSoundnessConstant
  linarith

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- If `384·Δ_paper < 1`, the paper-tight heaviness threshold is below `2`. -/
theorem plowDimLemma10_2HighDegreeHeavyThresholdPaper_lt_two_of_subspaceLoss_lt_one
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < 1) :
    plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0 < 2 := by
  have hpaper_le := mrTheorem21DeltaLowerBoundPaper_le (K := K) (F := F) (m := m) (d := d0)
  have hnonneg : 0 ≤ mrTheorem21DeltaLowerBoundPaper K F m d0 :=
    mrTheorem21DeltaLowerBoundPaper_nonneg' (K := K) (F := F) (m := m) (d0 := d0)
  unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper plowDimLemma10_2PaperEpsilon
  unfold mrPlanePointSoundnessConstant
  unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant at hsmall
  linarith

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The field-size condition for the Plotkin bound at the paper-tight threshold: if `Δ < 2` then
`m d0/|F| ≤ τ_paper²/4`.  This holds because `√(m d0/|F|) ≤ Δ_paper`
(`sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBoundPaper`), so
`4·√(m d0/|F|) ≤ 4·Δ_paper ≤ 32·Δ_paper = τ_paper`. -/
theorem highDegree_div_card_le_paperTightThreshold_sq_div_four
    (hm : 0 < m)
    (hdelta_lt_two : mrTheorem21DeltaLowerBound K F m d0 < 2) :
    ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      (plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0) ^ (2 : ℕ) / 4 := by
  have ha_nonneg : 0 ≤ ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by positivity
  have heps0_le :=
    sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBoundPaper
      (K := K) (F := F) (m := m) (d0 := d0) hm hdelta_lt_two
  have hthreshold :
      4 * Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0 := by
    have hnonneg : 0 ≤ mrTheorem21DeltaLowerBoundPaper K F m d0 :=
      mrTheorem21DeltaLowerBoundPaper_nonneg' (K := K) (F := F) (m := m) (d0 := d0)
    unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper plowDimLemma10_2PaperEpsilon
    unfold mrPlanePointSoundnessConstant
    linarith
  exact le_delta_sq_div_four_of_four_sqrt_le ha_nonneg hthreshold

/-- The canonical list of all polynomials of total degree at most `m · d0` agreeing with `B` on
at least a `τ_paper = 2⁵ · Δ_paper` fraction of points, defined when `384·Δ_paper < 1`. -/
def canonicalHighDegreeSpacePointPaperTightHeavyList
    (B : ManifoldAmbient F m → F)
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < 1) :
    LowDegreeHeavyList (K := F) (n := m) B (m * d0)
      (plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0) :=
  canonicalHighDegreeSpacePointHeavyListOfDelta
    (F := F) (m := m) (d0 := d0) B
    (plowDimLemma10_2HighDegreeHeavyThresholdPaper_pos
      (K := K) (F := F) (m := m) (d0 := d0) hm)
    (plowDimLemma10_2HighDegreeHeavyThresholdPaper_lt_two_of_subspaceLoss_lt_one
      (K := K) (F := F) (m := m) (d0 := d0) hsmall)
    (highDegree_div_card_le_paperTightThreshold_sq_div_four
      (K := K) (F := F) (m := m) (d0 := d0) hm
      (mrTheorem21DeltaLowerBound_lt_two_of_paperSubspaceLoss_lt_one
        (K := K) (F := F) (m := m) (d0 := d0) hsmall))

omit [Algebra K F] [Fintype Fˣ] in
/-- The paper-tight high-degree list has size at most `8 / ε_paper`. -/
theorem canonicalHighDegreeSpacePointPaperTightHeavyList_card_le_eight_div_epsilon
    (B : ManifoldAmbient F m → F)
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < 1) :
    (((canonicalHighDegreeSpacePointPaperTightHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℕ) : ℝ) ≤
      8 / plowDimLemma10_2PaperEpsilon K F m d0 := by
  classical
  have hτ_pos :=
    plowDimLemma10_2HighDegreeHeavyThresholdPaper_pos
      (K := K) (F := F) (m := m) (d0 := d0) hm
  have hfield :=
    highDegree_div_card_le_paperTightThreshold_sq_div_four
      (K := K) (F := F) (m := m) (d0 := d0) hm
      (mrTheorem21DeltaLowerBound_lt_two_of_paperSubspaceLoss_lt_one
        (K := K) (F := F) (m := m) (d0 := d0) hsmall)
  have hcard :=
    LowDegreeHeavyList.card_le_two_div_tau
      (K := F) (n := m) (d := m * d0)
      (canonicalHighDegreeSpacePointPaperTightHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall)
      hτ_pos hfield
  have heq :
      2 / plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0 =
        8 / plowDimLemma10_2PaperEpsilon K F m d0 := by
    unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper
    have hpos : 0 < plowDimLemma10_2PaperEpsilon K F m d0 := by
      unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper at hτ_pos
      linarith
    field_simp
    norm_num
  rw [← heq]
  exact hcard

/-! ### The generic pointwise explanation step -/

/--
The pointwise explanation step of MR Lemma 10.2 for an arbitrary candidate set: if every
`P ∈ Good` has total degree at most `m · d0` and the probability of accepting outside `Good` is at
most `listError`, then on average over views the local test rejects or some candidate explains
the view with probability at least `1 − (listError + 1/|F| + |Good| · spot)`, where `spot` is the
degree-spotting threshold.  This generalizes
`avg_spacePointLemma10_2PointwiseExactExplanationCanonical_ge`, which uses the canonical list and
its Lemma 10.1 bound; it is used with both thresholds. -/
theorem avg_spacePointLemma10_2PointwiseExactExplanation_generic_ge
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F))
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0)
    {listError : ℝ}
    (houtside :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toLowDegreeManifoldLDTOracle Good ≤ listError) :
    1 -
        (listError + 1 / (Fintype.card F : ℝ) +
          (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0) ≤
      Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          ¬ spacePointLemma10_2LocalAccepts
              (K := K) (F := F) (m := m) (d0 := d0) B A view a ∨
            ListSoundness.goodIndexedEvent Good
              (spacePointLemma10_2ViewExplains
                (K := K) (F := F) (m := m) (d0 := d0) A)
              view)) := by
  classical
  let Bad : ManifoldLDTView K F m × (Fin 3 → F) → Prop := fun sample =>
    spacePointLemma10_2LocalAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A sample.1 sample.2 ∧
      ¬ ListSoundness.goodIndexedEvent Good
        (spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A)
        sample.1
  let GoodPoint : ManifoldLDTView K F m × (Fin 3 → F) → Prop := fun sample =>
    ¬ spacePointLemma10_2LocalAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A sample.1 sample.2 ∨
      ListSoundness.goodIndexedEvent Good
        (spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A)
        sample.1
  have hbad_avg :
      Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F => Bad (view, a))) ≤
        listError + 1 / (Fintype.card F : ℝ) +
          (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    have hfailure :=
      avg_spacePointLemma10_2PointwiseExactExplanationFailure_le_outside_add_collision
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A Good hdegree
    have havg :=
      avg_spacePointLemma10_2LocalOutsideList_le_nonzeroOutside_add_inv_card
        (K := K) (F := F) (m := m) (d0 := d0) B A Good
    dsimp [Bad] at hfailure ⊢
    linarith
  have hbad_prod :
      eventProb Bad ≤
        listError + 1 / (Fintype.card F : ℝ) +
          (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    rw [eventProb_prod_eq_avg_right]
    exact hbad_avg
  have hgood_eq : eventProb GoodPoint = 1 - eventProb Bad := by
    have hnot : (fun sample : ManifoldLDTView K F m × (Fin 3 → F) =>
        ¬ Bad sample) = GoodPoint := by
      funext sample
      by_cases haccept :
          spacePointLemma10_2LocalAccepts
            (K := K) (F := F) (m := m) (d0 := d0) B A sample.1 sample.2
      · by_cases hgood :
            ListSoundness.goodIndexedEvent Good
              (spacePointLemma10_2ViewExplains
                (K := K) (F := F) (m := m) (d0 := d0) A)
              sample.1 <;>
          simp [Bad, GoodPoint, haccept, hgood]
      · simp [Bad, GoodPoint, haccept]
    rw [← hnot]
    exact eventProb_not_eq_one_sub Bad
  have hgood_avg :
      eventProb GoodPoint =
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (fun a : Fin 3 → F => GoodPoint (view, a))) := by
    rw [eventProb_prod_eq_avg_right]
  rw [← hgood_avg, hgood_eq]
  linarith

/-! ### The paper-tight outside-list bound -/

/--
For any complete heavy list at a threshold `τ ≥ 0`, the probability of accepting with a
polynomial outside the list is at most `2⁷ · Δ_paper + τ + (m d0 + 1)/|F|`, given Lemma 10.1 at
the paper's error.  The last term is the collision loss of the coordinate-power patching. -/
theorem manifoldNonzeroOutsideListAcceptProb_le_paperTightListError
    (H10_1P : PlowDimLemma10_1SpacePointDecoderPaper K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) {τ : ℝ}
    (Hlist : LowDegreeHeavyList (K := F) (n := m) B (m * d0) τ)
    (hτ_nonneg : 0 ≤ τ) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toLowDegreeManifoldLDTOracle Hlist.candidates ≤
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 + τ +
        (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hbound :=
    DeterministicSpacePointNonzeroGlobalDecodingCertificate.outside_heavyList_accept_prob_le_of_global_coordinatePower
      (K := K) (F := F) (m := m) (d0 := d0) (D := m * d0)
      B A Hlist
      (highDegreeDecodingCertificate_of_lemma10_1Paper
        (K := K) (F := F) (m := m) (d0 := d0) H10_1P hm3)
      hm hτ_nonneg
  refine le_trans ?_ hbound
  unfold manifoldNonzeroOutsideListAcceptProb
  apply eventProb_mono
  intro R hR
  refine ⟨?_, hR.2⟩
  rw [DeterministicSpacePointOracle.deterministicSpacePointNonzeroAccepts_iff_dependent_or_manifoldNonzeroLDTAccepts
    (K := K) (F := F) (m := m) B A R]
  exact Or.inr hR.1

/-! ### The paper-tight Lemma 10.2 target and assembly -/

/-- The target agreement in MR Lemma 10.2 at the paper's constant: the space-vs-point
acceptance probability minus `384 · Δ_paper`. -/
def plowDimLemma10_2TargetAgreementPaper
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) : ℝ :=
  eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
    (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0)

omit [Algebra K F] [Fintype Fˣ] in
/--
Pruning loss at the paper-tight threshold: the paper-tight list has at most `8/ε_paper`
elements and the degree-spotting threshold is at most `ε₀ · ε_paper / 8`, so their product is
at most `ε₀`. -/
theorem canonicalHighDegreeSpacePointPaperTightHeavyList_pruneBudget_le_epsilon0
    (hm : 0 < m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < 1)
    (B : ManifoldAmbient F m → F) :
    ((canonicalHighDegreeSpacePointPaperTightHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℝ) *
        plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
      plowDimLemma10_2Epsilon0 F m d0 := by
  classical
  let t : ℝ :=
    ((canonicalHighDegreeSpacePointPaperTightHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℝ)
  have heps0_nonneg : 0 ≤ plowDimLemma10_2Epsilon0 F m d0 := by
    unfold plowDimLemma10_2Epsilon0
    positivity
  have hdelta_lt_two :=
    mrTheorem21DeltaLowerBound_lt_two_of_paperSubspaceLoss_lt_one
      (K := K) (F := F) (m := m) (d0 := d0) hsmall
  -- `spot ≤ 2 a = 2 ε₀² ≤ ε₀ · (ε_paper / 8)` since `ε₀ ≤ Δ_paper = ε_paper/128`.
  have hspot_core :
      plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
        plowDimLemma10_2Epsilon0 F m d0 *
          plowDimLemma10_2PaperEpsilon K F m d0 / 8 := by
    have hcardF_pos : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
    have ha_sq :
        (plowDimLemma10_2Epsilon0 F m d0) ^ (2 : ℕ) =
          ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      unfold plowDimLemma10_2Epsilon0
      rw [Real.sq_sqrt]
      positivity
    have hprod_pos : 0 < m * d0 := Nat.mul_pos hm hd0
    have hone_le_prod : (1 : ℝ) ≤ ((m * d0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hprod_pos
    have hinv_le_a :
        1 / (Fintype.card F : ℝ) ≤ ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      rw [div_le_div_iff₀ hcardF_pos hcardF_pos]
      nlinarith
    have hthreshold_le :
        plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
          2 * (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
      unfold plowDimLemma10_2DegreeSpottingThreshold
      linarith
    have heps0_le_paper :=
      sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBoundPaper
        (K := K) (F := F) (m := m) (d0 := d0) hm hdelta_lt_two
    have heps0_le : plowDimLemma10_2Epsilon0 F m d0 ≤
        mrTheorem21DeltaLowerBoundPaper K F m d0 := by
      unfold plowDimLemma10_2Epsilon0
      exact heps0_le_paper
    have hscale :
        2 * plowDimLemma10_2Epsilon0 F m d0 ≤
          plowDimLemma10_2PaperEpsilon K F m d0 / 8 := by
      unfold plowDimLemma10_2PaperEpsilon mrPlanePointSoundnessConstant
      linarith
    have hmul :
        plowDimLemma10_2Epsilon0 F m d0 * (2 * plowDimLemma10_2Epsilon0 F m d0) ≤
          plowDimLemma10_2Epsilon0 F m d0 *
            (plowDimLemma10_2PaperEpsilon K F m d0 / 8) :=
      mul_le_mul_of_nonneg_left hscale heps0_nonneg
    nlinarith [ha_sq, hthreshold_le, hmul]
  by_cases hzero :
      (canonicalHighDegreeSpacePointPaperTightHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card = 0
  · simp [hzero]
    exact heps0_nonneg
  · have ht_pos : 0 < t := by
      dsimp [t]
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have ht_le : t ≤ 8 / plowDimLemma10_2PaperEpsilon K F m d0 :=
      canonicalHighDegreeSpacePointPaperTightHeavyList_card_le_eight_div_epsilon
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
    have heps_pos : 0 < plowDimLemma10_2PaperEpsilon K F m d0 := by
      have := plowDimLemma10_2HighDegreeHeavyThresholdPaper_pos
        (K := K) (F := F) (m := m) (d0 := d0) hm
      unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper at this
      linarith
    have hscale : plowDimLemma10_2PaperEpsilon K F m d0 / 8 ≤ 1 / t := by
      rw [le_div_iff₀ ht_pos]
      have hright : (8 / plowDimLemma10_2PaperEpsilon K F m d0) *
          (plowDimLemma10_2PaperEpsilon K F m d0 / 8) = 1 := by
        field_simp
      nlinarith [ht_le, heps_pos]
    have hmul :
        plowDimLemma10_2Epsilon0 F m d0 *
            (plowDimLemma10_2PaperEpsilon K F m d0 / 8) ≤
          plowDimLemma10_2Epsilon0 F m d0 * (1 / t) :=
      mul_le_mul_of_nonneg_left hscale heps0_nonneg
    have hfinal :
        plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
          plowDimLemma10_2Epsilon0 F m d0 / t := by
      calc
        plowDimLemma10_2DegreeSpottingThreshold F m d0
            ≤ plowDimLemma10_2Epsilon0 F m d0 *
                plowDimLemma10_2PaperEpsilon K F m d0 / 8 := hspot_core
        _ = plowDimLemma10_2Epsilon0 F m d0 *
              (plowDimLemma10_2PaperEpsilon K F m d0 / 8) := by ring
        _ ≤ plowDimLemma10_2Epsilon0 F m d0 * (1 / t) := hmul
        _ = plowDimLemma10_2Epsilon0 F m d0 / t := by ring
    calc
      t * plowDimLemma10_2DegreeSpottingThreshold F m d0
          ≤ t * (plowDimLemma10_2Epsilon0 F m d0 / t) :=
            mul_le_mul_of_nonneg_left hfinal (le_of_lt ht_pos)
      _ = plowDimLemma10_2Epsilon0 F m d0 := by
            field_simp

omit [Algebra K F] [Fintype Fˣ] in
/--
The useful sublist of the paper-tight heavy list has at most `4 / δList` elements.  This bound
has no slack: the list has at most `2/τ_paper = 8/ε_paper` elements, and
`4/δList = 4/(ε_paper/2) = 8/ε_paper`. -/
theorem canonicalHighDegreeSpacePointPaperTightUsefulSublist_card_le_four_div_deltaList
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop) :
    (((usefulSublist
        (canonicalHighDegreeSpacePointPaperTightHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
        Explains
        (plowDimLemma10_2DegreeSpottingThreshold F m d0)).card : ℕ) : ℝ) ≤
      4 / plowDimLemma10_2PaperDeltaList K F m d0 := by
  classical
  let H :=
    canonicalHighDegreeSpacePointPaperTightHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  let θ := plowDimLemma10_2DegreeSpottingThreshold F m d0
  have hsub_nat :
      (usefulSublist H.candidates Explains θ).card ≤ H.candidates.card :=
    Finset.card_le_card (by
      intro P hP
      exact (mem_usefulSublist_iff.1 hP).1)
  have hsub : ((usefulSublist H.candidates Explains θ).card : ℝ) ≤
      (H.candidates.card : ℝ) := by exact_mod_cast hsub_nat
  have hH : (H.candidates.card : ℝ) ≤ 8 / plowDimLemma10_2PaperEpsilon K F m d0 :=
    canonicalHighDegreeSpacePointPaperTightHeavyList_card_le_eight_div_epsilon
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  have heps_pos : 0 < plowDimLemma10_2PaperEpsilon K F m d0 := by
    have := plowDimLemma10_2HighDegreeHeavyThresholdPaper_pos
      (K := K) (F := F) (m := m) (d0 := d0) hm
    unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper at this
    linarith
  have hbudget :
      8 / plowDimLemma10_2PaperEpsilon K F m d0 =
        4 / plowDimLemma10_2PaperDeltaList K F m d0 := by
    unfold plowDimLemma10_2PaperDeltaList
    field_simp
    norm_num
  calc
    (((usefulSublist
        (canonicalHighDegreeSpacePointPaperTightHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
        Explains
        (plowDimLemma10_2DegreeSpottingThreshold F m d0)).card : ℕ) : ℝ)
        = ((usefulSublist H.candidates Explains θ).card : ℝ) := by rfl
    _ ≤ (H.candidates.card : ℝ) := hsub
    _ ≤ 8 / plowDimLemma10_2PaperEpsilon K F m d0 := hH
    _ = 4 / plowDimLemma10_2PaperDeltaList K F m d0 := hbudget

/--
MR Lemma 10.2 at the paper's constant, when the target is positive: given Lemma 10.1 at the
paper's error, `m ≥ 3`, `d0 > 0`, `384 · Δ_paper < 1`, a positive target agreement
`plowDimLemma10_2TargetAgreementPaper` and the sampler hypothesis
`plowDimLemma10_2PaperChebyshevSamplerBudget`, there is a polynomial of total degree at most
`d0` whose agreement with `B` is at least the target.

All parameters are taken at the paper's constants: heaviness threshold
`τ_paper = 2⁵ · Δ_paper`, sampler radius `ε_paper / 2 = 2⁶ · Δ_paper`, list-size bound
`4/δList = 8/ε_paper`.  The final inequality is
`ε_paper + 4·Δ + δPrune + ε₀ ≤ 384 · Δ_paper`; see the module docstring. -/
theorem plowDim_lemma10_2_paperTightDegreeConsolidation_of_paperSamplerBudget
    (H10_1P : PlowDimLemma10_1SpacePointDecoderPaper K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (htarget_pos :
      0 < plowDimLemma10_2TargetAgreementPaper
        (K := K) (F := F) (m := m) (d0 := d0) B A)
    (hSampler : plowDimLemma10_2PaperChebyshevSamplerBudget K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        plowDimLemma10_2TargetAgreementPaper
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
            lowDegreeAgreementProb B P := by
  classical
  let H :=
    canonicalHighDegreeSpacePointPaperTightHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  let Accept : ManifoldLDTView K F m → (Fin 3 → F) → Prop := fun view a =>
    spacePointLemma10_2LocalAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A view a
  let Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop :=
    spacePointLemma10_2ViewExplains
      (K := K) (F := F) (m := m) (d0 := d0) A
  let density : MvPolynomial (Fin m) F → ManifoldLDTView K F m → ℝ :=
    spacePointLemma10_2ViewDensity (K := K) (F := F) (m := m) B
  let δp : ℝ := mrTheorem21DeltaLowerBoundPaper K F m d0
  let δ : ℝ := mrTheorem21DeltaLowerBound K F m d0
  let eps : ℝ := plowDimLemma10_2PaperEpsilon K F m d0
  let eps0 : ℝ := plowDimLemma10_2Epsilon0 F m d0
  let invF : ℝ := 1 / (Fintype.card F : ℝ)
  let a : ℝ := ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let target : ℝ :=
    plowDimLemma10_2TargetAgreementPaper
      (K := K) (F := F) (m := m) (d0 := d0) B A
  let listError : ℝ :=
    mrPlanePointSoundnessConstant * δp +
      plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0 +
      (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let δPrune : ℝ :=
    listError + invF + (H.candidates.card : ℝ) *
      plowDimLemma10_2DegreeSpottingThreshold F m d0
  let μ : ℝ :=
    plowDimLemma10_2TargetAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A +
      (mrSubspacePointSoundnessConstant - 4) * δ
  -- Basic parameter facts.
  have hδp_pos : 0 < δp :=
    mrTheorem21DeltaLowerBoundPaper_pos' (K := K) (F := F) (m := m) (d0 := d0) hm
  have heps_eq : eps = 128 * δp := rfl
  have heps_pos : 0 < eps := by rw [heps_eq]; linarith
  have hδ_le : δ ≤ 8 * δp :=
    mrTheorem21DeltaLowerBound_le_eight_mul_paper'
      (K := K) (F := F) (m := m) (d0 := d0)
  have hδp_le_δ : δp ≤ δ :=
    mrTheorem21DeltaLowerBoundPaper_le (K := K) (F := F) (m := m) (d := d0)
  have hδ_small : δ < 1 := by
    have h := hsmall
    unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant at h
    have hnn : 0 ≤ δ := mrTheorem21DeltaLowerBound_nonneg K F m d0
    dsimp [δ] at hnn ⊢
    linarith
  have heps0_nonneg : 0 ≤ eps0 := by
    dsimp [eps0, plowDimLemma10_2Epsilon0]; exact Real.sqrt_nonneg _
  have heps0_le_δp : eps0 ≤ δp :=
    sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBoundPaper
      (K := K) (F := F) (m := m) (d0 := d0) hm
      (mrTheorem21DeltaLowerBound_lt_two_of_paperSubspaceLoss_lt_one
        (K := K) (F := F) (m := m) (d0 := d0) hsmall)
  have ha_eq : eps0 ^ (2 : ℕ) = a := by
    dsimp [eps0, a, plowDimLemma10_2Epsilon0]
    rw [Real.sq_sqrt]; positivity
  have heps0_le_one : eps0 ≤ 1 := by
    dsimp [δp] at heps0_le_δp
    dsimp [δ] at hδp_le_δ hδ_small
    linarith
  have ha_le_eps0 : a ≤ eps0 := by nlinarith [ha_eq, heps0_nonneg, heps0_le_one]
  have hinvF_le_a : invF ≤ a := by
    have hcardF_pos : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
    have hone_le_prod : (1 : ℝ) ≤ ((m * d0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hm hd0)
    dsimp [invF, a]
    rw [div_le_div_iff₀ hcardF_pos hcardF_pos]
    nlinarith
  have hcollision_eq :
      (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) = a + invF := by
    dsimp [a, invF]
    norm_num [Nat.cast_add, Nat.cast_mul]
    ring
  have hprune :
      (H.candidates.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤ eps0 :=
    canonicalHighDegreeSpacePointPaperTightHeavyList_pruneBudget_le_epsilon0
      (K := K) (F := F) (m := m) (d0 := d0) hm hd0 hsmall B
  -- `δPrune ≤ 160 δp + a + 2 invF + ε₀`.
  have hδPrune_le : δPrune ≤ 160 * δp + a + 2 * invF + eps0 := by
    have hτ : plowDimLemma10_2HighDegreeHeavyThresholdPaper K F m d0 = 32 * δp := by
      unfold plowDimLemma10_2HighDegreeHeavyThresholdPaper plowDimLemma10_2PaperEpsilon
      unfold mrPlanePointSoundnessConstant
      dsimp [δp]; ring
    dsimp [δPrune, listError]
    unfold mrPlanePointSoundnessConstant
    linarith [hprune, hτ, hcollision_eq]
  -- The main inequality: `eps + 4δ + δPrune + ε₀ ≤ 384 δp`.
  have hbudget : eps + 4 * δ + δPrune + eps0 ≤ 384 * δp := by
    rw [heps_eq]
    dsimp [δp] at hδ_le heps0_le_δp hδPrune_le ⊢
    linarith [ha_le_eps0, hinvF_le_a]
  have hrad_pos : 0 < eps / 2 := by linarith
  have hAcceptAvg :
      μ ≤ Probability.avg (fun view : ManifoldLDTView K F m => eventProb (Accept view)) := by
    dsimp [μ, Accept]
    simpa [spacePointLemma10_2ViewConsistencyMass,
      spacePointLemma10_2LocalAccepts] using
      avg_viewConsistencyMass_ge_targetAgreement_add_paperSlack
        (K := K) (F := F) (m := m) (d0 := d0) hm3 B A
  have hμ_eq :
      μ =
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          4 * δ := by
    dsimp [μ, δ, plowDimLemma10_2TargetAgreement]
    unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant
    ring
  have htarget_eq :
      target =
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          384 * δp := by
    dsimp [target, δp, plowDimLemma10_2TargetAgreementPaper]
    unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant
    ring
  have hγ : eps / 2 ≤ μ - δPrune - eps0 - (target + eps / 2) := by
    rw [hμ_eq, htarget_eq]
    linarith [hbudget]
  have hFullPointwise :
      1 - δPrune ≤
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (fun a : Fin 3 → F =>
            ¬ Accept view a ∨
              ListSoundness.goodIndexedEvent H.candidates Explains view)) := by
    have houtside :
        manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A.toLowDegreeManifoldLDTOracle H.candidates ≤ listError := by
      dsimp [listError, H]
      exact
        manifoldNonzeroOutsideListAcceptProb_le_paperTightListError
          (K := K) (F := F) (m := m) (d0 := d0) H10_1P hm hm3 B A
          (canonicalHighDegreeSpacePointPaperTightHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall)
          (le_of_lt
            (plowDimLemma10_2HighDegreeHeavyThresholdPaper_pos
              (K := K) (F := F) (m := m) (d0 := d0) hm))
    have hgen :=
      avg_spacePointLemma10_2PointwiseExactExplanation_generic_ge
        (K := K) (F := F) (m := m) (d0 := d0) hm B A H.candidates
        (fun P hP => H.degree_mem P hP) houtside
    dsimp [δPrune, Accept, Explains]
    exact hgen
  have hselected :
      ∃ P : MvPolynomial (Fin m) F,
        P ∈ usefulSublist H.candidates Explains
            ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) ∧
          P ∈ H.candidates ∧ P.totalDegree ≤ d0 ∧
            target ≤ lowDegreeAgreementProb B P := by
    exact
      spacePoint_pointwise_pruned_degreeConsolidation_selects_lowDegree_candidate
        (K := K) (F := F) (Candidate := MvPolynomial (Fin m) F)
        (m := m) (d0 := d0)
        H.candidates Accept Explains density (fun P => lowDegreeAgreementProb B P)
        (fun P => P)
        (δPrune := δPrune) (ε := eps0)
        (level := target + eps / 2) (τ := target) (rad := eps / 2) (γ := eps / 2)
        (δList := plowDimLemma10_2PaperDeltaList K F m d0)
        (H := (Fintype.card K : ℝ)) (Fbudget := (Fintype.card F : ℝ))
        (μ := μ)
        (fun P hP => H.degree_mem P hP)
        (by
          intro P _hP view hExplains
          exact
            spacePointRestrictionDegreeLE_of_spacePointLemma10_2ViewExplains
              (K := K) (F := F) (m := m) (d0 := d0) A P view hExplains)
        (by
          simpa [H, eps0, plowDimLemma10_2DegreeSpottingThreshold] using hprune)
        hFullPointwise
        hAcceptAvg
        hγ
        (by dsimp [target] at htarget_pos ⊢; linarith)
        (by
          intro P view _hP hExplains
          have hcons_le_density :=
            spacePointLemma10_2ViewConsistencyMass_le_density_of_explains
              (K := K) (F := F) (m := m) (d0 := d0) B A P view hExplains
          dsimp [Accept, density]
          simpa [spacePointLemma10_2ViewConsistencyMass,
            spacePointLemma10_2LocalAccepts] using hcons_le_density)
        hrad_pos
        (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))
        (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F))
        (by linarith)
        (by
          dsimp [Explains]
          simpa [H, plowDimLemma10_2DegreeSpottingThreshold] using
            canonicalHighDegreeSpacePointPaperTightUsefulSublist_card_le_four_div_deltaList
              (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B
              (spacePointLemma10_2ViewExplains
                (K := K) (F := F) (m := m) (d0 := d0) A))
        (by
          simpa [eps, plowDimLemma10_2PaperChebyshevSamplerBudget] using hSampler)
        (by
          intro P _hP
          dsimp [density]
          exact
            spacePointLemma10_2ViewDensity_variance_le_inv_cardK_add_inv_cardF
              (K := K) (F := F) (m := m) B P)
  rcases hselected with ⟨P, _hUseful, _hGood, hdeg, hagree⟩
  exact ⟨P, hdeg, by simpa [target] using hagree⟩

/--
MR Lemma 10.2 at the paper's constant: given Lemma 10.1 at the paper's error, `m ≥ 3` and the
sampler hypothesis `plowDimLemma10_2PaperChebyshevSamplerBudget`, there is a polynomial of
total degree at most `d0` whose agreement with `B` is at least the space-vs-point acceptance
probability minus `384 · Δ_paper`.

The cases of a nonpositive target, and of a Lemma 10.1 polynomial that already has degree at
most `d0`, are handled directly; otherwise this is
`plowDim_lemma10_2_paperTightDegreeConsolidation_of_paperSamplerBudget`. -/
theorem plowDim_lemma10_2_degreeConsolidation_of_lemma10_1Paper_of_paperSamplerBudget
    (H10_1P : PlowDimLemma10_1SpacePointDecoderPaper K F m d0)
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hSampler : plowDimLemma10_2PaperChebyshevSamplerBudget K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          (mrSubspacePointSoundnessConstant *
            mrTheorem21DeltaLowerBoundPaper K F m d0) ≤
            lowDegreeAgreementProb B P := by
  classical
  by_cases htarget :
      plowDimLemma10_2TargetAgreementPaper
        (K := K) (F := F) (m := m) (d0 := d0) B A ≤ 0
  · refine ⟨0, by simp, ?_⟩
    have hagree_nonneg :
        0 ≤ lowDegreeAgreementProb B (0 : MvPolynomial (Fin m) F) :=
      eventProb_nonneg _
    dsimp [plowDimLemma10_2TargetAgreementPaper] at htarget
    linarith
  have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  have htarget_pos :
      0 < plowDimLemma10_2TargetAgreementPaper
        (K := K) (F := F) (m := m) (d0 := d0) B A := lt_of_not_ge htarget
  have hsmallP :
      mrSubspacePointSoundnessConstant *
        mrTheorem21DeltaLowerBoundPaper K F m d0 < 1 := by
    have hprob :
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤ 1 :=
      eventProb_le_one _
    have h := htarget_pos
    dsimp [plowDimLemma10_2TargetAgreementPaper] at h
    linarith
  rcases H10_1P hm3 B A with ⟨P0, hP0deg, hP0decode⟩
  by_cases hP0_low : P0.totalDegree ≤ d0
  · refine ⟨P0, hP0_low, ?_⟩
    have hnonneg : 0 ≤ mrTheorem21DeltaLowerBoundPaper K F m d0 :=
      mrTheorem21DeltaLowerBoundPaper_nonneg' (K := K) (F := F) (m := m) (d0 := d0)
    unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant
    unfold mrPlanePointSoundnessConstant at hP0decode
    linarith
  have hd0_pos : 0 < d0 := by
    by_contra hnot
    have hd0_zero : d0 = 0 := Nat.eq_zero_of_not_pos hnot
    exact hP0_low (by simpa [hd0_zero] using hP0deg)
  rcases
      plowDim_lemma10_2_paperTightDegreeConsolidation_of_paperSamplerBudget
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1P hm hm3 hd0_pos hsmallP B A htarget_pos hSampler with
    ⟨P, hPdeg, hPagree⟩
  exact ⟨P, hPdeg, by simpa [plowDimLemma10_2TargetAgreementPaper] using hPagree⟩

/--
MR Lemma 10.2 at the paper's constant under the field-size hypothesis
`formalMR21QuarticFieldBudget`, which implies the sampler hypothesis.  This is the
paper-constant version of
`plowDim_lemma10_2_degreeConsolidation_of_lemma10_1_of_formalMR21QuarticFieldBudget`. -/
theorem plowDim_lemma10_2_degreeConsolidation_of_lemma10_1Paper_of_formalMR21QuarticFieldBudget
    (H10_1P : PlowDimLemma10_1SpacePointDecoderPaper K F m d0)
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          (mrSubspacePointSoundnessConstant *
            mrTheorem21DeltaLowerBoundPaper K F m d0) ≤
            lowDegreeAgreementProb B P := by
  have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  exact
    plowDim_lemma10_2_degreeConsolidation_of_lemma10_1Paper_of_paperSamplerBudget
      (K := K) (F := F) (m := m) (d0 := d0) H10_1P hm3 B A
      (plowDimLemma10_2PaperChebyshevSamplerBudget_of_formalMR21QuarticFieldBudget
        (K := K) (F := F) (m := m) (d0 := d0) hm hfield)

end

end
end PCP.MRLowDegree
