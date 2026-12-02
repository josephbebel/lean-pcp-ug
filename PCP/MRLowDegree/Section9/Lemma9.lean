import PCP.MRLowDegree.Theorem21.Figure8Randomization
import PCP.MRLowDegree.SpacePoint.Decoding.Patching
import PCP.MRLowDegree.SpacePoint.Decoding.PaperTight
import PCP.MRLowDegree.Section9.Claim91.Steps

/-!
# Lemma 9.1, the Lemma 10.1/10.2 decoders, and the Theorem 21 list bound

This file states and proves the Section 9 and Lemma 10.1/10.2 decoding results of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, for the
represented fixed-core plane-point sampler and the deterministic nonzero space-point sampler,
and derives the Theorem 21 outside-heavy-list acceptance bound for the manifold sampler of the
paper's Figure 8.  Each result has a `_paperTight` variant whose error is stated with the
paper's own constant `mrTheorem21DeltaLowerBoundPaper`.

The proofs use the steps in `PCP.MRLowDegree.Section9.Claim91.Steps`: Claim 9.1.1 list
production, Lemma 6.3 selection, Claim 9.1.2 going-up, and the represented fixed-core sampler
comparison.  The plane-table stability hypothesis `hPatchedStable` of these theorems is
`planePoint_hPatchedStable_unconditional`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

namespace Section9

omit [Fintype Fˣ] in
/--
The plane-table stability hypothesis (`hPatchedStable`) of the Section 9 induction holds
unconditionally: the represented two-flat base-witness predicate does not depend on the word
(`PlowDimPlaneOracleFlatIndexedBaseWitness` has no field mentioning the chart word `B`), and
the patched canonical word enters only as a parameter.  Restricting the coordinate identity
flat by a two-flat `t` returns `t` (`SubfieldAffineFlat.coordIdentity_relative`), and the
flat-indexed oracle on `s` composes with that two-flat restriction through
`pullbackSubfieldAffineFlat_relative`.  Hence the stability of `(s, B', A')` gives, field by
field, the stability of the patched identity-flat instance, with `local_eq` rewritten across
the oracle pullback identity.

Because the predicate does not depend on the word, the degree margin `hdeg` and the dimension
bound `2 ≤ q` are not used.  The decoding and acceptance theorems below take `hPatchedStable`
as an explicit hypothesis, and this theorem discharges it.
-/
theorem planePoint_hPatchedStable_unconditional :
    ∀ {q : ℕ}, 2 ≤ q →
      ∀ {m' : ℕ}
        (s : SubfieldAffineFlat K F q m')
        (B' : ManifoldAmbient F m' → F)
        (A' : PlowDimPlanePointOracle K F m' d0)
        (_hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B' A' →
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0)
            (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
            (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
              (K := K) (F := F) (d0 := d0) s B' _hdeg)
            (PCP.MRLowDegree.Section6.planeOracleFlatOracle
              (K := K) (F := F) (d0 := d0) s A') := by
  intro q _hq m' s B' A' _hdeg hstable t
  -- `coordIdentity.relative t = t`, so the target two-flat is just `t`.
  rw [SubfieldAffineFlat.coordIdentity_relative (K := K) (F := F) t]
  obtain ⟨data⟩ := hstable t
  refine ⟨{ witness := data.witness, degree_le := data.degree_le, local_eq := ?_ }⟩
  intro sample hbad
  -- The flat-indexed oracle on `s` is the pullback; compose through `t`.
  rw [PCP.MRLowDegree.Section6.planeOracleFlatOracle,
    ← PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative]
  exact data.local_eq sample hbad

omit [Fintype Fˣ] in
/--
Lemma 9.1 for the fixed-core patched plane-point sampler: for `m ≥ 3`, `d₀ ≥ 1`,
`|K| ≥ 2⁴⁸` and `2²⁰·m·d₀ ≤ |F|`, if the patched oracle is accepted with probability `p`, some
polynomial of degree `≤ m·d₀` agrees with `B` on at least `p − C·Δ` of the points
(`C = mrPlanePointSoundnessConstant`, `Δ = mrTheorem21DeltaLowerBound`).

The probability is over represented samples `(z,y₁,y₂)`, and the error term includes the
paper's dependent-direction loss.  The case `p > C·Δ` is
`lemma9_1_planePoint_highDegree_decoding_positiveBranch`; for `p ≤ C·Δ` the zero polynomial
works.
-/
theorem lemma9_1_planePoint_highDegree_decoding
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  by_cases hweak :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0
  · exact
      exists_decoder_of_eventProb_le_error
        (F := F) (m := m) B
        (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)
        (D := m * d0) hweak
  · exact
      lemma9_1_planePoint_highDegree_decoding_positiveBranch
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hF hPatchedStable B A c
        (lt_of_not_ge hweak)

/--
Lemma 10.1 high-degree decoding for the deterministic nonzero space-point sampler: under the
hypotheses of `lemma9_1_planePoint_highDegree_decoding`, if the sampler accepts with probability
`p`, some polynomial of degree `≤ m·d₀` agrees with `B` on at least `p − C·Δ` of the points.
It follows from Lemma 9.1 by comparing the sampler with a fixed-core plane-point sampler.
-/
theorem lemma10_1_spacePointNonzero_highDegree_decoding
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts
              (K := K) (F := F) (m := m) B A R) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  rcases
      exists_core_eventProb_nonzeroAccepts_le_patchedPlanePointAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A with
    ⟨c, hc⟩
  rcases
      lemma9_1_planePoint_highDegree_decoding
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hF hPatchedStable B A c with
    ⟨P, hPdeg, hPdecode⟩
  exact ⟨P, hPdeg, by linarith⟩

/--
Lemma 10.1 decoder in the paper's field-size regime: `PlowDimLemma10_1SpacePointDecoder` holds
under `|K| ≥ 2⁴⁸`, `|F| ≥ 2²⁰·m·d₀`, `d₀ ≥ 1` and the plane-table stability hypothesis
`hPatchedStable` (which `planePoint_hPatchedStable_unconditional` proves).
-/
theorem lemma10_1_spacePointNonzero_highDegree_decoder
    (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A')) :
    PlowDimLemma10_1SpacePointDecoder K F m d0 := by
  intro hm3 B A
  exact
    lemma10_1_spacePointNonzero_highDegree_decoding
      (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hF hPatchedStable B A

/--
Variant of `lemma9_1_planePoint_highDegree_decoding` at the paper's constant, stated as
`PlowDimLemma9_1PlanePointDecoderPaper`: the Lemma 9.1 plane-vs-point decoding error is the
paper's own `2⁷ · mrTheorem21DeltaLowerBoundPaper` (coefficients `1`/`1`) instead of the
conservative `2⁷ · mrTheorem21DeltaLowerBound` (coefficients `8`/`4`).

The whole Section 6/8/9 dimension induction runs at the paper's theta scale. Three choices make
this possible:

1. **The going-up cover radius** is `goingUpCoverRadius = ε₀ + (4/3)·⁴√(1/|K|)`
   (`PCP.MRLowDegree.Section8.Lemma82.CoverRadius`).  The Lemma 6.3/Corollary 5.6 cover
   condition then holds unconditionally (`(4/3)⁴ = 256/81 > 2`), so no upper bound on `|F|`
   relative to `|K|` is needed.
2. **The going-up loss multiplicity is 3** (in
   `exists_planeOracleGoingUpLinearDatum_of_geometry`): the case split is at
   `ρ + 2·s51 ≤ δ`, so the first case transports one `s51` and the Chebyshev conditions of both
   cases follow from `goingUpLinear_coverPair_budgetB` (`< ρ`) plus `ρ ≤ s51`.  Multiplicity 4
   would not work: `ρ + 4·√(51ρ) ≤ 2θ` is false at the paper's scale
   (`4·√51·2^{1/4} ≈ 33.97 > 32`), whereas `ρ + 3·√(51ρ) ≤ 2θ` holds with about 14% margin
   (`goingUpCoverRadius_tau_le_two_theta`).
3. **`mrDimensionTheta`** is the paper's `16·(⁴√(k d/|F|) + ⁸√(1/|K|))`, and the numeric
   conditions of Section 6, Section 8, the dimension-two base case and the shared field-size
   conditions are proved at that scale.  Two side conditions of the final theorems are
   correspondingly strong: the off-diagonal cubic condition is `(m d₀)²·|K|³ ≤ 2²⁰·|F|²`, and
   the close-regime raw disagreement bound is `4·θ²`.

With `mrDimensionTheta` at the paper's scale, `mrLemma9DimensionTheta` and
`mrLemma9DimensionThetaExact` have the same body, so the Claim 2 normalization
`(8m − 10)·θ + θ ≤ 2⁷·Δ_paper`
(`lemma9_claimTwo_slack_loss_le_planePointSoundnessScale_exact`, unconditional
for `m ≥ 2` with slack `144·(A + B)`) applies directly, and the case above the threshold is
`lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono_paperTight`
(`PCP.MRLowDegree.Section9.Claim91.Steps`). -/
theorem lemma9_1_planePoint_highDegree_decoder_paperTight
    (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A')) :
    PlowDimLemma9_1PlanePointDecoderPaper K F m d0 := by
  intro hm3 B A c
  by_cases hweak :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0
  · exact
      exists_decoder_of_eventProb_le_error
        (F := F) (m := m) B
        (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)
        (D := m * d0) hweak
  · exact
      lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono_paperTight
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hF hPatchedStable B A c
        (lt_of_not_ge hweak)

/--
Lemma 10.1 decoder at the paper's constant (`PlowDimLemma10_1SpacePointDecoderPaper`), obtained
from `lemma9_1_planePoint_highDegree_decoder_paperTight` by the sampler comparison (which does
not depend on the error term). -/
theorem lemma10_1_spacePointNonzero_highDegree_decoder_paperTight
    (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A')) :
    PlowDimLemma10_1SpacePointDecoderPaper K F m d0 :=
  lemma10_1SpacePointDecoderPaper_of_lemma9Paper
    (K := K) (F := F) (m := m) (d0 := d0)
    (lemma9_1_planePoint_highDegree_decoder_paperTight
      (K := K) (F := F) (m := m) (d0 := d0) hd0 hK hF hPatchedStable)

/--
Lemma 10.2 decoding for the deterministic nonzero space-point sampler, under the field-size
condition `formalMR21QuarticFieldBudget`, derived from the Lemma 10.1 decoder.
-/
theorem deterministicSpacePointNonzero_decoding
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts
              (K := K) (F := F) (m := m) B A R) -
          (mrSubspacePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P :=
  plowDim_lemma10_2_degreeConsolidation_of_lemma10_1_of_formalMR21QuarticFieldBudget
    (K := K) (F := F) (m := m) (d0 := d0)
    (lemma10_1_spacePointNonzero_highDegree_decoder
      (K := K) (F := F) (m := m) (d0 := d0) hd0 hK hFreg hPatchedStable)
    hm3 B A hfield

/--
Lemma 10.2 decoding at the paper's constant: the variant of
`deterministicSpacePointNonzero_decoding`, with the same hypotheses, whose conclusion uses
`mrTheorem21DeltaLowerBoundPaper`.  It is obtained from the Lemma 10.1 decoder at the paper's
constant together with `formalMR21QuarticFieldBudget`. -/
theorem deterministicSpacePointNonzero_decoding_paperTight
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts
              (K := K) (F := F) (m := m) B A R) -
          (mrSubspacePointSoundnessConstant *
            mrTheorem21DeltaLowerBoundPaper K F m d0) ≤
            lowDegreeAgreementProb B P :=
  plowDim_lemma10_2_degreeConsolidation_of_lemma10_1Paper_of_formalMR21QuarticFieldBudget
    (K := K) (F := F) (m := m) (d0 := d0)
    (lemma10_1_spacePointNonzero_highDegree_decoder_paperTight
      (K := K) (F := F) (m := m) (d0 := d0) hd0 hK hFreg hPatchedStable)
    hm3 B A hfield

/--
Decoding certificate (`DeterministicSpacePointNonzeroDecodingCertificate`) for the
deterministic nonzero space-point sampler, under the hypotheses of
`deterministicSpacePointNonzero_decoding`.
-/
theorem deterministicSpacePointNonzero_decodingCertificate
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    DeterministicSpacePointNonzeroDecodingCertificate K F m d0
      (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) :=
  { decodes := fun B A =>
      deterministicSpacePointNonzero_decoding
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg hPatchedStable
        B A hfield }

/--
Variant of `deterministicSpacePointNonzero_decodingCertificate` with the same hypotheses, whose
certificate error uses `mrTheorem21DeltaLowerBoundPaper` in place of
`mrTheorem21DeltaLowerBound`. -/
theorem deterministicSpacePointNonzero_decodingCertificate_paperTight
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    DeterministicSpacePointNonzeroDecodingCertificate K F m d0
      (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0) :=
  { decodes := fun B A =>
      deterministicSpacePointNonzero_decoding_paperTight
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg hPatchedStable
        B A hfield }

/--
Outside-heavy-list acceptance bound for the deterministic nonzero space-point sampler: for
`0 < δ < 2` with `mrTheorem21DeltaLowerBound ≤ δ`, the sampler accepts outside the canonical
heavy list with probability at most `mrTheorem21DeterministicErrorConstant · δ`.  It follows
from the Lemma 10.2 certificate.
-/
theorem deterministicSpacePointNonzero_outside_heavy_accept_bound
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    deterministicSpacePointNonzeroOutsideListAcceptProb
        (K := K) (F := F) (m := m) B A
        (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3) hδ_bound).candidates ≤
      mrTheorem21DeterministicErrorConstant * δ := by
  simpa [deterministicSpacePointNonzeroOutsideListAcceptProb,
    mrTheorem21DeterministicErrorConstant] using
    DeterministicSpacePointNonzeroDecodingCertificate.outside_heavy_accept_bound_of_decodingCertificate
      (K := K) (F := F) (m := m) (d0 := d0)
      (deterministicSpacePointNonzero_decodingCertificate
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg hPatchedStable hfield)
      B A hδ_pos hδ_lt_two
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3) hδ_bound

/--
Variant of `deterministicSpacePointNonzero_outside_heavy_accept_bound` in which
`mrTheorem21DeltaLowerBound` is replaced by `mrTheorem21DeltaLowerBoundPaper` in both the
`δ`-hypothesis and the heavy-list construction; the bound
`mrTheorem21DeterministicErrorConstant * δ` is unchanged. The proof uses
`outside_heavy_accept_bound_of_decodingCertificate_paperTight` and
`deterministicSpacePointNonzero_decodingCertificate_paperTight`. -/
theorem deterministicSpacePointNonzero_outside_heavy_accept_bound_paperTight
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : mrTheorem21DeltaLowerBoundPaper K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    deterministicSpacePointNonzeroOutsideListAcceptProb
        (K := K) (F := F) (m := m) B A
        (mrTheorem21CanonicalNonzeroHeavyListPaper
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm3 hδ_bound).candidates ≤
      mrTheorem21DeterministicErrorConstant * δ := by
  simpa [deterministicSpacePointNonzeroOutsideListAcceptProb,
    mrTheorem21DeterministicErrorConstant] using
    DeterministicSpacePointNonzeroDecodingCertificate.outside_heavy_accept_bound_of_decodingCertificate_paperTight
      (K := K) (F := F) (m := m) (d0 := d0)
      (deterministicSpacePointNonzero_decodingCertificate_paperTight
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg hPatchedStable hfield)
      B A hδ_pos hδ_lt_two hm3 hδ_bound

/--
Theorem 21 of Moshkovitz–Raz, outside-heavy-list form, for the nonzero manifold sampler of
Figure 8: for `0 < δ < 2` with `mrTheorem21DeltaLowerBound ≤ δ`, a low-degree manifold oracle
`A` is accepted outside the canonical heavy list with probability at most
`mrTheorem21ErrorConstant · δ`.

The proof replaces `A` by a deterministic space-point oracle
(`exists_deterministicSpacePointOracle_of_figure8RepresentationRandomization`), applies
`deterministicSpacePointNonzero_outside_heavy_accept_bound`, and absorbs the extra `1/|F| ≤ δ`.
-/
theorem theorem21_outside_heavy_accept_bound
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A
        (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3) hδ_bound).candidates ≤
      mrTheorem21ErrorConstant * δ := by
  let hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  rcases
      exists_deterministicSpacePointOracle_of_figure8RepresentationRandomization
        (K := K) (F := F) (m := m) (d0 := d0) B A H.candidates with
    ⟨A0, hfromRandomization⟩
  have hdet :
      deterministicSpacePointNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B A0 H.candidates ≤
        mrTheorem21DeterministicErrorConstant * δ := by
    simpa [H] using
      deterministicSpacePointNonzero_outside_heavy_accept_bound
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg hPatchedStable
        B A0 hδ_pos hδ_lt_two hδ_bound hfield
  have hloss :
      1 / (Fintype.card F : ℝ) ≤ δ :=
    inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d0) hm hδ_bound
  have hbudget :
      mrTheorem21DeterministicErrorConstant * δ + δ ≤
        mrTheorem21ErrorConstant * δ := by
    have hδ_nonneg : 0 ≤ δ := hδ_pos.le
    unfold mrTheorem21DeterministicErrorConstant mrTheorem21ErrorConstant
    nlinarith
  have hcombined :
      deterministicSpacePointNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B A0 H.candidates +
          1 / (Fintype.card F : ℝ) ≤
        mrTheorem21ErrorConstant * δ :=
    (add_le_add hdet hloss).trans hbudget
  simpa [H] using hfromRandomization.trans hcombined

/--
Variant of `theorem21_outside_heavy_accept_bound` in which `mrTheorem21DeltaLowerBound` is
replaced by `mrTheorem21DeltaLowerBoundPaper` (both in the `δ`-hypothesis and in the heavy-list
construction), while the constant `mrTheorem21ErrorConstant` is unchanged (it is `10^6`, not
tied to the `8`/`4` coefficients).  The proof is the same, with
`deterministicSpacePointNonzero_outside_heavy_accept_bound_paperTight` for the deterministic
bound and `inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBoundPaper_le` for the
`1/|F|` loss.  The Figure 8 representation randomization step
(`exists_deterministicSpacePointOracle_of_figure8RepresentationRandomization`)
is generic in the candidate list. -/
theorem theorem21_outside_heavy_accept_bound_paperTight
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : mrTheorem21DeltaLowerBoundPaper K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A
        (mrTheorem21CanonicalNonzeroHeavyListPaper
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm3 hδ_bound).candidates ≤
      mrTheorem21ErrorConstant * δ := by
  let H :=
    mrTheorem21CanonicalNonzeroHeavyListPaper
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm3 hδ_bound
  rcases
      exists_deterministicSpacePointOracle_of_figure8RepresentationRandomization
        (K := K) (F := F) (m := m) (d0 := d0) B A H.candidates with
    ⟨A0, hfromRandomization⟩
  have hdet :
      deterministicSpacePointNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B A0 H.candidates ≤
        mrTheorem21DeterministicErrorConstant * δ := by
    simpa [H] using
      deterministicSpacePointNonzero_outside_heavy_accept_bound_paperTight
        (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg hPatchedStable
        B A0 hδ_pos hδ_lt_two hδ_bound hfield
  have hloss :
      1 / (Fintype.card F : ℝ) ≤ δ :=
    inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBoundPaper_le
      (K := K) (F := F) (m := m) (d := d0)
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3) hδ_bound
  have hbudget :
      mrTheorem21DeterministicErrorConstant * δ + δ ≤
        mrTheorem21ErrorConstant * δ := by
    have hδ_nonneg : 0 ≤ δ := hδ_pos.le
    unfold mrTheorem21DeterministicErrorConstant mrTheorem21ErrorConstant
    nlinarith
  have hcombined :
      deterministicSpacePointNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B A0 H.candidates +
          1 / (Fintype.card F : ℝ) ≤
        mrTheorem21ErrorConstant * δ :=
    (add_le_add hdet hloss).trans hbudget
  simpa [H] using hfromRandomization.trans hcombined

end Section9

end

end
end PCP.MRLowDegree
