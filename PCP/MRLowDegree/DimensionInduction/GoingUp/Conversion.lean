import PCP.MRLowDegree.SpacePoint.Decoding.Boundary
import PCP.MRLowDegree.DimensionInduction.Selection
import PCP.LDT.SamplerVariance

/-!
# Going-up step of Lemma 9.1: conversion of its inputs

This module collects the geometric inputs of the step Claim2(k) `→` Claim1(k+1) in the proof of
Lemma 9.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*.

The step has two logically separate inputs:

* hyperplane restriction self-similarity: averaging the lower-dimensional
  restricted plane-point consistencies over affine hyperplanes dominates the
  ambient plane-point consistency;
* Section 8 going-up: once each hyperplane has a degree-`≤ kd` decoder with
  the Claim2 loss, those local decoders consolidate to one ambient polynomial
  of degree `≤ 2kd`.

The theorems below build the `HyperplaneRestrictions`, `GoingUp` and recursive
`FlatGeometry.step` objects of the dimension induction from those two inputs. The
affine-hyperplane sampler inequality is stated as a separate structure,
`PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence`.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Fintype K] [Field K] [Field F] [Algebra K F]
variable [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k d d0 : ℕ}

/-- The Claim2 loss `(8k - 10) θ_k` of dimension `k`, paid by the hyperplane decoders inside the
going-up step from dimension `k` to `k + 1`. -/
def mrLemma9GoingUpPreviousLoss
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) : ℝ :=
  (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d

namespace Claim2

variable (K F)
variable (surface : Surface F k) (d : ℕ)

/--
The local decoder promised by Claim2 at the full restricted consistency level. If that
restricted consistency is nonpositive, it is the zero polynomial; this case is harmless when
averaging over all hyperplanes.
-/
def localDecoder
    (hClaim2 : Claim2 K F surface d) :
    MvPolynomial (Fin k) F :=
  if hpos : 0 < surface.consistency then
    Classical.choose (hClaim2 hpos (le_refl surface.consistency))
  else
    0

set_option linter.unusedSectionVars false in
theorem localDecoder_totalDegree_le
    (hClaim2 : Claim2 K F surface d) :
    (localDecoder K F surface d hClaim2).totalDegree ≤ k * d := by
  classical
  by_cases hpos : 0 < surface.consistency
  · have hspec := Classical.choose_spec
      (hClaim2 hpos (le_refl surface.consistency))
    simpa [localDecoder, hpos] using hspec.1
  · simp [localDecoder, hpos]

set_option linter.unusedSectionVars false in
theorem consistency_sub_loss_le_localDecoder_agreement
    (hk : 2 ≤ k)
    (hClaim2 : Claim2 K F surface d) :
    surface.consistency - mrLemma9GoingUpPreviousLoss K F k d ≤
      surface.pointAgreement (localDecoder K F surface d hClaim2) := by
  classical
  by_cases hpos : 0 < surface.consistency
  · have hspec := Classical.choose_spec
      (hClaim2 hpos (le_refl surface.consistency))
    simpa [localDecoder, hpos, mrLemma9GoingUpPreviousLoss] using hspec.2
  · have hcons_nonpos : surface.consistency ≤ 0 := le_of_not_gt hpos
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hcoef_nonneg : 0 ≤ 8 * (k : ℝ) - 10 := by nlinarith
    have htheta_nonneg : 0 ≤ mrLemma9DimensionTheta K F k d :=
      mrLemma9DimensionTheta_nonneg K F k d
    have hloss_nonneg : 0 ≤ mrLemma9GoingUpPreviousLoss K F k d := by
      exact mul_nonneg hcoef_nonneg htheta_nonneg
    have hleft_nonpos :
        surface.consistency - mrLemma9GoingUpPreviousLoss K F k d ≤ 0 := by
      nlinarith
    exact hleft_nonpos.trans
      (by simpa [localDecoder, hpos] using surface.pointAgreement_nonneg 0)

end Claim2

/--
Section 8 consolidation in the form needed by `GoingUp`.

The field `consolidate` asserts the conclusion of Lemma 8.3 of MR: given, for each restricted
hyperplane, a decoder `localPolynomial` of degree `≤ kd` whose average agreement is at least
`γ` minus the previous-dimensional Claim2 loss, there is one ambient polynomial of degree
`≤ 2kd` whose agreement loses at most the additional `2 θ_{k+1}`.
-/
structure MRLemma9Section8ConsolidationData
    (K F : Type*) [Fintype K] [Field F] [Fintype F]
    (surfaceNext : Surface F (k + 1)) (d : ℕ) where
  consolidate :
    ∀ (hRestrict : HyperplaneRestrictions F surfaceNext d),
      letI := hRestrict.hyperplaneFintype
      Nonempty hRestrict.Hyperplane →
        ∀ (localPolynomial :
            hRestrict.Hyperplane → MvPolynomial (Fin k) F),
          (∀ h : hRestrict.Hyperplane,
            (localPolynomial h).totalDegree ≤ k * d) →
          ∀ {γ : ℝ}, 0 < γ →
            γ - mrLemma9GoingUpPreviousLoss K F k d ≤
              Probability.avg (fun h : hRestrict.Hyperplane =>
                (hRestrict.restrictedSurface h).pointAgreement
                  (localPolynomial h)) →
            ∃ P : MvPolynomial (Fin (k + 1)) F,
              P.totalDegree ≤ 2 * k * d ∧
                γ -
                    (mrLemma9GoingUpPreviousLoss K F k d +
                      2 * mrLemma9DimensionTheta K F (k + 1) d) ≤
                  surfaceNext.pointAgreement P

namespace MRLemma9Section8ConsolidationData

/--
The selected Claim2 decoders on restricted hyperplanes have average agreement
at least the ambient consistency minus the previous-dimensional Claim2 loss.
-/
theorem avg_localDecoder_agreement_ge_consistency_sub_loss
    (surfaceNext : Surface F (k + 1))
    (hk : 2 ≤ k)
    (hRestrict : HyperplaneRestrictions F surfaceNext d)
    [Nonempty hRestrict.Hyperplane]
    (hClaim2 :
      ∀ h : hRestrict.Hyperplane,
        letI := hRestrict.hyperplaneFintype
        Claim2 K F (hRestrict.restrictedSurface h) d)
    {γ : ℝ} (hγ_le : γ ≤ surfaceNext.consistency) :
    letI := hRestrict.hyperplaneFintype
    γ - mrLemma9GoingUpPreviousLoss K F k d ≤
      Probability.avg (fun h : hRestrict.Hyperplane =>
        (hRestrict.restrictedSurface h).pointAgreement
          (Claim2.localDecoder K F
            (hRestrict.restrictedSurface h) d (hClaim2 h))) := by
  classical
  let := hRestrict.hyperplaneFintype
  let loss := mrLemma9GoingUpPreviousLoss K F k d
  have hpoint :
      ∀ h : hRestrict.Hyperplane,
        (hRestrict.restrictedSurface h).consistency - loss ≤
          (hRestrict.restrictedSurface h).pointAgreement
            (Claim2.localDecoder K F
              (hRestrict.restrictedSurface h) d (hClaim2 h)) := by
    intro h
    simpa [loss] using
      Claim2.consistency_sub_loss_le_localDecoder_agreement
        (K := K) (F := F) (surface := hRestrict.restrictedSurface h)
        (d := d) hk (hClaim2 h)
  have havg_point :
      Probability.avg (fun h : hRestrict.Hyperplane =>
          (hRestrict.restrictedSurface h).consistency - loss) ≤
        Probability.avg (fun h : hRestrict.Hyperplane =>
          (hRestrict.restrictedSurface h).pointAgreement
            (Claim2.localDecoder K F
              (hRestrict.restrictedSurface h) d (hClaim2 h))) :=
    Probability.avg_le_avg' hpoint
  have hstart : γ - loss ≤ surfaceNext.consistency - loss :=
    sub_le_sub_right hγ_le loss
  have hsurface_to_avg :
      surfaceNext.consistency - loss ≤
        Probability.avg (fun h : hRestrict.Hyperplane =>
          (hRestrict.restrictedSurface h).consistency) - loss :=
    sub_le_sub_right hRestrict.consistency_le_average loss
  have havg_cons_sub :
      Probability.avg (fun h : hRestrict.Hyperplane =>
          (hRestrict.restrictedSurface h).consistency) - loss =
        Probability.avg (fun h : hRestrict.Hyperplane =>
          (hRestrict.restrictedSurface h).consistency - loss) := by
    rw [avg_sub_const]
  exact hstart.trans (hsurface_to_avg.trans (havg_cons_sub.trans_le havg_point))

/--
Convert a Section 8 consolidation theorem into the `GoingUp` field used by the dimension
induction.
-/
theorem toGoingUpData
    {surfaceNext : Surface F (k + 1)}
    (data : MRLemma9Section8ConsolidationData K F surfaceNext d)
    (hk : 2 ≤ k) :
    GoingUp K F surfaceNext d where
  going_up := by
    classical
    intro hRestrict hClaim2 γ hγ_pos hγ_le
    let := hRestrict.hyperplaneFintype
    by_cases hcard : Fintype.card hRestrict.Hyperplane = 0
    · have havg_zero :
          Probability.avg (fun h : hRestrict.Hyperplane =>
            (hRestrict.restrictedSurface h).consistency) = 0 := by
        unfold Probability.avg
        simp [hcard]
      have hsurface_nonpos : surfaceNext.consistency ≤ 0 := by
        simpa [havg_zero] using hRestrict.consistency_le_average
      have hγ_nonpos : γ ≤ 0 := by
        exact hγ_le.trans hsurface_nonpos
      nlinarith
    · have hnonempty : Nonempty hRestrict.Hyperplane :=
        Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
      let localPolynomial : hRestrict.Hyperplane → MvPolynomial (Fin k) F :=
        fun h => Claim2.localDecoder K F
          (hRestrict.restrictedSurface h) d (hClaim2 h)
      have hdegree :
          ∀ h : hRestrict.Hyperplane,
            (localPolynomial h).totalDegree ≤ k * d := by
        intro h
        exact Claim2.localDecoder_totalDegree_le
          (K := K) (F := F) (surface := hRestrict.restrictedSurface h)
          (d := d) (hClaim2 h)
      have hmass :
          γ - mrLemma9GoingUpPreviousLoss K F k d ≤
            Probability.avg (fun h : hRestrict.Hyperplane =>
              (hRestrict.restrictedSurface h).pointAgreement
                (localPolynomial h)) := by
        have : Nonempty hRestrict.Hyperplane := hnonempty
        exact avg_localDecoder_agreement_ge_consistency_sub_loss
          (K := K) (F := F) (k := k) (d := d)
          surfaceNext hk hRestrict hClaim2 hγ_le
      exact data.consolidate hRestrict hnonempty localPolynomial hdegree
        hγ_pos hmass

end MRLemma9Section8ConsolidationData

/--
Affine-hyperplane sampler lower bound for the fixed-core patched surface.

To prove Claim 9.1.2 of MR for the space-point decoder, instantiate this
structure with the finite type of ambient affine hyperplanes, the restricted
fixed-core plane-point surfaces inside each hyperplane, and the sampler
statement saying that their average consistency is at least the ambient
consistency.
-/
structure PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence
    {k : ℕ} (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) where
  Hyperplane : Type
  hyperplaneFintype : Fintype Hyperplane
  restrictedSurface : Hyperplane → Surface F k
  consistency_le_average :
    letI := hyperplaneFintype
    (plowDimLemma9FixedCorePatchedSurface
      (K := K) (F := F) (m := k + 1) (d0 := d0) B A c).consistency ≤
      Probability.avg (fun h : Hyperplane => (restrictedSurface h).consistency)

namespace PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence

/-- The `HyperplaneRestrictions` data of Lemma 9.1 obtained from the fixed-core sampler
inequality. -/
def toHyperplaneRestrictions
    {k : ℕ} {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    (data :
      PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence
        (K := K) (F := F) (d0 := d0) hk B A c) :
    HyperplaneRestrictions F
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 where
  Hyperplane := data.Hyperplane
  hyperplaneFintype := data.hyperplaneFintype
  restrictedSurface := data.restrictedSurface
  consistency_le_average := data.consistency_le_average

end PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence

/--
The sampler equivalence plus recursive flat-geometry data for every
restricted hyperplane.
-/
structure PlowDimFixedCoreHyperplaneRestrictionGeometry
    {k : ℕ} (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    extends
      PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence
        (K := K) (F := F) (d0 := d0) hk B A c where
  restricted_flatGeometry :
    ∀ h : Hyperplane,
      letI := hyperplaneFintype
      FlatGeometry K F d0 k (restrictedSurface h)

namespace PlowDimFixedCoreHyperplaneRestrictionGeometry

/-- The `HyperplaneRestrictions` data of Lemma 9.1 obtained from fixed-core restriction
geometry. -/
def toHyperplaneRestrictions
    {k : ℕ} {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    (data :
      PlowDimFixedCoreHyperplaneRestrictionGeometry
        (K := K) (F := F) (d0 := d0) hk B A c) :
    HyperplaneRestrictions F
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 :=
  PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence.toHyperplaneRestrictions
      (K := K) (F := F) (d0 := d0)
      data.toPlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence

set_option linter.unusedSectionVars false in
/--
The recursive flat geometry for a restricted hyperplane, stated against the
`HyperplaneRestrictions` produced from the sampler equivalence.
-/
theorem restrictedFlatGeometry_for_toHyperplaneRestrictions
    {k : ℕ} {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    (data :
      PlowDimFixedCoreHyperplaneRestrictionGeometry
        (K := K) (F := F) (d0 := d0) hk B A c)
    (h :
      (toHyperplaneRestrictions
        (K := K) (F := F) (d0 := d0) data).Hyperplane) :
    FlatGeometry K F d0 k
      ((toHyperplaneRestrictions
        (K := K) (F := F) (d0 := d0) data).restrictedSurface h) := by
  dsimp [toHyperplaneRestrictions,
    PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence.toHyperplaneRestrictions] at h ⊢
  exact data.restricted_flatGeometry h

/--
The going-up step of Lemma 9.1 for the fixed-core patched surface: `FlatGeometry` in dimension
`k + 1`, built by `FlatGeometry.step` from

* the affine-hyperplane sampler inequality and recursive restricted flat
  geometry;
* the Section 8 going-up consolidation `GoingUpFor`;
* the Claim1 `→` Claim2 list, degree-collapse and selection data in dimension `k+1`.
-/
theorem stepFlatGeometryOfRestrictionGoingUp
    {k : ℕ} (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (restriction :
      PlowDimFixedCoreHyperplaneRestrictionGeometry
        (K := K) (F := F) (d0 := d0) hk B A c)
    (goingUp :
      GoingUpFor K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0
        (toHyperplaneRestrictions
          (K := K) (F := F) (d0 := d0) restriction))
    (hList :
      Claim1 K F
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 →
        CandidateList K F
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (hCollapse :
      DegreeCollapse K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (hSelect :
      Selection K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0) :
    FlatGeometry K F d0 (k + 1)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  classical
  let hRestrict :=
    toHyperplaneRestrictions
      (K := K) (F := F) (d0 := d0) restriction
  refine
    FlatGeometry.step
      (K := K) (F := F) (d := d0) (k := k)
      hk hRestrict ?_ ?_ hList hCollapse hSelect
  · intro h
    exact
      restrictedFlatGeometry_for_toHyperplaneRestrictions
        (K := K) (F := F) (d0 := d0) restriction h
  · exact goingUp

/--
The same conclusion as `stepFlatGeometryOfRestrictionGoingUp`, with the going-up input given as
a Section 8 consolidation theorem `MRLemma9Section8ConsolidationData`.
-/
theorem stepFlatGeometry
    {k : ℕ} (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (restriction :
      PlowDimFixedCoreHyperplaneRestrictionGeometry
        (K := K) (F := F) (d0 := d0) hk B A c)
    (goingUp :
      MRLemma9Section8ConsolidationData K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (hList :
      Claim1 K F
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 →
        CandidateList K F
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (hCollapse :
      DegreeCollapse K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (hSelect :
      Selection K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0) :
    FlatGeometry K F d0 (k + 1)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  exact
    stepFlatGeometryOfRestrictionGoingUp
      (K := K) (F := F) (d0 := d0) hk B A c restriction
      ((goingUp.toGoingUpData (K := K) (F := F) (k := k) (d := d0) hk).toRestriction
        (toHyperplaneRestrictions
          (K := K) (F := F) (d0 := d0) restriction))
      hList hCollapse hSelect

end PlowDimFixedCoreHyperplaneRestrictionGeometry

end

end
end PCP.MRLowDegree
