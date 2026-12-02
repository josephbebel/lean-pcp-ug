import UniqueGames.ConstantRegime.CompressedQary.FullAtlas.Robust
import UniqueGames.ConstantRegime.CompressedQary.Quotient.EndpointCoherenceMassF2

/-!
# Full-atlas endpoint-coherence composition

This module keeps the concrete full-atlas endpoint marginals behind a small sampler contract.
The public endpoint theorems are stated with bundled geometry/decidability data rather than
repeated `weightedMass` expressions over endpoint-projection lambdas.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionQuotientEdge
open Boolean

abbrev FullAtlasRobustDual (m : ℕ) :=
  Module.Dual F2 (AffineLabelSpace 2 m)

abbrev FullAtlasRobustGrass (m : ℕ) (j : ℕ) :=
  GrassmannAgreement.GrassmannSubspace F2 (FullAtlasRobustDual m) j

abbrev FullAtlasRobustFunctional {m j : ℕ}
    (S : FullAtlasRobustGrass m j) :=
  GrassmannAgreement.GrassmannFunctional F2 (FullAtlasRobustDual m) S

abbrev FullAtlasRobustPatchOver (m : ℕ) {j k : ℕ}
    (S : FullAtlasRobustGrass m j) :=
  GrassmannAgreement.GrassmannPatchOver F2 (FullAtlasRobustDual m) (r := j) (k := k) S

abbrev FullAtlasRobustFaceUnder (m : ℕ) {j k : ℕ}
    (W : FullAtlasRobustGrass m k) :=
  GrassmannAgreement.GrassmannFaceUnder F2 (FullAtlasRobustDual m) (r := j) W

/-- Event mass for the uniform full quotient-patch atlas. -/
@[irreducible] def fullAtlasPatchEventMass {m r : ℕ}
    (event : QuotientPatch 2 m r → Prop) [DecidablePred event] : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    event

/-- Event mass after projecting the full-atlas inter-pair sampler to its left endpoint. -/
@[irreducible] def fullAtlasInterLeftEndpointMass {m r : ℕ}
    (event : QuotientPatch 2 m r → Prop) [DecidablePred event] : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fun pair => event pair.leftPatch)

/-- Event mass after projecting the full-atlas inter-pair sampler to its right endpoint. -/
@[irreducible] def fullAtlasInterRightEndpointMass {m r : ℕ}
    (event : QuotientPatch 2 m r → Prop) [DecidablePred event] : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fun pair => event pair.rightPatch)

/-- Lower-face extension-size hypothesis used by the full-atlas Grassmann comparison layer. -/
@[irreducible] def fullAtlasPatchOverLowerCardGt (m r : ℕ) : Prop :=
  ∀ S : FullAtlasRobustGrass m (Nat.succ r - 2),
    1 <
      Fintype.card
        (FullAtlasRobustPatchOver m
          (j := Nat.succ r - 2) (k := Nat.succ r - 1) S)

/-- Marginal contract for the full-atlas endpoint sampler. -/
structure FullAtlasEndpointGeometry (m r : ℕ) where
  patchNonempty : Nonempty (QuotientPatch 2 m r)
  interPairNonempty : Nonempty (FullAtlasInterPair m r)
  leftEndpointMarginal :
    ∀ (event : QuotientPatch 2 m r → Prop) [DecidablePred event],
      fullAtlasInterLeftEndpointMass event = fullAtlasPatchEventMass event
  rightEndpointMarginal :
    ∀ (event : QuotientPatch 2 m r → Prop) [DecidablePred event],
      fullAtlasInterRightEndpointMass event = fullAtlasPatchEventMass event

/-- Extra lower-Grassmann geometry needed to compare representative agreement with pair agreement. -/
structure FullAtlasGrassmannComparisonGeometry (m r : ℕ) extends
    FullAtlasEndpointGeometry m r where
  dualPatchNonempty : Nonempty (FullAtlasDualPatch m r)
  grassSuccNonempty : Nonempty (FullAtlasRobustGrass m (Nat.succ r))
  grassLowerNonempty : Nonempty (FullAtlasRobustGrass m (Nat.succ r - 2))
  patchOverLowerCardGt : fullAtlasPatchOverLowerCardGt m r

/-- Representative-dependent decidability for the final Grassmann comparison layer. -/
structure FullAtlasRepresentativeOffDiagDecidability
    (m r : ℕ) (rep : QuotientObservationDualRepresentative m r) where
  lowerOffDiag :
    DecidablePred
      (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
        (V := FullAtlasRobustDual m) (k := Nat.succ r) rep)
  offDiag :
    DecidablePred
      (GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := FullAtlasRobustDual m) (k := Nat.succ r) rep)

namespace FullAtlasEndpointGeometry

variable {m r : ℕ}

/-- The full quotient-patch atlas as an abstract two-endpoint mass sampler. -/
def endpointSampler (geom : FullAtlasEndpointGeometry m r) :
    CompatibleEdgeMass.TwoEndpointMassSampler := by
  classical
  letI : Nonempty (QuotientPatch 2 m r) := geom.patchNonempty
  letI : Nonempty (FullAtlasInterPair m r) := geom.interPairNonempty
  exact
  { Patch := QuotientPatch 2 m r
    Pair := FullAtlasInterPair m r
    patchFintype := inferInstance
    pairFintype := inferInstance
    patchWeight := fun patch : QuotientPatch 2 m r => uniformObservationWeight patch
    pairWeight := fun pair : FullAtlasInterPair m r => uniformObservationWeight pair
    left := fun pair => pair.leftPatch
    right := fun pair => pair.rightPatch
    patchWeight_sum := uniformObservationWeight_sum_eq_one
    pairWeight_sum := uniformObservationWeight_sum_eq_one
    left_marginal := by
      intro event eventDecidable
      let : DecidablePred event := eventDecidable
      have h := geom.leftEndpointMarginal event
      unfold fullAtlasInterLeftEndpointMass fullAtlasPatchEventMass at h
      exact h
    right_marginal := by
      intro event eventDecidable
      let : DecidablePred event := eventDecidable
      have h := geom.rightEndpointMarginal event
      unfold fullAtlasInterRightEndpointMass fullAtlasPatchEventMass at h
      exact h }

/-- Endpoint-coherence predicates for a decoded full atlas and representative family. -/
def endpointCoherence
    (geom : FullAtlasEndpointGeometry m r)
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) :
    CompatibleEdgeMass.TwoEndpointCoherenceSystem geom.endpointSampler := by
  classical
  exact
  { patchGood := fullAtlasRepresentativeCoherent decoded rep
    interGood := fullAtlasInterPairAgree decoded
    representativeGood := fullAtlasInterPairRepresentativeAgree rep
    patchGoodDecidable := Classical.decPred _
    interGoodDecidable := Classical.decPred _
    representativeGoodDecidable := Classical.decPred _
    point := by
      intro pair hleft hright hinter
      exact fullAtlasInterPair_coherent_endpoints_and_agree_imply_repAgree
        decoded rep pair hleft hright hinter }

@[irreducible] def leftCoherenceBadMass
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ := by
  classical
  exact fullAtlasInterLeftEndpointMass
    (fun patch : QuotientPatch 2 m r => ¬ fullAtlasRepresentativeCoherent decoded rep patch)

@[irreducible] def rightCoherenceBadMass
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ := by
  classical
  exact fullAtlasInterRightEndpointMass
    (fun patch : QuotientPatch 2 m r => ¬ fullAtlasRepresentativeCoherent decoded rep patch)

theorem leftCoherenceBadMass_le_of_endpointCoherence
    (geom : FullAtlasEndpointGeometry m r)
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    {ζ : ℝ}
    (hcoh : 1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep) :
    leftCoherenceBadMass decoded rep ≤ ζ := by
  classical
  let : Nonempty (QuotientPatch 2 m r) := geom.patchNonempty
  have hmarg :
      leftCoherenceBadMass decoded rep =
        fullAtlasPatchEventMass
          (fun patch : QuotientPatch 2 m r =>
            ¬ fullAtlasRepresentativeCoherent decoded rep patch) := by
    unfold leftCoherenceBadMass
    exact geom.leftEndpointMarginal
      (fun patch : QuotientPatch 2 m r =>
        ¬ fullAtlasRepresentativeCoherent decoded rep patch)
  have hpatch :
      fullAtlasPatchEventMass
          (fun patch : QuotientPatch 2 m r =>
            ¬ fullAtlasRepresentativeCoherent decoded rep patch) ≤ ζ := by
    unfold fullAtlasPatchEventMass
    exact fullAtlasRepresentativeCoherenceMiss_le_of_mass_ge decoded rep hcoh
  exact le_trans (le_of_eq hmarg) hpatch

theorem rightCoherenceBadMass_le_of_endpointCoherence
    (geom : FullAtlasEndpointGeometry m r)
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    {ζ : ℝ}
    (hcoh : 1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep) :
    rightCoherenceBadMass decoded rep ≤ ζ := by
  classical
  let : Nonempty (QuotientPatch 2 m r) := geom.patchNonempty
  have hmarg :
      rightCoherenceBadMass decoded rep =
        fullAtlasPatchEventMass
          (fun patch : QuotientPatch 2 m r =>
            ¬ fullAtlasRepresentativeCoherent decoded rep patch) := by
    unfold rightCoherenceBadMass
    exact geom.rightEndpointMarginal
      (fun patch : QuotientPatch 2 m r =>
        ¬ fullAtlasRepresentativeCoherent decoded rep patch)
  have hpatch :
      fullAtlasPatchEventMass
          (fun patch : QuotientPatch 2 m r =>
            ¬ fullAtlasRepresentativeCoherent decoded rep patch) ≤ ζ := by
    unfold fullAtlasPatchEventMass
    exact fullAtlasRepresentativeCoherenceMiss_le_of_mass_ge decoded rep hcoh
  exact le_trans (le_of_eq hmarg) hpatch

theorem representativePairAgreement_ge_of_endpointCoherence
    (geom : FullAtlasEndpointGeometry m r)
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    {ξ ζ : ℝ}
    (hinter : 1 - ξ ≤ fullAtlasInterPairAgreement decoded)
    (hcoh : 1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep) :
    1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep := by
  classical
  let : Nonempty (FullAtlasInterPair m r) := geom.interPairNonempty
  have hleft :
      leftCoherenceBadMass decoded rep ≤ ζ :=
    geom.leftCoherenceBadMass_le_of_endpointCoherence decoded rep hcoh
  have hright :
      rightCoherenceBadMass decoded rep ≤ ζ :=
    geom.rightCoherenceBadMass_le_of_endpointCoherence decoded rep hcoh
  have hleftRaw :
      CompatibleEdgeMass.weightedMass
          (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
          (fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.leftPatch) ≤ ζ := by
    unfold leftCoherenceBadMass fullAtlasInterLeftEndpointMass at hleft
    exact hleft
  have hrightRaw :
      CompatibleEdgeMass.weightedMass
          (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
          (fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.rightPatch) ≤ ζ := by
    unfold rightCoherenceBadMass fullAtlasInterRightEndpointMass at hright
    exact hright
  exact CompatibleEdgeMass.weightedMass_good_ge_of_bad_cover_three
    (w := fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (good := fullAtlasInterPairRepresentativeAgree rep)
    (repBad := fun pair => ¬ fullAtlasInterPairRepresentativeAgree rep pair)
    (leftBad := fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.leftPatch)
    (rightBad := fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.rightPatch)
    (interGood := fullAtlasInterPairAgree decoded)
    (interBad := fun pair => ¬ fullAtlasInterPairAgree decoded pair)
    uniformObservationWeight_sum_eq_one
    (by intro pair; rfl)
    (by intro pair; rfl)
    (by
      intro pair hrepBad
      by_cases hleftGood : fullAtlasRepresentativeCoherent decoded rep pair.leftPatch
      · by_cases hrightGood : fullAtlasRepresentativeCoherent decoded rep pair.rightPatch
        · by_cases hinterGood : fullAtlasInterPairAgree decoded pair
          · have hrepGood :=
              fullAtlasInterPair_coherent_endpoints_and_agree_imply_repAgree
                decoded rep pair hleftGood hrightGood hinterGood
            exact False.elim (hrepBad hrepGood)
          · exact Or.inr (Or.inr hinterGood)
        · exact Or.inr (Or.inl hrightGood)
      · exact Or.inl hleftGood)
    hleftRaw hrightRaw hinter

end FullAtlasEndpointGeometry

namespace FullAtlasGrassmannComparisonGeometry

variable {m r : ℕ}

@[irreducible] def representativeGrassmannPairAgreement
    (rep : QuotientObservationDualRepresentative m r) : ℝ := by
  classical
  exact
    GrassmannAgreement.grassmannPairAgreement F2
      (FullAtlasRobustDual m)
      (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep

theorem representative_grassmannPairAgreement_ge_of_endpointCoherence
    (geom : FullAtlasGrassmannComparisonGeometry m r) (hr : 1 ≤ r)
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (dec : FullAtlasRepresentativeOffDiagDecidability m r rep)
    {ξ ζ : ℝ}
    (hinter : 1 - ξ ≤ fullAtlasInterPairAgreement decoded)
    (hcoh : 1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep) :
    1 - (ξ + 2 * ζ) ≤ representativeGrassmannPairAgreement (m := m) (r := r) rep := by
  classical
  let : Nonempty (QuotientPatch 2 m r) := geom.patchNonempty
  let : Nonempty (FullAtlasInterPair m r) := geom.interPairNonempty
  let : Nonempty (FullAtlasDualPatch m r) := geom.dualPatchNonempty
  let : Nonempty (FullAtlasRobustGrass m (Nat.succ r)) := geom.grassSuccNonempty
  let : Nonempty (FullAtlasRobustGrass m (Nat.succ r - 2)) :=
    geom.grassLowerNonempty
  let :
      DecidablePred
        (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
          (V := FullAtlasRobustDual m) (k := Nat.succ r) rep) :=
    dec.lowerOffDiag
  let :
      DecidablePred
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := FullAtlasRobustDual m) (k := Nat.succ r) rep) :=
    dec.offDiag
  have hk : 2 ≤ Nat.succ r := Nat.succ_le_succ hr
  have : Nonempty (RightQuotientPatchOffDiagBase m r) :=
    GrassmannAgreement.grassmannOffDiagSampler_nonempty_F2
      (V := FullAtlasRobustDual m) hk
  have hrepAgreement :
      1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep :=
    geom.toFullAtlasEndpointGeometry.representativePairAgreement_ge_of_endpointCoherence
      decoded rep hinter hcoh
  let S₀ : FullAtlasRobustGrass m (Nat.succ r - 2) :=
    Classical.choice geom.grassLowerNonempty
  have hcard_gt := geom.patchOverLowerCardGt
  unfold fullAtlasPatchOverLowerCardGt at hcard_gt
  exact le_trans hrepAgreement
    (by
      unfold representativeGrassmannPairAgreement
      exact fullAtlasRepresentativePairAgreement_le_grassmannPairAgreement
        (m := m) (r := r) hr rep S₀ hcard_gt)

end FullAtlasGrassmannComparisonGeometry

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
