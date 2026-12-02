import PCP.Hastad.Max3LinMultiplicity
import PCP.Hastad.Edge.Max3LinMultiplicity
import PCP.Hastad.PCPTheorem
import UniqueGames.ConstantRegime.Reductions.Max3LINUniformization

/-!
# Source-level uniformization for the Håstad MAX-3LIN PCP

This module connects the source-level Håstad composition theorem to the denominator-clearing
uniformization API used by the constant-regime pipeline.

The key point is that the Håstad verifier's weighted constraint distribution is the sample
distribution.  If the scheduled outer edge distribution and the scheduled noise distribution both
come with natural multiplicities, then the folded MAX-3LIN instance has natural sample
multiplicities, and hence an exact uniform cover.
-/

universe u w

namespace UniqueGames.ConstantRegime
section

section
open PCP.Hastad

/-- A copy schedule viewed as the primitive edge-sampled Håstad sample-multiplicity data. -/
def _root_.PCP.Hastad.NoiseCopySchedule.edgeProjectionSampleData
    (P : EdgeProjectionGameBundleWithMultiplicity.{u}) (N : NoiseCopySchedule) :
    EdgeSampleMultiplicityData P.G N.ρ N.hρle_one :=
  EdgeSampleMultiplicityData.ofNoiseCopies
    (G := P.G)
    (ρ := N.ρ)
    (hρ := N.hρle_one)
    P.edgeMultiplicity
    P.edge_pos
    P.edge_weight_eq
    N.falseCopies
    N.trueCopies
    N.hnoise_pos
    N.hfalse
    N.htrue

end

section
open PCP.Hastad PCP

/-- Exact uniform cover for the edge-sampled folded Håstad instance attached to a multiplicity
bundle and rational noise-copy schedule. -/
noncomputable def _root_.PCP.Hastad.EdgeProjectionGameBundleWithMultiplicity.edgeFoldedMax3LinUniformConstraintCover
    (P : EdgeProjectionGameBundleWithMultiplicity.{u}) (N : NoiseCopySchedule) :
    WeightedMax3Lin.UniformConstraintCover
      (edgeFoldedMax3Lin P.G N.ρ N.hρle_one) :=
  (N.edgeProjectionSampleData P).edgeFoldedMax3LinUniformConstraintCover

/-- The uniformized edge-sampled folded Håstad instance attached to a multiplicity bundle and
rational noise-copy schedule. -/
noncomputable def _root_.PCP.Hastad.EdgeProjectionGameBundleWithMultiplicity.edgeFoldedMax3LinUniform
    (P : EdgeProjectionGameBundleWithMultiplicity.{u}) (N : NoiseCopySchedule) :
    UniformMax3LinBundle where
  Var := FoldedQueryVar P.X P.Y P.A P.B
  varFintype := inferInstance
  I := (P.edgeFoldedMax3LinUniformConstraintCover N).toUniform
  constraintNonempty := (P.edgeFoldedMax3LinUniformConstraintCover N).coverNonempty
  isUniform := rfl

/-- Uniformization preserves the Boolean optimum of the edge-sampled folded Håstad instance. -/
theorem _root_.PCP.Hastad.EdgeProjectionGameBundleWithMultiplicity.edgeFoldedMax3LinUniform_bitValue_eq
    (P : EdgeProjectionGameBundleWithMultiplicity.{u}) (N : NoiseCopySchedule) :
    (P.edgeFoldedMax3LinUniform N).bitValue =
      (edgeFoldedMax3Lin P.G N.ρ N.hρle_one).bitValue :=
  (N.edgeProjectionSampleData P).edgeFoldedMax3LinUniformConstraintCover_bitValue_eq

end

section
open PCP.Hastad

/-- Forget an edge-unique multiplicity bundle to its underlying edge-projection multiplicity
bundle. -/
def _root_.PCP.Hastad.EdgeUniqueGameBundleWithMultiplicity.toEdgeProjectionGameBundleWithMultiplicity
    (U : EdgeUniqueGameBundleWithMultiplicity.{u}) :
    EdgeProjectionGameBundleWithMultiplicity.{u} where
  X := U.X
  Y := U.Y
  A := U.S
  B := U.S
  E := U.E
  xFintype := inferInstance
  yFintype := inferInstance
  aFintype := inferInstance
  bFintype := inferInstance
  eFintype := inferInstance
  xDecEq := inferInstance
  yDecEq := inferInstance
  aDecEq := inferInstance
  bDecEq := inferInstance
  eDecEq := inferInstance
  aNonempty := inferInstance
  bNonempty := inferInstance
  G := U.G.toEdgeProjectionGame
  edgeMultiplicity := U.edgeMultiplicity
  edge_pos := U.edge_pos
  edge_weight_eq := U.edge_weight_eq

/-- The uniformized edge-sampled folded Håstad instance attached to an edge-unique multiplicity
bundle and rational noise-copy schedule. -/
noncomputable def _root_.PCP.Hastad.EdgeUniqueGameBundleWithMultiplicity.edgeFoldedMax3LinUniform
    (U : EdgeUniqueGameBundleWithMultiplicity.{u}) (N : NoiseCopySchedule) :
    UniformMax3LinBundle :=
  U.toEdgeProjectionGameBundleWithMultiplicity.edgeFoldedMax3LinUniform N

/-- Uniformization preserves the Boolean optimum for edge-unique bundles with hidden-edge
multiplicities. -/
theorem _root_.PCP.Hastad.EdgeUniqueGameBundleWithMultiplicity.edgeFoldedMax3LinUniform_bitValue_eq
    (U : EdgeUniqueGameBundleWithMultiplicity.{u}) (N : NoiseCopySchedule) :
    (U.edgeFoldedMax3LinUniform N).bitValue =
      (edgeFoldedMax3Lin U.G.toEdgeProjectionGame N.ρ N.hρle_one).bitValue :=
  U.toEdgeProjectionGameBundleWithMultiplicity.edgeFoldedMax3LinUniform_bitValue_eq N

end

end
end UniqueGames.ConstantRegime

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

open PCP.Hastad

variable {Source : Type w} {IsYes : Source → Prop}

/-- The projection game used by a source PCP certificate with a scheduled Håstad noise parameter. -/
def scheduledProjection
    (H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule)
    (η : ℝ) (hη : 0 < η) (φ : Source) : ProjectionGameBundle.{u} :=
  H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ

/-- The edge-projection game used by a source PCP certificate with scheduled Håstad noise. -/
def scheduledEdgeProjection
    (H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule)
    (η : ℝ) (hη : 0 < η) (φ : Source) : EdgeProjectionGameBundle.{u} :=
  H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ

/--
Source-level data saying the scheduled Håstad verifier has denominator-cleared samples and a
source-uniform copied occurrence bound.
-/
structure SourceHastadSampleMultiplicityUniformizationData
    (H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule) where
  sampleData :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      SampleMultiplicityData
        (scheduledProjection H S η hη φ).G
        (S.rho η hη)
        (S.rho_le_one η hη)
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let P := scheduledProjection H S η hη φ
      let D := sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar P.X P.Y P.A P.B) := Classical.decEq _
      ∀ x : FoldedQueryVar P.X P.Y P.A P.B,
        multiplicityOccurrenceCount
          (foldedMax3Lin P.G (S.rho η hη) (S.rho_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceHastadSampleMultiplicityUniformizationData

variable {H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/-- Scheduled Håstad sample multiplicities instantiate the generic source uniformization API. -/
def toMultiplicityUniformizationCertificate
    (D : SourceHastadSampleMultiplicityUniformizationData H S) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate
      (H.toWeightedMax3LINPCPTheoremWithNoise S) where
  varDecEq := fun _ _ _ => Classical.decEq _
  multiplicity := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity
  multiplicity_pos := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity_pos
  weight_eq := by
    intro η hη φ
    exact (D.sampleData η hη φ).foldedMax3Lin_weight_eq_multiplicityDist
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := by
    intro η hη φ
    exact D.boundedMultiplicityOccurrence η hη φ

/-- Scheduled Håstad sample multiplicities give the uniform bounded-occurrence PCP certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceHastadSampleMultiplicityUniformizationData H S) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toMultiplicityUniformizationCertificate.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceHastadSampleMultiplicityUniformizationData

/-- Edge and rational-noise multiplicities for the scheduled Håstad source reduction. -/
structure SourceHastadEdgeNoiseMultiplicityData
    (H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule) where
  edgeMultiplicity :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (scheduledProjection H S η hη φ).X × (scheduledProjection H S η hη φ).Y → ℕ
  edge_pos :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ∃ e, 0 < edgeMultiplicity η hη φ e
  edge_weight_eq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (scheduledProjection H S η hη φ).G.q =
        PCP.multiplicityDist (edgeMultiplicity η hη φ) (edge_pos η hη φ)
  falseCopies : (η : ℝ) → 0 < η → ℕ
  trueCopies : (η : ℝ) → 0 < η → ℕ
  noiseCopies_pos : ∀ (η : ℝ) (hη : 0 < η), 0 < falseCopies η hη + trueCopies η hη
  noise_false_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      1 - S.rho η hη =
        (falseCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)
  noise_true_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      S.rho η hη =
        (trueCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)

namespace SourceHastadEdgeNoiseMultiplicityData

variable {H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/-- Build Håstad sample multiplicity data from edge multiplicities and rational noise copies. -/
def sampleData (D : SourceHastadEdgeNoiseMultiplicityData H S)
    (η : ℝ) (hη : 0 < η) (φ : Source) :
    SampleMultiplicityData
      (scheduledProjection H S η hη φ).G
      (S.rho η hη)
      (S.rho_le_one η hη) :=
  SampleMultiplicityData.ofNoiseCopies
    (G := (scheduledProjection H S η hη φ).G)
    (ρ := S.rho η hη)
    (hρ := S.rho_le_one η hη)
    (D.edgeMultiplicity η hη φ)
    (D.edge_pos η hη φ)
    (D.edge_weight_eq η hη φ)
    (D.falseCopies η hη)
    (D.trueCopies η hη)
    (D.noiseCopies_pos η hη)
    (D.noise_false_eq η hη)
    (D.noise_true_eq η hη)

end SourceHastadEdgeNoiseMultiplicityData

/--
Concrete source-level denominator-clearing data for Håstad: edge multiplicities, rational noise
copies, and a source-uniform occurrence bound after sample expansion.
-/
structure SourceHastadBoundedEdgeNoiseMultiplicityData
    (H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule)
    extends SourceHastadEdgeNoiseMultiplicityData H S where
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let P := scheduledProjection H S η hη φ
      let D := toSourceHastadEdgeNoiseMultiplicityData.sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar P.X P.Y P.A P.B) := Classical.decEq _
      ∀ x : FoldedQueryVar P.X P.Y P.A P.B,
        multiplicityOccurrenceCount
          (foldedMax3Lin P.G (S.rho η hη) (S.rho_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/-- Forget the edge/noise decomposition after constructing the Håstad sample multiplicities. -/
def toSampleMultiplicityUniformizationData
    (D : SourceHastadBoundedEdgeNoiseMultiplicityData H S) :
    SourceHastadSampleMultiplicityUniformizationData H S where
  sampleData := D.toSourceHastadEdgeNoiseMultiplicityData.sampleData
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := D.boundedMultiplicityOccurrence

/-- Edge and rational-noise multiplicities give the generic multiplicity-uniformization certificate. -/
def toMultiplicityUniformizationCertificate
    (D : SourceHastadBoundedEdgeNoiseMultiplicityData H S) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate
      (H.toWeightedMax3LINPCPTheoremWithNoise S) :=
  D.toSampleMultiplicityUniformizationData.toMultiplicityUniformizationCertificate

/-- Edge and rational-noise multiplicities give the uniform bounded-occurrence PCP certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceHastadBoundedEdgeNoiseMultiplicityData H S) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toSampleMultiplicityUniformizationData.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceHastadBoundedEdgeNoiseMultiplicityData

/--
Source-level data saying the scheduled edge Håstad verifier has denominator-cleared samples and a
source-uniform copied occurrence bound.
-/
structure SourceEdgeHastadSampleMultiplicityUniformizationData
    (H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule) where
  sampleData :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      EdgeSampleMultiplicityData
        (scheduledEdgeProjection H S η hη φ).G
        (S.rho η hη)
        (S.rho_le_one η hη)
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let P := scheduledEdgeProjection H S η hη φ
      let D := sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar P.X P.Y P.A P.B) := Classical.decEq _
      ∀ x : FoldedQueryVar P.X P.Y P.A P.B,
        multiplicityOccurrenceCount
          (edgeFoldedMax3Lin P.G (S.rho η hη) (S.rho_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceEdgeHastadSampleMultiplicityUniformizationData

variable {H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/-- Scheduled edge Håstad sample multiplicities instantiate the generic source uniformization API. -/
def toMultiplicityUniformizationCertificate
    (D : SourceEdgeHastadSampleMultiplicityUniformizationData H S) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate
      (H.toWeightedMax3LINPCPTheoremWithNoise S) where
  varDecEq := fun _ _ _ => Classical.decEq _
  multiplicity := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity
  multiplicity_pos := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity_pos
  weight_eq := by
    intro η hη φ
    exact (D.sampleData η hη φ).edgeFoldedMax3Lin_weight_eq_multiplicityDist
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := by
    intro η hη φ
    exact D.boundedMultiplicityOccurrence η hη φ

/-- Scheduled edge Håstad sample multiplicities give the uniform bounded-occurrence certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceEdgeHastadSampleMultiplicityUniformizationData H S) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toMultiplicityUniformizationCertificate.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceEdgeHastadSampleMultiplicityUniformizationData

/-- Hidden-edge and rational-noise multiplicities for the scheduled edge Håstad source reduction. -/
structure SourceEdgeHastadEdgeNoiseMultiplicityData
    (H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule) where
  edgeMultiplicity :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (scheduledEdgeProjection H S η hη φ).E → ℕ
  edge_pos :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ∃ e, 0 < edgeMultiplicity η hη φ e
  edge_weight_eq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (scheduledEdgeProjection H S η hη φ).G.q =
        PCP.multiplicityDist (edgeMultiplicity η hη φ) (edge_pos η hη φ)
  falseCopies : (η : ℝ) → 0 < η → ℕ
  trueCopies : (η : ℝ) → 0 < η → ℕ
  noiseCopies_pos : ∀ (η : ℝ) (hη : 0 < η), 0 < falseCopies η hη + trueCopies η hη
  noise_false_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      1 - S.rho η hη =
        (falseCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)
  noise_true_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      S.rho η hη =
        (trueCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)

namespace SourceEdgeHastadEdgeNoiseMultiplicityData

variable {H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/-- Build edge Håstad sample multiplicity data from hidden-edge multiplicities and noise copies. -/
def sampleData (D : SourceEdgeHastadEdgeNoiseMultiplicityData H S)
    (η : ℝ) (hη : 0 < η) (φ : Source) :
    EdgeSampleMultiplicityData
      (scheduledEdgeProjection H S η hη φ).G
      (S.rho η hη)
      (S.rho_le_one η hη) :=
  EdgeSampleMultiplicityData.ofNoiseCopies
    (G := (scheduledEdgeProjection H S η hη φ).G)
    (ρ := S.rho η hη)
    (hρ := S.rho_le_one η hη)
    (D.edgeMultiplicity η hη φ)
    (D.edge_pos η hη φ)
    (D.edge_weight_eq η hη φ)
    (D.falseCopies η hη)
    (D.trueCopies η hη)
    (D.noiseCopies_pos η hη)
    (D.noise_false_eq η hη)
    (D.noise_true_eq η hη)

end SourceEdgeHastadEdgeNoiseMultiplicityData

/--
Concrete source-level denominator-clearing data for edge Håstad: hidden-edge multiplicities,
rational noise copies, and a source-uniform occurrence bound after sample expansion.
-/
structure SourceEdgeHastadBoundedEdgeNoiseMultiplicityData
    (H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule)
    extends SourceEdgeHastadEdgeNoiseMultiplicityData H S where
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let P := scheduledEdgeProjection H S η hη φ
      let D := toSourceEdgeHastadEdgeNoiseMultiplicityData.sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar P.X P.Y P.A P.B) := Classical.decEq _
      ∀ x : FoldedQueryVar P.X P.Y P.A P.B,
        multiplicityOccurrenceCount
          (edgeFoldedMax3Lin P.G (S.rho η hη) (S.rho_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceEdgeHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/-- Forget the edge/noise decomposition after constructing the edge Håstad sample multiplicities. -/
def toSampleMultiplicityUniformizationData
    (D : SourceEdgeHastadBoundedEdgeNoiseMultiplicityData H S) :
    SourceEdgeHastadSampleMultiplicityUniformizationData H S where
  sampleData := D.toSourceEdgeHastadEdgeNoiseMultiplicityData.sampleData
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := D.boundedMultiplicityOccurrence

/-- Hidden-edge and rational-noise multiplicities give the generic multiplicity certificate. -/
def toMultiplicityUniformizationCertificate
    (D : SourceEdgeHastadBoundedEdgeNoiseMultiplicityData H S) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate
      (H.toWeightedMax3LINPCPTheoremWithNoise S) :=
  D.toSampleMultiplicityUniformizationData.toMultiplicityUniformizationCertificate

/-- Hidden-edge and rational-noise multiplicities give the uniform bounded-occurrence certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceEdgeHastadBoundedEdgeNoiseMultiplicityData H S) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toSampleMultiplicityUniformizationData.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceEdgeHastadBoundedEdgeNoiseMultiplicityData

/-- The unique game used by a source UGC certificate at the direct Håstad gap parameters. -/
def directUniqueGame
    (H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes)
    (η : ℝ) (hη : 0 < η) (φ : Source) : UniqueGameBundle.{u} :=
  H.reduce
    (uniqueCompletenessLossOfGap η hη)
    (uniqueOuterSoundnessForGap η hη)
    (uniqueCompletenessLossOfGap_pos η hη)
    (uniqueOuterSoundnessForGap_pos η hη)
    φ

/--
Source-level data saying the direct UGC-to-Håstad reduction has denominator-cleared samples and a
source-uniform copied occurrence bound.
-/
structure SourceUniqueHastadSampleMultiplicityUniformizationData
    (H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes) where
  sampleData :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      SampleMultiplicityData
        (directUniqueGame H η hη φ).G.toProjectionGame
        (rhoOfUniqueGap η hη)
        (rhoOfUniqueGap_le_one η hη)
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let U := directUniqueGame H η hη φ
      let D := sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar U.X U.Y U.S U.S) := Classical.decEq _
      ∀ x : FoldedQueryVar U.X U.Y U.S U.S,
        multiplicityOccurrenceCount
          (foldedMax3Lin U.G.toProjectionGame (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceUniqueHastadSampleMultiplicityUniformizationData

variable {H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes}

/-- Direct UGC/Håstad sample multiplicities instantiate the generic source uniformization API. -/
def toMultiplicityUniformizationCertificate
    (D : SourceUniqueHastadSampleMultiplicityUniformizationData H) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate H.toWeightedMax3LINPCPTheorem where
  varDecEq := fun _ _ _ => Classical.decEq _
  multiplicity := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity
  multiplicity_pos := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity_pos
  weight_eq := by
    intro η hη φ
    exact (D.sampleData η hη φ).foldedMax3Lin_weight_eq_multiplicityDist
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := by
    intro η hη φ
    exact D.boundedMultiplicityOccurrence η hη φ

/-- Direct UGC/Håstad sample multiplicities give the uniform bounded-occurrence PCP certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceUniqueHastadSampleMultiplicityUniformizationData H) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toMultiplicityUniformizationCertificate.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceUniqueHastadSampleMultiplicityUniformizationData

/-- Edge and rational-noise multiplicities for the direct source UGC-to-Håstad reduction. -/
structure SourceUniqueHastadEdgeNoiseMultiplicityData
    (H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes) where
  edgeMultiplicity :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (directUniqueGame H η hη φ).X × (directUniqueGame H η hη φ).Y → ℕ
  edge_pos :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ∃ e, 0 < edgeMultiplicity η hη φ e
  edge_weight_eq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (directUniqueGame H η hη φ).G.q =
        PCP.multiplicityDist (edgeMultiplicity η hη φ) (edge_pos η hη φ)
  falseCopies : (η : ℝ) → 0 < η → ℕ
  trueCopies : (η : ℝ) → 0 < η → ℕ
  noiseCopies_pos : ∀ (η : ℝ) (hη : 0 < η), 0 < falseCopies η hη + trueCopies η hη
  noise_false_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      1 - rhoOfUniqueGap η hη =
        (falseCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)
  noise_true_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      rhoOfUniqueGap η hη =
        (trueCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)

namespace SourceUniqueHastadEdgeNoiseMultiplicityData

variable {H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes}

/-- Build Håstad sample multiplicity data from unique-game edge multiplicities and noise copies. -/
def sampleData (D : SourceUniqueHastadEdgeNoiseMultiplicityData H)
    (η : ℝ) (hη : 0 < η) (φ : Source) :
    SampleMultiplicityData
      (directUniqueGame H η hη φ).G.toProjectionGame
      (rhoOfUniqueGap η hη)
      (rhoOfUniqueGap_le_one η hη) :=
  SampleMultiplicityData.ofNoiseCopies
    (G := (directUniqueGame H η hη φ).G.toProjectionGame)
    (ρ := rhoOfUniqueGap η hη)
    (hρ := rhoOfUniqueGap_le_one η hη)
    (D.edgeMultiplicity η hη φ)
    (D.edge_pos η hη φ)
    (D.edge_weight_eq η hη φ)
    (D.falseCopies η hη)
    (D.trueCopies η hη)
    (D.noiseCopies_pos η hη)
    (D.noise_false_eq η hη)
    (D.noise_true_eq η hη)

end SourceUniqueHastadEdgeNoiseMultiplicityData

/--
Concrete source-level denominator-clearing data for the direct UGC/Håstad theorem: unique-game
edge multiplicities, rational noise copies, and a source-uniform occurrence bound.
-/
structure SourceUniqueHastadBoundedEdgeNoiseMultiplicityData
    (H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes)
    extends SourceUniqueHastadEdgeNoiseMultiplicityData H where
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let U := directUniqueGame H η hη φ
      let D := toSourceUniqueHastadEdgeNoiseMultiplicityData.sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar U.X U.Y U.S U.S) := Classical.decEq _
      ∀ x : FoldedQueryVar U.X U.Y U.S U.S,
        multiplicityOccurrenceCount
          (foldedMax3Lin U.G.toProjectionGame (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceUniqueHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes}

/-- Forget the edge/noise decomposition after constructing the Håstad sample multiplicities. -/
def toSampleMultiplicityUniformizationData
    (D : SourceUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    SourceUniqueHastadSampleMultiplicityUniformizationData H where
  sampleData := D.toSourceUniqueHastadEdgeNoiseMultiplicityData.sampleData
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := D.boundedMultiplicityOccurrence

/-- Edge and rational-noise multiplicities give the generic multiplicity-uniformization certificate. -/
def toMultiplicityUniformizationCertificate
    (D : SourceUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate H.toWeightedMax3LINPCPTheorem :=
  D.toSampleMultiplicityUniformizationData.toMultiplicityUniformizationCertificate

/-- Edge and rational-noise multiplicities give the uniform bounded-occurrence PCP certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toSampleMultiplicityUniformizationData.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceUniqueHastadBoundedEdgeNoiseMultiplicityData

/-- The edge-unique game used by a source edge-UGC certificate at the direct Håstad gap parameters. -/
def directEdgeUniqueGame
    (H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes)
    (η : ℝ) (hη : 0 < η) (φ : Source) : EdgeUniqueGameBundle.{u} :=
  H.reduce
    (uniqueCompletenessLossOfGap η hη)
    (uniqueOuterSoundnessForGap η hη)
    (uniqueCompletenessLossOfGap_pos η hη)
    (uniqueOuterSoundnessForGap_pos η hη)
    φ

/--
Source-level data saying the direct edge-UGC-to-Håstad reduction has denominator-cleared samples.

This is the exact-uniform layer only; bounded occurrence is added by
`SourceEdgeUniqueHastadSampleMultiplicityUniformizationData`.
-/
structure SourceEdgeUniqueHastadSampleMultiplicityUniformCoverData
    (H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes) where
  sampleData :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      EdgeSampleMultiplicityData
        (directEdgeUniqueGame H η hη φ).G.toEdgeProjectionGame
        (rhoOfUniqueGap η hη)
        (rhoOfUniqueGap_le_one η hη)

namespace SourceEdgeUniqueHastadSampleMultiplicityUniformCoverData

variable {H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes}

/-- Direct edge-UGC/Håstad sample multiplicities instantiate the exact source uniform-cover API. -/
def toMultiplicityCoverCertificate
    (D : SourceEdgeUniqueHastadSampleMultiplicityUniformCoverData H) :
    SourceWeightedMax3LINMultiplicityCoverCertificate H.toWeightedMax3LINPCPTheorem where
  multiplicity := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity
  multiplicity_pos := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity_pos
  weight_eq := by
    intro η hη φ
    exact (D.sampleData η hη φ).edgeFoldedMax3Lin_weight_eq_multiplicityDist

/-- Direct edge-UGC/Håstad sample multiplicities give the exact-uniform source PCP theorem. -/
def toSourceUniformMax3LINPCPTheorem
    (D : SourceEdgeUniqueHastadSampleMultiplicityUniformCoverData H) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  D.toMultiplicityCoverCertificate.toSourceUniformMax3LINPCPTheorem

end SourceEdgeUniqueHastadSampleMultiplicityUniformCoverData

/--
Source-level data saying the direct edge-UGC-to-Håstad reduction has denominator-cleared samples
and a source-uniform copied occurrence bound.
-/
structure SourceEdgeUniqueHastadSampleMultiplicityUniformizationData
    (H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes) where
  sampleData :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      EdgeSampleMultiplicityData
        (directEdgeUniqueGame H η hη φ).G.toEdgeProjectionGame
        (rhoOfUniqueGap η hη)
        (rhoOfUniqueGap_le_one η hη)
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let U := directEdgeUniqueGame H η hη φ
      let D := sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar U.X U.Y U.S U.S) := Classical.decEq _
      ∀ x : FoldedQueryVar U.X U.Y U.S U.S,
        multiplicityOccurrenceCount
          (edgeFoldedMax3Lin U.G.toEdgeProjectionGame
            (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceEdgeUniqueHastadSampleMultiplicityUniformizationData

variable {H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes}

/-- Forget the bounded-occurrence part, keeping only exact source uniform-cover data. -/
def toUniformCoverData
    (D : SourceEdgeUniqueHastadSampleMultiplicityUniformizationData H) :
    SourceEdgeUniqueHastadSampleMultiplicityUniformCoverData H where
  sampleData := D.sampleData

/-- Direct edge-UGC/Håstad sample multiplicities give the exact-uniform source PCP theorem. -/
def toSourceUniformMax3LINPCPTheorem
    (D : SourceEdgeUniqueHastadSampleMultiplicityUniformizationData H) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  D.toUniformCoverData.toSourceUniformMax3LINPCPTheorem

/-- Direct edge-UGC/Håstad sample multiplicities instantiate the generic source uniformization API. -/
def toMultiplicityUniformizationCertificate
    (D : SourceEdgeUniqueHastadSampleMultiplicityUniformizationData H) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate H.toWeightedMax3LINPCPTheorem where
  varDecEq := fun _ _ _ => Classical.decEq _
  multiplicity := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity
  multiplicity_pos := fun η hη φ => (D.sampleData η hη φ).sampleMultiplicity_pos
  weight_eq := by
    intro η hη φ
    exact (D.sampleData η hη φ).edgeFoldedMax3Lin_weight_eq_multiplicityDist
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := by
    intro η hη φ
    exact D.boundedMultiplicityOccurrence η hη φ

/-- Direct edge-UGC/Håstad sample multiplicities give the uniform bounded-occurrence certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceEdgeUniqueHastadSampleMultiplicityUniformizationData H) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toMultiplicityUniformizationCertificate.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceEdgeUniqueHastadSampleMultiplicityUniformizationData

/-- Hidden-edge and rational-noise multiplicities for the direct source edge-UGC-to-Håstad reduction. -/
structure SourceEdgeUniqueHastadEdgeNoiseMultiplicityData
    (H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes) where
  edgeMultiplicity :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (directEdgeUniqueGame H η hη φ).E → ℕ
  edge_pos :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ∃ e, 0 < edgeMultiplicity η hη φ e
  edge_weight_eq :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      (directEdgeUniqueGame H η hη φ).G.q =
        PCP.multiplicityDist (edgeMultiplicity η hη φ) (edge_pos η hη φ)
  falseCopies : (η : ℝ) → 0 < η → ℕ
  trueCopies : (η : ℝ) → 0 < η → ℕ
  noiseCopies_pos : ∀ (η : ℝ) (hη : 0 < η), 0 < falseCopies η hη + trueCopies η hη
  noise_false_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      1 - rhoOfUniqueGap η hη =
        (falseCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)
  noise_true_eq :
    ∀ (η : ℝ) (hη : 0 < η),
      rhoOfUniqueGap η hη =
        (trueCopies η hη : NNReal) / (falseCopies η hη + trueCopies η hη : NNReal)

namespace SourceEdgeUniqueHastadEdgeNoiseMultiplicityData

variable {H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes}

/-- Build edge-sampled Håstad sample multiplicity data from hidden-edge multiplicities and noise copies. -/
def sampleData (D : SourceEdgeUniqueHastadEdgeNoiseMultiplicityData H)
    (η : ℝ) (hη : 0 < η) (φ : Source) :
    EdgeSampleMultiplicityData
      (directEdgeUniqueGame H η hη φ).G.toEdgeProjectionGame
      (rhoOfUniqueGap η hη)
      (rhoOfUniqueGap_le_one η hη) :=
  EdgeSampleMultiplicityData.ofNoiseCopies
    (G := (directEdgeUniqueGame H η hη φ).G.toEdgeProjectionGame)
    (ρ := rhoOfUniqueGap η hη)
    (hρ := rhoOfUniqueGap_le_one η hη)
    (D.edgeMultiplicity η hη φ)
    (D.edge_pos η hη φ)
    (D.edge_weight_eq η hη φ)
    (D.falseCopies η hη)
    (D.trueCopies η hη)
    (D.noiseCopies_pos η hη)
    (D.noise_false_eq η hη)
    (D.noise_true_eq η hη)

/-- Hidden-edge and rational-noise multiplicities give exact source uniform-cover data. -/
def toSampleMultiplicityUniformCoverData
    (D : SourceEdgeUniqueHastadEdgeNoiseMultiplicityData H) :
    SourceEdgeUniqueHastadSampleMultiplicityUniformCoverData H where
  sampleData := D.sampleData

/-- Hidden-edge and rational-noise multiplicities give the exact-uniform source PCP theorem. -/
def toSourceUniformMax3LINPCPTheorem
    (D : SourceEdgeUniqueHastadEdgeNoiseMultiplicityData H) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  D.toSampleMultiplicityUniformCoverData.toSourceUniformMax3LINPCPTheorem

end SourceEdgeUniqueHastadEdgeNoiseMultiplicityData

/--
Source-level edge-unique-game PCP certificate whose hidden-edge distributions are supplied with
natural multiplicities.
-/
structure SourceEdgeUniqueGamePCPCertificateWithMultiplicity
    (Source : Type w) (IsYes : Source → Prop) where
  reduce :
    (ζ γ : ℝ) → 0 < ζ → 0 < γ → Source →
      EdgeUniqueGameBundleWithMultiplicity.{u}
  completeness :
    ∀ (ζ γ : ℝ) (hζ : 0 < ζ) (hγ : 0 < γ) (φ : Source),
      IsYes φ →
        1 - ζ ≤ ((reduce ζ γ hζ hγ φ).toEdgeUniqueGameBundle).value
  soundness :
    ∀ (ζ γ : ℝ) (hζ : 0 < ζ) (hγ : 0 < γ) (φ : Source),
      ¬ IsYes φ →
        ((reduce ζ γ hζ hγ φ).toEdgeUniqueGameBundle).value ≤ γ

namespace SourceEdgeUniqueGamePCPCertificateWithMultiplicity

variable {Source : Type w} {IsYes : Source → Prop}

/-- Forget hidden-edge multiplicities from a source edge-unique-game certificate. -/
def toSourceEdgeUniqueGamePCPCertificate
    (H : SourceEdgeUniqueGamePCPCertificateWithMultiplicity.{u, w} Source IsYes) :
    SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes where
  reduce := fun ζ γ hζ hγ φ => (H.reduce ζ γ hζ hγ φ).toEdgeUniqueGameBundle
  completeness := H.completeness
  soundness := H.soundness

/-- Convert source hidden-edge multiplicities and η-indexed noise-copy schedules into the direct
edge-Håstad multiplicity data used for exact uniformization. -/
def toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData
    (H : SourceEdgeUniqueGamePCPCertificateWithMultiplicity.{u, w} Source IsYes)
    (copies : ∀ (η : ℝ), 0 < η → NoiseCopySchedule)
    (hρ :
      ∀ (η : ℝ) (hη : 0 < η), (copies η hη).ρ = rhoOfUniqueGap η hη) :
    SourceEdgeUniqueHastadEdgeNoiseMultiplicityData
      H.toSourceEdgeUniqueGamePCPCertificate where
  edgeMultiplicity := fun η hη φ =>
    (H.reduce
      (uniqueCompletenessLossOfGap η hη)
      (uniqueOuterSoundnessForGap η hη)
      (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη)
      φ).edgeMultiplicity
  edge_pos := fun η hη φ =>
    (H.reduce
      (uniqueCompletenessLossOfGap η hη)
      (uniqueOuterSoundnessForGap η hη)
      (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη)
      φ).edge_pos
  edge_weight_eq := by
    intro η hη φ
    exact
      (H.reduce
        (uniqueCompletenessLossOfGap η hη)
        (uniqueOuterSoundnessForGap η hη)
        (uniqueCompletenessLossOfGap_pos η hη)
        (uniqueOuterSoundnessForGap_pos η hη)
        φ).edge_weight_eq
  falseCopies := fun η hη => (copies η hη).falseCopies
  trueCopies := fun η hη => (copies η hη).trueCopies
  noiseCopies_pos := fun η hη => (copies η hη).hnoise_pos
  noise_false_eq := by
    intro η hη
    rw [← hρ η hη]
    exact (copies η hη).hfalse
  noise_true_eq := by
    intro η hη
    rw [← hρ η hη]
    exact (copies η hη).htrue

/-- Exact source-level uniform MAX-3LIN theorem obtained from a multiplicity edge-UGC
certificate and rational noise copies for the chosen Håstad noise parameters. -/
def toUniformMax3LINPCPTheoremWithNoiseCopies
    (H : SourceEdgeUniqueGamePCPCertificateWithMultiplicity.{u, w} Source IsYes)
    (copies : ∀ (η : ℝ), 0 < η → NoiseCopySchedule)
    (hρ :
      ∀ (η : ℝ) (hη : 0 < η), (copies η hη).ρ = rhoOfUniqueGap η hη) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  (H.toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData copies hρ).toSourceUniformMax3LINPCPTheorem

end SourceEdgeUniqueGamePCPCertificateWithMultiplicity

/--
Concrete source-level denominator-clearing data for the direct edge-UGC/Håstad theorem:
hidden-edge multiplicities, rational noise copies, and a source-uniform occurrence bound.
-/
structure SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData
    (H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes)
    extends SourceEdgeUniqueHastadEdgeNoiseMultiplicityData H where
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let U := directEdgeUniqueGame H η hη φ
      let D := toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData.sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar U.X U.Y U.S U.S) := Classical.decEq _
      ∀ x : FoldedQueryVar U.X U.Y U.S U.S,
        multiplicityOccurrenceCount
          (edgeFoldedMax3Lin U.G.toEdgeProjectionGame
            (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη))
          D.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes}

/-- Forget the edge/noise decomposition after constructing the edge Håstad sample multiplicities. -/
def toSampleMultiplicityUniformizationData
    (D : SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    SourceEdgeUniqueHastadSampleMultiplicityUniformizationData H where
  sampleData := D.toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData.sampleData
  occurrenceBound := D.occurrenceBound
  boundedMultiplicityOccurrence := D.boundedMultiplicityOccurrence

/-- Hidden-edge and rational-noise multiplicities give the generic multiplicity certificate. -/
def toMultiplicityUniformizationCertificate
    (D : SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    SourceWeightedMax3LINMultiplicityUniformizationCertificate H.toWeightedMax3LINPCPTheorem :=
  D.toSampleMultiplicityUniformizationData.toMultiplicityUniformizationCertificate

/-- Hidden-edge and rational-noise multiplicities give the uniform bounded-occurrence certificate. -/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (D : SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  D.toSampleMultiplicityUniformizationData.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

end SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
