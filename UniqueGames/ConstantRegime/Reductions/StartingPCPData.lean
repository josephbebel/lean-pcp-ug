import UniqueGames.ConstantRegime.Reductions.HastadAffineOuterRao

/-!
# Bounded sample-multiplicity data for the starting PCP

The source-level input is an edge-unique PCP whose hidden-edge distributions have natural
multiplicities, whose Håstad noise parameters have rational copy schedules, and whose expanded
MAX-3LIN sample multiplicities have a source-uniform occurrence bound.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

open PCP.Hastad

universe u w

/--
Starting source PCP data sufficient to feed the Håstad/MAX-3LIN and Rao affine-outer pipeline.

The bounded-occurrence field is intentionally part of the data: it is a property of the concrete
starting PCP/reduction and cannot be inferred from an arbitrary black-box source certificate.
-/
structure SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate
    (Source : Type w) (IsYes : Source → Prop)
    extends SourceEdgeUniqueGamePCPCertificateWithMultiplicity.{u, w} Source IsYes where
  noise : ∀ (η : ℝ), 0 < η → NoiseCopySchedule
  noise_rho :
    ∀ (η : ℝ) (hη : 0 < η), (noise η hη).ρ = rhoOfUniqueGap η hη
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  boundedMultiplicityOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      let H := toSourceEdgeUniqueGamePCPCertificateWithMultiplicity
      let Hplain := H.toSourceEdgeUniqueGamePCPCertificate
      let U := directEdgeUniqueGame Hplain η hη φ
      let D := H.toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData noise noise_rho
      let SD := D.sampleData η hη φ
      letI : DecidableEq (FoldedQueryVar U.X U.Y U.S U.S) := Classical.decEq _
      ∀ x : FoldedQueryVar U.X U.Y U.S U.S,
        multiplicityOccurrenceCount
          (edgeFoldedMax3Lin U.G.toEdgeProjectionGame
            (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη))
          SD.sampleMultiplicity
          x ≤ occurrenceBound η hη

namespace SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- The underlying source edge-unique-game PCP certificate, forgetting hidden-edge multiplicities. -/
def toSourceEdgeUniqueGamePCPCertificate
    (H : SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{u, w} Source IsYes) :
    SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes :=
  H.toSourceEdgeUniqueGamePCPCertificateWithMultiplicity.toSourceEdgeUniqueGamePCPCertificate

/-- The direct edge-Håstad sample multiplicity data induced by the starting PCP certificate. -/
def toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData
    (H : SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{u, w} Source IsYes) :
    SourceEdgeUniqueHastadEdgeNoiseMultiplicityData H.toSourceEdgeUniqueGamePCPCertificate :=
  H.toSourceEdgeUniqueGamePCPCertificateWithMultiplicity
    |>.toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData H.noise H.noise_rho

/--
The bounded edge-Håstad multiplicity data required by the source-uniform bounded-occurrence
MAX-3LIN certificate.
-/
def toSourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData
    (H : SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{u, w} Source IsYes) :
    SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData H.toSourceEdgeUniqueGamePCPCertificate where
  toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData :=
    H.toSourceEdgeUniqueHastadEdgeNoiseMultiplicityData
  occurrenceBound := H.occurrenceBound
  boundedMultiplicityOccurrence := by
    intro η hη φ
    exact H.boundedMultiplicityOccurrence η hη φ

/-- The exact-uniform source MAX-3LIN theorem obtained from the starting PCP data. -/
def toSourceUniformMax3LINPCPTheorem
    (H : SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{u, w} Source IsYes) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  H.toSourceEdgeUniqueGamePCPCertificateWithMultiplicity
    |>.toUniformMax3LINPCPTheoremWithNoiseCopies H.noise H.noise_rho

/--
The source-uniform bounded-occurrence MAX-3LIN PCP certificate obtained from the starting PCP
data.
-/
def toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    (H : SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{u, w} Source IsYes) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes :=
  H.toSourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData
    |>.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate

/--
The reduction-facing affine projection outer gap family obtained by composing the starting PCP
data with Håstad uniformization and Rao tensor repetition.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (H : SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{u, w} Source IsYes) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  H.toSourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
