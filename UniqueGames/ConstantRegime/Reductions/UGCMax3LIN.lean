import UniqueGames.ConstantRegime.Reductions.HastadUniformization

/-!
# Front-door edge-UGC-to-MAX3LIN PCP composition certificates

This module gives downstream code stable names for the exact Håstad composition certificates,
without importing or referring to the lower-level verifier implementation directly.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

open PCP.Hastad

universe u w

variable {Source : Type w} {IsYes : Source → Prop}

/-- Downstream-facing name for source edge-UGC certificates with hidden-edge multiplicities. -/
abbrev SourceEdgeUniqueGameMultiplicityPCPCertificate
    (Source : Type w) (IsYes : Source → Prop) :=
  SourceEdgeUniqueGamePCPCertificateWithMultiplicity.{u, w} Source IsYes

/-- Downstream-facing name for rational Håstad noise-copy schedules. -/
abbrev GapNoiseCopySchedule :=
  NoiseCopySchedule

/--
Front-door weighted Håstad composition theorem from a source edge-unique-game certificate.

This is exactly the edge-unique source theorem composed with the edge-sampled Håstad inner
verifier.
-/
def edgeUGC_source_to_weighted_Max3Lin_PCP
    (H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes) :
    SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes :=
  H.toWeightedMax3LINPCPTheorem

/--
Front-door exact-uniform Håstad composition theorem from a source edge-unique-game certificate
with hidden-edge multiplicities and rational noise-copy schedules.

The output is the uniformized MAX-3LIN source theorem; value preservation is supplied by the
uniform-cover machinery.
-/
def edgeUGC_source_to_uniform_Max3Lin_PCP
    (H : SourceEdgeUniqueGameMultiplicityPCPCertificate.{u, w} Source IsYes)
    (noise : ∀ (η : ℝ), 0 < η → GapNoiseCopySchedule)
    (hnoise :
      ∀ (η : ℝ) (hη : 0 < η), (noise η hη).ρ = rhoOfUniqueGap η hη) :
    SourceUniformMax3LINPCPTheorem.{u, u, w} Source IsYes :=
  H.toUniformMax3LINPCPTheoremWithNoiseCopies noise hnoise

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
