import UniqueGames.ConstantRegime.MixedGrassmann.LeftAtlas.RelationsF2
import UniqueGames.ConstantRegime.MixedGrassmann.LeftAtlas.PullbackGlobalF2

/-!
# Left pullback-atlas sampler support

This file derives global robust decoding for chosen left staged samplers whose positive support
generates all linear relations among the observed patch dual images. The `relationComplete`
hypothesis is a condition on those samplers. Exact support detection is supplied by
`AtlasRelationsF2.lean`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannLeftSamplerSupport :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannLeftSamplerSupport : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} (G : AffineProjectionOuter 2 D)

/--
Sampler-support completeness for the actual left pullback atlas.  This is deliberately a property
of the chosen staged samplers, not of the outer instance alone.
-/
structure LeftPullbackAtlasSamplerSupportComplete where
  leftSampler : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u
  relationComplete :
    ∀ u : G.U,
      AtlasSupportRelationComplete (G := G) (r := r) (leftSampler u)

namespace LeftPullbackAtlasSamplerSupportComplete
open Boolean

variable {G}

/-- Relation-complete positive support gives support-level exact atlas detection at every vertex. -/
theorem supportDetects
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G) :
    ∀ u : G.U, (H.leftSampler u).SupportDetectsAtlasAgreement := by
  intro u
  exact (H.leftSampler u).supportDetectsAtlasAgreement_of_relationComplete
    (H.relationComplete u)

/-- Relation-complete positive support gives probability-mass exact atlas detection at every vertex. -/
theorem exactlyDetects
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G) :
    ∀ u : G.U, (H.leftSampler u).ExactlyDetectsAtlasAgreement := by
  intro u
  exact (H.leftSampler u).exactlyDetectsAtlasAgreement_of_supportDetects
    ((H.supportDetects (r := r)) u)

/--
Global left robust decoding from relation-complete support of the actual pullback-atlas staged
samplers.
-/
theorem robustDecode_global
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G) :
    ∃ CLeft : ℝ,
      0 ≤ CLeft ∧
      ∀ decoded : LeftPullbackGlobalAssignment (G := G) (r := r),
        ∃ labU : G.LeftLabeling,
          leftPullbackWeightedMissMass (G := G) (r := r) H.leftSampler decoded labU ≤
            CLeft *
              (1 - leftPullbackWeightedInterAgreement (G := G) (r := r)
                H.leftSampler decoded) := by
  exact leftPullbackAtlas_robustDecode_global
    (G := G) (r := r) H.leftSampler (H.exactlyDetects (r := r))

end LeftPullbackAtlasSamplerSupportComplete

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
