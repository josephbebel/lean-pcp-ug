import UniqueGames.ConstantRegime.MixedGrassmann.LeftAtlas.ConcreteBridgeF2
import UniqueGames.ConstantRegime.MixedGrassmann.CanonicalRightRobustF2

/-!
# Concrete decoded split with left atlas support and canonical right robustness

This file composes the two sampler-specific robust inputs into the
concrete decoded-split surface used by the final output route.

The left side uses the pullback-atlas support theorem. The right side takes an input structure
containing the canonical representative sampler's robustness bounds.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteCanonicalDecodedSplit :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteCanonicalDecodedSplit : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- A decoded assignment on quotient edges. -/
def DecodedMap (G : AffineProjectionOuter 2 D) (r : ℕ) : Type :=
  AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r

/-- Uniform projection-compatible edge mass for two decoded assignments. -/
def decodedProjectionMass
    (leftDecoded rightDecoded : DecodedMap G r) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (uniformEdgeWeight (G := G) (r := r))
    (singletonProjectionCompatible leftDecoded rightDecoded)

/-- Uniform singleton-miss mass of a decoded left assignment against a global label. -/
def leftSingletonMissMass
    (leftDecoded : DecodedMap G r) (labU : G.LeftLabeling) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (uniformEdgeWeight (G := G) (r := r))
    (singletonLeftMiss leftDecoded labU)

/-- Uniform singleton-miss mass of a decoded right assignment against a global label. -/
def rightSingletonMissMass
    (rightDecoded : DecodedMap G r) (labV : G.RightLabeling) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (uniformEdgeWeight (G := G) (r := r))
    (singletonRightMiss rightDecoded labV)

/-- Chosen finite robust constant supplied by a relation-complete left pullback-atlas sampler. -/
def leftPullbackAtlasRobustConstant
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G) : ℝ :=
  Classical.choose H.robustDecode_global

theorem leftPullbackAtlasRobustConstant_nonneg
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G) :
    0 ≤ leftPullbackAtlasRobustConstant (G := G) (r := r) H := by
  exact (Classical.choose_spec H.robustDecode_global).1

theorem leftPullbackAtlasRobustConstant_decode
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G)
    (decoded : LeftPullbackGlobalAssignment (G := G) (r := r)) :
    ∃ labU : G.LeftLabeling,
      leftPullbackWeightedMissMass (G := G) (r := r) H.leftSampler decoded labU ≤
        leftPullbackAtlasRobustConstant (G := G) (r := r) H *
          (1 - leftPullbackWeightedInterAgreement (G := G) (r := r)
            H.leftSampler decoded) := by
  exact (Classical.choose_spec H.robustDecode_global).2 decoded

/--
Left singleton decoding from the pullback-atlas sampler, with the chosen atlas robust constant
absorbed through the native left inter/fiber split.
-/
theorem exists_leftLabels_uniformSingletonMiss_le_nativeConsistencyDeficit_of_atlasSupport_chosen
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (Split : M.ConsistencySplit)
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G)
    (ℓ : Labeling)
    (leftDecoded : DecodedMap G r)
    {K : ℝ}
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hK :
      leftPullbackAtlasRobustConstant (G := G) (r := r) H / Split.αLi ≤ K)
    (hInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1)
    (hInterDeficit :
      1 - leftPullbackWeightedInterAgreement (G := G) (r := r) H.leftSampler
            (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) ≤
        1 - Split.leftInterConsistencyValue ℓ) :
    ∃ labU : G.LeftLabeling,
      leftSingletonMissMass (G := G) (r := r) leftDecoded labU ≤
        K * (1 - M.leftConsistencyValue ℓ) := by
  classical
  let CLeft := leftPullbackAtlasRobustConstant (G := G) (r := r) H
  have hCLeft0 : 0 ≤ CLeft :=
    leftPullbackAtlasRobustConstant_nonneg (G := G) (r := r) H
  rcases leftPullbackAtlasRobustConstant_decode
      (G := G) (r := r) H
      (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) with
    ⟨labU, hmiss⟩
  refine ⟨labU, ?_⟩
  have hmiss_uniform :
      leftSingletonMissMass (G := G) (r := r) leftDecoded labU ≤
        CLeft *
          (1 - leftPullbackWeightedInterAgreement (G := G) (r := r)
            H.leftSampler
            (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded)) := by
    unfold leftSingletonMissMass
    rw [← leftPullbackWeightedMissMass_ofEdgeDecoded_eq_uniformEdgeWeight_singletonLeftMiss
      (G := G) (r := r) H.leftSampler leftDecoded labU]
    exact hmiss
  have hmiss_inter :
      leftSingletonMissMass (G := G) (r := r) leftDecoded labU ≤
        CLeft * (1 - Split.leftInterConsistencyValue ℓ) := by
    exact le_trans hmiss_uniform
      (mul_le_mul_of_nonneg_left hInterDeficit hCLeft0)
  exact leftMiss_le_nativeConsistencyDeficit_of_interOnly
    (M := M) Split ℓ hmiss_inter hCLeft0 hαLi0 hαLf0 hK
    hInter1 hFiber1

/-- The final decoded-split contract consumed by the concrete gap-output endpoint. -/
inductive ConcreteDecodedSplitConclusion
    {Labeling : Type*} {K τP : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (ℓ : Labeling) : Prop
  | intro
    (leftDecoded : DecodedMap G r)
    (rightDecoded : DecodedMap G r)
    (labU : G.LeftLabeling)
    (labV : G.RightLabeling)
    (projection :
    projectionValue ℓ ≤
      τP + (1 - τP) *
        decodedProjectionMass (G := G) (r := r) leftDecoded rightDecoded)
    (leftMiss :
    leftSingletonMissMass (G := G) (r := r) leftDecoded labU ≤
      K * (1 - leftConsistencyValue ℓ))
    (rightMiss :
    rightSingletonMissMass (G := G) (r := r) rightDecoded labV ≤
      K * (1 - rightConsistencyValue ℓ)) :
    ConcreteDecodedSplitConclusion leftConsistencyValue rightConsistencyValue projectionValue ℓ

namespace ConcreteDecodedSplitConclusion

theorem exists_form
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {ℓ : Labeling}
    (out : ConcreteDecodedSplitConclusion (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue (K := K) (τP := τP) ℓ) :
    ∃ leftDecoded' rightDecoded' : DecodedMap G r,
    ∃ labU : G.LeftLabeling,
    ∃ labV : G.RightLabeling,
      projectionValue ℓ ≤
          τP + (1 - τP) *
            decodedProjectionMass (G := G) (r := r) leftDecoded' rightDecoded'
        ∧
      leftSingletonMissMass (G := G) (r := r) leftDecoded' labU ≤
        K * (1 - leftConsistencyValue ℓ)
        ∧
      rightSingletonMissMass (G := G) (r := r) rightDecoded' labV ≤
        K * (1 - rightConsistencyValue ℓ) := by
  cases out with
  | intro leftDecoded rightDecoded labU labV hprojection hleftMiss hrightMiss =>
      exact
        ⟨leftDecoded, rightDecoded, labU, labV,
          hprojection, hleftMiss, hrightMiss⟩

end ConcreteDecodedSplitConclusion

/-- Canonical right representative sampler obtained from the chosen right off-diagonal stage. -/
def RightCanonicalRepresentativeSampler
    (input : RightCanonicalRobustInput G r) (v : G.V) :
    RepresentativePairSampler
      (rightDecodedVertexObservation (G := G) (r := r)
        input.rightDecoded input.rightVertexConsistency v)
      (input.rightRep v) :=
  rightRepresentativePairSamplerOfStagedInter
    (G := G) (r := r) v input.rightDecoded input.rightVertexConsistency
    (input.rightRep v)
    (RightCanonicalOffDiagGeometry.robustStage (G := G) (r := r) input v)

/-- Left atlas-side hypotheses needed to turn one decoded map into a global left miss bound. -/
structure LeftAtlasDecodedSplitBounds
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (Split : M.ConsistencySplit)
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G)
    (ℓ : Labeling)
    (leftDecoded : DecodedMap G r)
    (K : ℝ) : Prop where
  αLi_pos : 0 < Split.αLi
  αLf_pos : 0 < Split.αLf
  constant_le :
    leftPullbackAtlasRobustConstant (G := G) (r := r) H / Split.αLi ≤ K
  inter_value_le_one : Split.leftInterConsistencyValue ℓ ≤ 1
  fiber_value_le_one : Split.leftFiberConsistencyValue ℓ ≤ 1
  inter_deficit :
    1 - leftPullbackWeightedInterAgreement (G := G) (r := r) H.leftSampler
          (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) ≤
      1 - Split.leftInterConsistencyValue ℓ

/-- Right canonical-side hypotheses needed by representative aggregation. -/
structure RightCanonicalDecodedSplitBounds
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit)
    (ℓ : Labeling)
    (input : RightCanonicalRobustInput G r)
    (K : ℝ) where
  fiberPairAgreement : G.V → ℝ
  xi_avg :
    CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r)) input.rightξ ≤
      1 - Split.rightInterConsistencyValue ℓ
  zeta_avg :
    CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r)) input.rightζ ≤
      1 - Split.rightFiberConsistencyValue ℓ
  fiber_le_coh : ∀ v : G.V,
    fiberPairAgreement v ≤
      (rightDecodedVertexObservation (G := G) (r := r)
        input.rightDecoded input.rightVertexConsistency v
        ).representativeCoherenceMass (input.rightRep v)
  stage_le : ∀ v : G.V,
    (RightCanonicalRepresentativeSampler (G := G) (r := r)
      input v).representativePairAgreement ≤
      GrassmannAgreement.grassmannPairAgreement F2
        (RightRobustDual G) (r := Nat.succ r - 2) (k := Nat.succ r - 1)
        (input.rightRep v)
  robust : ∀ v : G.V,
    1 - (input.rightξ v + 2 * input.rightζ v) ≤
        (RightCanonicalRepresentativeSampler (G := G) (r := r)
          input v).representativePairAgreement →
      ∃ lam : AffineLabelSpace 2 G.b,
        (rightDecodedVertexObservation (G := G) (r := r)
          input.rightDecoded input.rightVertexConsistency v
          ).representativeMissMass (input.rightRep v) lam ≤
          GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r
            (input.rightξ v + 2 * input.rightζ v)
  inter : ∀ v : G.V,
    1 - input.rightξ v ≤
      (RightCanonicalRepresentativeSampler (G := G) (r := r) input v).interPairAgreement
  fiber : ∀ v : G.V, 1 - input.rightζ v ≤ fiberPairAgreement v
  αRi_pos : 0 < Split.αRi
  αRf_pos : 0 < Split.αRf
  constant_le :
    max
      (GrassmannAgreement.robustGrassmannConstantF2WithBase 14 r / Split.αRi)
      ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14 r + 1) /
        Split.αRf) ≤
        K
  inter_value_le_one : Split.rightInterConsistencyValue ℓ ≤ 1
  fiber_value_le_one : Split.rightFiberConsistencyValue ℓ ≤ 1

/-- Right singleton decoding from canonical right representative-aggregation bounds. -/
theorem exists_rightLabels_weightedMissMass_le_nativeConsistencyDeficit_of_rightCanonicalBounds
    {Labeling : Type*} {M : MixedGrassmannUG Labeling} {K : ℝ}
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (Split : M.ConsistencySplit)
    (ℓ : Labeling)
    (input : RightCanonicalRobustInput G r)
    (bounds : RightCanonicalDecodedSplitBounds (G := G) (r := r) Split ℓ input K) :
    ∃ labV : G.RightLabeling,
      weightedMissMass
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (rightDecodedVertexObservation (G := G) (r := r)
            input.rightDecoded input.rightVertexConsistency)
          labV ≤
        K * (1 - M.rightConsistencyValue ℓ) := by
  classical
  exact
    exists_rightLabels_weightedMissMass_le_nativeConsistencyDeficit_of_representativeAggregation
      (G := G) (r := r) (M := M)
      Split ℓ
      input.rightDecoded input.rightVertexConsistency input.rightRep
      (fun v => RightCanonicalRepresentativeSampler (G := G) (r := r) input v)
      14 (by norm_num)
      bounds.fiberPairAgreement input.rightξ input.rightζ
      bounds.xi_avg bounds.zeta_avg
      (by
        intro v
        unfold RightCanonicalRepresentativeSampler
        exact rightRepresentativePairSamplerOfStagedInter_pairWeight_sum_eq_one
          (G := G) (r := r) v
          input.rightDecoded input.rightVertexConsistency
          (input.rightRep v)
          (RightCanonicalOffDiagGeometry.robustStage (G := G) (r := r) input v))
      (by
        intro v
        unfold RightCanonicalRepresentativeSampler
        exact rightRepresentativePairSamplerOfStagedInter_leftCoherenceMiss_eq
          (G := G) (r := r) v
          input.rightDecoded input.rightVertexConsistency
          (input.rightRep v)
          (RightCanonicalOffDiagGeometry.robustStage (G := G) (r := r) input v))
      (by
        intro v
        unfold RightCanonicalRepresentativeSampler
        exact rightRepresentativePairSamplerOfStagedInter_rightCoherenceMiss_eq
          (G := G) (r := r) v
          input.rightDecoded input.rightVertexConsistency
          (input.rightRep v)
          (RightCanonicalOffDiagGeometry.robustStage (G := G) (r := r) input v))
      bounds.fiber_le_coh bounds.robust bounds.inter bounds.fiber
      bounds.αRi_pos bounds.αRf_pos bounds.constant_le
      bounds.inter_value_le_one bounds.fiber_value_le_one

/-- Left side decoded-split output, separated from sampler construction details. -/
inductive LeftDecodedMissOutput
    {Labeling : Type*} {K : ℝ}
    (leftConsistencyValue : Labeling → ℝ)
    (ℓ : Labeling)
    (leftDecoded : DecodedMap G r) : Prop
  | intro
    (labU : G.LeftLabeling)
    (miss :
      leftSingletonMissMass (G := G) (r := r) leftDecoded labU ≤
        K * (1 - leftConsistencyValue ℓ)) :
    LeftDecodedMissOutput leftConsistencyValue ℓ leftDecoded

/-- Right side decoded-split output, separated from sampler construction details. -/
inductive RightDecodedMissOutput
    {Labeling : Type*} {K : ℝ}
    (rightConsistencyValue : Labeling → ℝ)
    (ℓ : Labeling)
    (rightDecoded : DecodedMap G r) : Prop
  | intro
    (labV : G.RightLabeling)
    (miss :
      rightSingletonMissMass (G := G) (r := r) rightDecoded labV ≤
        K * (1 - rightConsistencyValue ℓ)) :
    RightDecodedMissOutput rightConsistencyValue ℓ rightDecoded

/-- Produce the compact left decoded output from the pullback-atlas bounds. -/
theorem leftDecodedMissOutput_of_atlasSupport_chosen
    {Labeling : Type*} {M : MixedGrassmannUG Labeling} {K : ℝ}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (Split : M.ConsistencySplit)
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G)
    (ℓ : Labeling)
    (leftDecoded : DecodedMap G r)
    (bounds : LeftAtlasDecodedSplitBounds (G := G) (r := r)
      Split H ℓ leftDecoded K) :
    LeftDecodedMissOutput (G := G) (r := r)
      M.leftConsistencyValue (K := K) ℓ leftDecoded := by
  rcases
      exists_leftLabels_uniformSingletonMiss_le_nativeConsistencyDeficit_of_atlasSupport_chosen
        (G := G) (r := r) (M := M)
        Split H ℓ leftDecoded bounds.αLi_pos bounds.αLf_pos
        bounds.constant_le bounds.inter_value_le_one bounds.fiber_value_le_one
        bounds.inter_deficit with
    ⟨labU, hmiss⟩
  exact LeftDecodedMissOutput.intro labU hmiss

/-- Produce the compact right decoded output from the canonical representative bounds. -/
theorem rightDecodedMissOutput_of_rightCanonicalBounds
    {Labeling : Type*} {M : MixedGrassmannUG Labeling} {K : ℝ}
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (Split : M.ConsistencySplit)
    (ℓ : Labeling)
    (input : RightCanonicalRobustInput G r)
    (bounds : RightCanonicalDecodedSplitBounds (G := G) (r := r) Split ℓ input K) :
    RightDecodedMissOutput (G := G) (r := r)
      M.rightConsistencyValue (K := K) ℓ input.rightDecoded := by
  rcases
      exists_rightLabels_weightedMissMass_le_nativeConsistencyDeficit_of_rightCanonicalBounds
        (G := G) (r := r) (M := M)
        Split ℓ input bounds with
    ⟨labV, hmiss⟩
  refine RightDecodedMissOutput.intro labV ?_
  unfold rightSingletonMissMass
  rw [uniformEdgeWeight_singletonRightMiss_eq_weightedMissMass_rightDecodedVertexObservation]
  exact hmiss

/-- Fixed decoded maps and sampler-side bounds for the canonical decoded split composition. -/
structure ConcreteCanonicalDecodedSplitInput
    {Labeling : Type*} {K τP : ℝ}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit)
    (ℓ : Labeling) where
  leftSupport : LeftPullbackAtlasSamplerSupportComplete (r := r) G
  rightInput : RightCanonicalRobustInput G r
  leftDecoded : DecodedMap G r
  projection :
    projectionValue ℓ ≤
      τP + (1 - τP) *
        decodedProjectionMass (G := G) (r := r) leftDecoded rightInput.rightDecoded
  leftBounds :
    LeftAtlasDecodedSplitBounds (G := G) (r := r)
      Split leftSupport ℓ leftDecoded K
  rightBounds :
    RightCanonicalDecodedSplitBounds (G := G) (r := r)
      Split ℓ rightInput K

/-- Output of the canonical decoded-split composition for the fixed decoded maps in `input`. -/
inductive ConcreteCanonicalDecodedSplitOutput
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (input : ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ) : Prop
  | intro
    (labU : G.LeftLabeling)
    (labV : G.RightLabeling)
    (leftMiss :
      leftSingletonMissMass (G := G) (r := r) input.leftDecoded labU ≤
        K * (1 - leftConsistencyValue ℓ))
    (rightMiss :
      rightSingletonMissMass (G := G) (r := r) input.rightInput.rightDecoded labV ≤
        K * (1 - rightConsistencyValue ℓ)) :
    ConcreteCanonicalDecodedSplitOutput input

/-- Compose already-produced left/right side outputs into the fixed-input decoded split output. -/
theorem concreteCanonicalDecodedSplitOutput_of_sideOutputs
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    {input : ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ}
    (leftOut : LeftDecodedMissOutput (G := G) (r := r)
      leftConsistencyValue (K := K) ℓ input.leftDecoded)
    (rightOut : RightDecodedMissOutput (G := G) (r := r)
      rightConsistencyValue (K := K) ℓ input.rightInput.rightDecoded) :
    ConcreteCanonicalDecodedSplitOutput (G := G) (r := r) input := by
  cases leftOut with
  | intro labU hleftMiss =>
      cases rightOut with
      | intro labV hrightMiss =>
          exact ConcreteCanonicalDecodedSplitOutput.intro labU labV hleftMiss hrightMiss

/--
Canonical decoded split output obtained by first deriving compact side outputs and only then
composing them.  This keeps the final declaration from expanding the right representative sampler
inside the output type.
-/
theorem concreteCanonicalDecodedSplitOutput_of_input
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (input : ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ) :
    ConcreteCanonicalDecodedSplitOutput (G := G) (r := r) input := by
  refine
    concreteCanonicalDecodedSplitOutput_of_sideOutputs
      (G := G) (r := r) (input := input) ?_ ?_
  · exact
      leftDecodedMissOutput_of_atlasSupport_chosen
        (G := G) (r := r)
        (M := mixedGrassmannUGChosenWeights K
          leftConsistencyValue rightConsistencyValue projectionValue)
        Split input.leftSupport ℓ input.leftDecoded input.leftBounds
  · exact
      rightDecodedMissOutput_of_rightCanonicalBounds
        (G := G) (r := r)
        (M := mixedGrassmannUGChosenWeights K
          leftConsistencyValue rightConsistencyValue projectionValue)
        Split ℓ input.rightInput input.rightBounds

namespace ConcreteCanonicalDecodedSplitOutput

theorem toConclusion
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    {input : ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ}
    (out : ConcreteCanonicalDecodedSplitOutput (G := G) (r := r) input) :
    ConcreteDecodedSplitConclusion (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue (K := K) (τP := τP) ℓ := by
  cases out with
  | intro labU labV hleftMiss hrightMiss =>
      exact
        ConcreteDecodedSplitConclusion.intro
          input.leftDecoded input.rightInput.rightDecoded labU labV
          input.projection hleftMiss hrightMiss

end ConcreteCanonicalDecodedSplitOutput

/-- Final canonical decoded-split conclusion, with the proof factored through side outputs. -/
theorem concreteDecodedSplitConclusion_of_canonicalInput
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (input : ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ) :
    ConcreteDecodedSplitConclusion (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue (K := K) (τP := τP) ℓ := by
  exact
    (concreteCanonicalDecodedSplitOutput_of_input
      (G := G) (r := r) input).toConclusion

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
