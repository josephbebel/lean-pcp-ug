import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.DecodedSplitF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.InterWeightsF2

/-!
# Concrete decoded split from staged inter samplers

This file removes the representative-sampler plumbing from the decoded split theorem.  A caller
who has actual staged off-diagonal inter samplers only needs to supply the substantive local
agreement/robust-decoding inequalities; pair-weight normalization and endpoint coherence
marginals are discharged here from the staged sampler fields.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteStagedDecodedSplit :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteStagedDecodedSplit : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- The concrete left representative sampler induced by a staged inter sampler. -/
def leftRepresentativePairSamplerOfStagedInter
    (u : G.U)
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (stage : LeftInterStagedSampler (G := G) (r := r) u) :
    RepresentativePairSampler
      (leftDecodedVertexObservation (G := G) (r := r)
        leftDecoded leftVertexConsistency u)
      rep :=
  leftRepresentativePairSampler u (fun edge => leftDecoded edge.1)
    (leftVertexConsistency u) rep
    (leftInterPairWeightOfStagedSampler (G := G) (r := r) stage)

/-- The concrete right representative sampler induced by a staged inter sampler. -/
def rightRepresentativePairSamplerOfStagedInter
    (v : G.V)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (stage : RightInterStagedSampler (G := G) (r := r) v) :
    RepresentativePairSampler
      (rightDecodedVertexObservation (G := G) (r := r)
        rightDecoded rightVertexConsistency v)
      rep :=
  rightRepresentativePairSampler v (fun edge => rightDecoded edge.1)
    (rightVertexConsistency v) rep
    (rightInterPairWeightOfStagedSampler (G := G) (r := r) stage)

theorem leftRepresentativePairSamplerOfStagedInter_pairWeight_sum_eq_one
    (u : G.U)
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (stage : LeftInterStagedSampler (G := G) (r := r) u) :
    (∑ e : (leftRepresentativePairSamplerOfStagedInter
        (G := G) (r := r) u leftDecoded leftVertexConsistency rep stage).Pair,
        ((leftRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) u leftDecoded leftVertexConsistency rep stage
          ).pairWeight e : ℝ)) = 1 := by
  change
    (∑ e : (leftRepresentativePairSampler u (fun edge => leftDecoded edge.1)
        (leftVertexConsistency u) rep
        (leftInterPairWeightOfStagedSampler (G := G) (r := r) stage)).Pair,
        ((leftRepresentativePairSampler u (fun edge => leftDecoded edge.1)
          (leftVertexConsistency u) rep
          (leftInterPairWeightOfStagedSampler (G := G) (r := r) stage)).pairWeight e : ℝ)) = 1
  exact
    leftRepresentativePairSampler_pairWeight_sum_eq_one_of_stagedSampler
      (G := G) (r := r) u (fun edge => leftDecoded edge.1)
      (leftVertexConsistency u) rep stage

theorem rightRepresentativePairSamplerOfStagedInter_pairWeight_sum_eq_one
    (v : G.V)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (stage : RightInterStagedSampler (G := G) (r := r) v) :
    (∑ e : (rightRepresentativePairSamplerOfStagedInter
        (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage).Pair,
        ((rightRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
          ).pairWeight e : ℝ)) = 1 := by
  change
    (∑ e : (rightRepresentativePairSampler v (fun edge => rightDecoded edge.1)
        (rightVertexConsistency v) rep
        (rightInterPairWeightOfStagedSampler (G := G) (r := r) stage)).Pair,
        ((rightRepresentativePairSampler v (fun edge => rightDecoded edge.1)
          (rightVertexConsistency v) rep
          (rightInterPairWeightOfStagedSampler (G := G) (r := r) stage)).pairWeight e : ℝ)) = 1
  exact
    rightRepresentativePairSampler_pairWeight_sum_eq_one_of_stagedSampler
      (G := G) (r := r) v (fun edge => rightDecoded edge.1)
      (rightVertexConsistency v) rep stage

theorem leftRepresentativePairSamplerOfStagedInter_leftCoherenceMiss_eq
    (u : G.U)
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (stage : LeftInterStagedSampler (G := G) (r := r) u) :
    (leftRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) u leftDecoded leftVertexConsistency rep stage
      ).leftCoherenceMiss =
      (leftDecodedVertexObservation (G := G) (r := r)
        leftDecoded leftVertexConsistency u).representativeCoherenceMiss rep := by
  simpa [leftRepresentativePairSamplerOfStagedInter, leftDecodedVertexObservation] using
    leftRepresentativePairSampler_leftCoherenceMiss_eq_of_stagedSampler
      (G := G) (r := r) u (fun edge => leftDecoded edge.1)
      (leftVertexConsistency u) rep stage

theorem leftRepresentativePairSamplerOfStagedInter_rightCoherenceMiss_eq
    (u : G.U)
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (stage : LeftInterStagedSampler (G := G) (r := r) u) :
    (leftRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) u leftDecoded leftVertexConsistency rep stage
      ).rightCoherenceMiss =
      (leftDecodedVertexObservation (G := G) (r := r)
        leftDecoded leftVertexConsistency u).representativeCoherenceMiss rep := by
  simpa [leftRepresentativePairSamplerOfStagedInter, leftDecodedVertexObservation] using
    leftRepresentativePairSampler_rightCoherenceMiss_eq_of_stagedSampler
      (G := G) (r := r) u (fun edge => leftDecoded edge.1)
      (leftVertexConsistency u) rep stage

theorem rightRepresentativePairSamplerOfStagedInter_leftCoherenceMiss_eq
    (v : G.V)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (stage : RightInterStagedSampler (G := G) (r := r) v) :
    (rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
      ).leftCoherenceMiss =
      (rightDecodedVertexObservation (G := G) (r := r)
        rightDecoded rightVertexConsistency v).representativeCoherenceMiss rep := by
  simpa [rightRepresentativePairSamplerOfStagedInter, rightDecodedVertexObservation] using
    rightRepresentativePairSampler_leftCoherenceMiss_eq_of_stagedSampler
      (G := G) (r := r) v (fun edge => rightDecoded edge.1)
      (rightVertexConsistency v) rep stage

theorem rightRepresentativePairSamplerOfStagedInter_rightCoherenceMiss_eq
    (v : G.V)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (stage : RightInterStagedSampler (G := G) (r := r) v) :
    (rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
      ).rightCoherenceMiss =
      (rightDecodedVertexObservation (G := G) (r := r)
        rightDecoded rightVertexConsistency v).representativeCoherenceMiss rep := by
  simpa [rightRepresentativePairSamplerOfStagedInter, rightDecodedVertexObservation] using
    rightRepresentativePairSampler_rightCoherenceMiss_eq_of_stagedSampler
      (G := G) (r := r) v (fun edge => rightDecoded edge.1)
      (rightVertexConsistency v) rep stage

/--
Concrete decoded split where the representative pair samplers are built from staged inter
samplers.  This is the intended interface after constructing the actual Grassmann off-diagonal
keys.
-/
theorem exists_concreteDecodedSplit_of_stagedRepresentativeAggregation
    {Labeling : Type*} {K τP B : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit)
    (ℓ : Labeling)
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rightVertexConsistency : G.V → ℝ)
    (hprojection :
      projectionValue ℓ ≤
          τP + (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonProjectionCompatible leftDecoded rightDecoded))
    (hB0 : 0 ≤ B)
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    (leftStage : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (leftFiberPairAgreement leftξ leftζ : G.U → ℝ)
    (hleftξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hleftζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hleftFiber_le_coh : ∀ u : G.U,
      leftFiberPairAgreement u ≤
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u).representativeCoherenceMass (leftRep u))
    (hleftRobust : ∀ u : G.U,
      1 - (leftξ u + 2 * leftζ u) ≤
          (leftRepresentativePairSamplerOfStagedInter
            (G := G) (r := r) u leftDecoded leftVertexConsistency
            (leftRep u) (leftStage u)).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.a,
          (leftDecodedVertexObservation (G := G) (r := r)
            leftDecoded leftVertexConsistency u).representativeMissMass (leftRep u) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (leftξ u + 2 * leftζ u))
    (hleftInter : ∀ u : G.U,
      1 - leftξ u ≤
        (leftRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) u leftDecoded leftVertexConsistency
          (leftRep u) (leftStage u)).interPairAgreement)
    (hleftFiber : ∀ u : G.U, 1 - leftζ u ≤ leftFiberPairAgreement u)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hleftK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) /
          Split.αLf) ≤
          K)
    (hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightStage : ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v)
    (rightFiberPairAgreement rightξ rightζ : G.V → ℝ)
    (hrightξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hrightζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hrightFiber_le_coh : ∀ v : G.V,
      rightFiberPairAgreement v ≤
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).representativeCoherenceMass (rightRep v))
    (hrightRobust : ∀ v : G.V,
      1 - (rightξ v + 2 * rightζ v) ≤
          (rightRepresentativePairSamplerOfStagedInter
            (G := G) (r := r) v rightDecoded rightVertexConsistency
            (rightRep v) (rightStage v)).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.b,
          (rightDecodedVertexObservation (G := G) (r := r)
            rightDecoded rightVertexConsistency v).representativeMissMass (rightRep v) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (rightξ v + 2 * rightζ v))
    (hrightInter : ∀ v : G.V,
      1 - rightξ v ≤
        (rightRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) v rightDecoded rightVertexConsistency
          (rightRep v) (rightStage v)).interPairAgreement)
    (hrightFiber : ∀ v : G.V, 1 - rightζ v ≤ rightFiberPairAgreement v)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hrightK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) /
          Split.αRf) ≤
          K)
    (hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1) :
    ∃ leftDecoded' rightDecoded' : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
    ∃ labU : G.LeftLabeling,
    ∃ labV : G.RightLabeling,
      projectionValue ℓ ≤
          τP + (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonProjectionCompatible leftDecoded' rightDecoded')
        ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded' labU)
        ≤ K * (1 - leftConsistencyValue ℓ)
        ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonRightMiss rightDecoded' labV)
        ≤ K * (1 - rightConsistencyValue ℓ) := by
  refine
    exists_concreteDecodedSplit_of_representativeAggregation
      (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ
      leftDecoded rightDecoded leftVertexConsistency rightVertexConsistency
      hprojection hB0 leftRep
      (fun u =>
        leftRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) u leftDecoded leftVertexConsistency
          (leftRep u) (leftStage u))
      leftFiberPairAgreement leftξ leftζ hleftξ hleftζ ?_ ?_ ?_
      hleftFiber_le_coh hleftRobust hleftInter hleftFiber
      hαLi0 hαLf0 hleftK hleftInter1 hleftFiber1
      rightRep
      (fun v =>
        rightRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) v rightDecoded rightVertexConsistency
          (rightRep v) (rightStage v))
      rightFiberPairAgreement rightξ rightζ hrightξ hrightζ ?_ ?_ ?_
      hrightFiber_le_coh hrightRobust hrightInter hrightFiber
      hαRi0 hαRf0 hrightK hrightInter1 hrightFiber1
  · intro u
    exact leftRepresentativePairSamplerOfStagedInter_pairWeight_sum_eq_one
      (G := G) (r := r) u leftDecoded leftVertexConsistency (leftRep u) (leftStage u)
  · intro u
    exact leftRepresentativePairSamplerOfStagedInter_leftCoherenceMiss_eq
      (G := G) (r := r) u leftDecoded leftVertexConsistency (leftRep u) (leftStage u)
  · intro u
    exact leftRepresentativePairSamplerOfStagedInter_rightCoherenceMiss_eq
      (G := G) (r := r) u leftDecoded leftVertexConsistency (leftRep u) (leftStage u)
  · intro v
    exact rightRepresentativePairSamplerOfStagedInter_pairWeight_sum_eq_one
      (G := G) (r := r) v rightDecoded rightVertexConsistency (rightRep v) (rightStage v)
  · intro v
    exact rightRepresentativePairSamplerOfStagedInter_leftCoherenceMiss_eq
      (G := G) (r := r) v rightDecoded rightVertexConsistency (rightRep v) (rightStage v)
  · intro v
    exact rightRepresentativePairSamplerOfStagedInter_rightCoherenceMiss_eq
      (G := G) (r := r) v rightDecoded rightVertexConsistency (rightRep v) (rightStage v)

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
