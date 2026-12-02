import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.ComponentSplitF2
import UniqueGames.ConstantRegime.MixedGrassmann.RepresentativeSplitF2
import UniqueGames.ConstantRegime.MixedGrassmann.GlobalMissF2

/-!
# Concrete decoded representative split

This file specializes the representative-aggregation/split-absorption theorem to the concrete
binary mixed-Grassmann vertex observations.  It is the bridge from vertexwise representatives and
inter/fiber agreement data to the global singleton-miss hypotheses used by the final mixed
Grassmann gap route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteDecodedSplit :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteDecodedSplit : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Concrete left vertex observation induced by a global decoded quotient labeling. -/
def leftDecodedVertexObservation
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.U → ℝ)
    (u : G.U) : QuotientObservationSystem 2 G.a r :=
  leftVertexObservation (G := G) (r := r) u
    (fun edge => leftDecoded edge.1) (vertexConsistency u)

/-- Concrete right vertex observation induced by a global decoded quotient labeling. -/
def rightDecodedVertexObservation
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.V → ℝ)
    (v : G.V) : QuotientObservationSystem 2 G.b r :=
  rightVertexObservation (G := G) (r := r) v
    (fun edge => rightDecoded edge.1) (vertexConsistency v)

/--
Left global singleton-miss mass equals the uniform vertex-weighted miss mass of the concrete
left decoded observations.
-/
theorem uniformEdgeWeight_singletonLeftMiss_eq_weightedMissMass_leftDecodedVertexObservation
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.U → ℝ)
    (labU : G.LeftLabeling) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonLeftMiss leftDecoded labU) =
      weightedMissMass
        (fun u : G.U => uniformObservationWeight u)
        (leftDecodedVertexObservation (G := G) (r := r) leftDecoded vertexConsistency)
        labU := by
  rw [uniformEdgeWeight_singletonLeftMiss_eq_avg_localSingletonLeftMiss]
  change
    E[fun u =>
      CompatibleEdgeMass.weightedMass
        (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
          uniformObservationWeight edge)
        (fun edge => singletonLeftMiss leftDecoded labU edge.1)]
      =
    weightedMissMass
      (fun u : G.U => uniformObservationWeight u)
      (fun u => leftVertexObservation u (fun edge => leftDecoded ↑edge) (vertexConsistency u))
      labU
  exact
    (leftVertexWeightedMissMass_eq_avg_localSingletonLeftMiss
      (G := G) (r := r) leftDecoded vertexConsistency labU).symm

/--
Right global singleton-miss mass equals the induced right-vertex weighted miss mass of the
concrete right decoded observations.
-/
theorem uniformEdgeWeight_singletonRightMiss_eq_weightedMissMass_rightDecodedVertexObservation
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.V → ℝ)
    (labV : G.RightLabeling) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonRightMiss rightDecoded labV) =
      weightedMissMass
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (rightDecodedVertexObservation (G := G) (r := r) rightDecoded vertexConsistency)
        labV := by
  rw [uniformEdgeWeight_singletonRightMiss_eq_weightedMissMass_rightVertexEdgeMarginal]
  rfl

/--
Left concrete representative aggregation, averaged over the uniform left vertices and absorbed
through the native inter/fiber consistency split.
-/
theorem exists_leftLabels_weightedMissMass_le_nativeConsistencyDeficit_of_representativeAggregation
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rep : G.U → QuotientObservationDualRepresentative G.a r)
    (S : ∀ u : G.U,
      RepresentativePairSampler
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u)
        (rep u))
    (B : ℝ) (hB0 : 0 ≤ B)
    {KLeft : ℝ} (fiberPairAgreement ξ ζ : G.U → ℝ)
    (hξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) ξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) ζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hpairWeight :
      ∀ u : G.U, (∑ e : (S u).Pair, ((S u).pairWeight e : ℝ)) = 1)
    (hmargL : ∀ u : G.U,
      (S u).leftCoherenceMiss =
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u).representativeCoherenceMiss (rep u))
    (hmargR : ∀ u : G.U,
      (S u).rightCoherenceMiss =
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u).representativeCoherenceMiss (rep u))
    (hfiber_le_coh : ∀ u : G.U,
      fiberPairAgreement u ≤
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u).representativeCoherenceMass (rep u))
    (hrobust : ∀ u : G.U,
      1 - (ξ u + 2 * ζ u) ≤ (S u).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.a,
          (leftDecodedVertexObservation (G := G) (r := r)
            leftDecoded leftVertexConsistency u).representativeMissMass (rep u) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ u + 2 * ζ u))
    (hinter : ∀ u : G.U, 1 - ξ u ≤ (S u).interPairAgreement)
    (hfiber : ∀ u : G.U, 1 - ζ u ≤ fiberPairAgreement u)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) /
          Split.αLf) ≤
          KLeft)
    (hInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1) :
    ∃ labU : G.LeftLabeling,
      weightedMissMass
          (fun u : G.U => uniformObservationWeight u)
          (leftDecodedVertexObservation (G := G) (r := r)
            leftDecoded leftVertexConsistency)
          labU ≤
        KLeft * (1 - M.leftConsistencyValue ℓ) := by
  refine
    leftMiss_le_nativeConsistencyDeficit_of_representativeAggregation_withBase
      (Split := Split) (ℓ := ℓ)
      (m := fun u : G.U => uniformObservationWeight u)
      (Obs := leftDecodedVertexObservation (G := G) (r := r)
        leftDecoded leftVertexConsistency)
      rep S B hB0 fiberPairAgreement ξ ζ hξ hζ hpairWeight ?_ hmargL hmargR
      hfiber_le_coh hrobust hinter hfiber hαLi0 hαLf0 hK hInter1 hFiber1
  intro u
  exact leftVertexObservation_weight_sum_eq_one (G := G) (r := r) u
    (fun edge => leftDecoded edge.1) (leftVertexConsistency u)

/--
Right concrete representative aggregation, averaged over the true right-vertex edge marginal and
absorbed through the native inter/fiber consistency split.
-/
theorem exists_rightLabels_weightedMissMass_le_nativeConsistencyDeficit_of_representativeAggregation
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : G.V → QuotientObservationDualRepresentative G.b r)
    (S : ∀ v : G.V,
      RepresentativePairSampler
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v)
        (rep v))
    (B : ℝ) (hB0 : 0 ≤ B)
    {KRight : ℝ} (fiberPairAgreement ξ ζ : G.V → ℝ)
    (hξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) ξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) ζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hpairWeight :
      ∀ v : G.V, (∑ e : (S v).Pair, ((S v).pairWeight e : ℝ)) = 1)
    (hmargL : ∀ v : G.V,
      (S v).leftCoherenceMiss =
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).representativeCoherenceMiss (rep v))
    (hmargR : ∀ v : G.V,
      (S v).rightCoherenceMiss =
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).representativeCoherenceMiss (rep v))
    (hfiber_le_coh : ∀ v : G.V,
      fiberPairAgreement v ≤
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).representativeCoherenceMass (rep v))
    (hrobust : ∀ v : G.V,
      1 - (ξ v + 2 * ζ v) ≤ (S v).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.b,
          (rightDecodedVertexObservation (G := G) (r := r)
            rightDecoded rightVertexConsistency v).representativeMissMass (rep v) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ v + 2 * ζ v))
    (hinter : ∀ v : G.V, 1 - ξ v ≤ (S v).interPairAgreement)
    (hfiber : ∀ v : G.V, 1 - ζ v ≤ fiberPairAgreement v)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) /
          Split.αRf) ≤
          KRight)
    (hInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1) :
    ∃ labV : G.RightLabeling,
      weightedMissMass
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (rightDecodedVertexObservation (G := G) (r := r)
            rightDecoded rightVertexConsistency)
          labV ≤
        KRight * (1 - M.rightConsistencyValue ℓ) := by
  refine
    rightMiss_le_nativeConsistencyDeficit_of_representativeAggregation_withBase
      (Split := Split) (ℓ := ℓ)
      (m := rightVertexEdgeMarginalWeight (G := G) (r := r))
      (Obs := rightDecodedVertexObservation (G := G) (r := r)
        rightDecoded rightVertexConsistency)
      rep S B hB0 fiberPairAgreement ξ ζ hξ hζ hpairWeight ?_ hmargL hmargR
      hfiber_le_coh hrobust hinter hfiber hαRi0 hαRf0 hK hInter1 hFiber1
  intro v
  exact rightVertexObservation_weight_sum_eq_one (G := G) (r := r) v
    (fun edge => rightDecoded edge.1) (rightVertexConsistency v)

/--
Concrete decoded split from projection decoding plus left/right representative aggregation.

The conclusion is exactly the decoded hypothesis consumed by
`mixedGrassmannChosenGapOutput_of_representativeSplitHitsWithBase`.
-/
theorem exists_concreteDecodedSplit_of_representativeAggregation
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
    (leftS : ∀ u : G.U,
      RepresentativePairSampler
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u)
        (leftRep u))
    (leftFiberPairAgreement leftξ leftζ : G.U → ℝ)
    (hleftξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hleftζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hleftPairWeight :
      ∀ u : G.U, (∑ e : (leftS u).Pair, ((leftS u).pairWeight e : ℝ)) = 1)
    (hleftMargL : ∀ u : G.U,
      (leftS u).leftCoherenceMiss =
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u).representativeCoherenceMiss (leftRep u))
    (hleftMargR : ∀ u : G.U,
      (leftS u).rightCoherenceMiss =
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u).representativeCoherenceMiss (leftRep u))
    (hleftFiber_le_coh : ∀ u : G.U,
      leftFiberPairAgreement u ≤
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded leftVertexConsistency u).representativeCoherenceMass (leftRep u))
    (hleftRobust : ∀ u : G.U,
      1 - (leftξ u + 2 * leftζ u) ≤ (leftS u).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.a,
          (leftDecodedVertexObservation (G := G) (r := r)
            leftDecoded leftVertexConsistency u).representativeMissMass (leftRep u) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (leftξ u + 2 * leftζ u))
    (hleftInter : ∀ u : G.U, 1 - leftξ u ≤ (leftS u).interPairAgreement)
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
    (rightS : ∀ v : G.V,
      RepresentativePairSampler
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v)
        (rightRep v))
    (rightFiberPairAgreement rightξ rightζ : G.V → ℝ)
    (hrightξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hrightζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hrightPairWeight :
      ∀ v : G.V, (∑ e : (rightS v).Pair, ((rightS v).pairWeight e : ℝ)) = 1)
    (hrightMargL : ∀ v : G.V,
      (rightS v).leftCoherenceMiss =
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).representativeCoherenceMiss (rightRep v))
    (hrightMargR : ∀ v : G.V,
      (rightS v).rightCoherenceMiss =
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).representativeCoherenceMiss (rightRep v))
    (hrightFiber_le_coh : ∀ v : G.V,
      rightFiberPairAgreement v ≤
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).representativeCoherenceMass (rightRep v))
    (hrightRobust : ∀ v : G.V,
      1 - (rightξ v + 2 * rightζ v) ≤ (rightS v).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.b,
          (rightDecodedVertexObservation (G := G) (r := r)
            rightDecoded rightVertexConsistency v).representativeMissMass (rightRep v) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (rightξ v + 2 * rightζ v))
    (hrightInter : ∀ v : G.V, 1 - rightξ v ≤ (rightS v).interPairAgreement)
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
  let M :=
    mixedGrassmannUGChosenWeights K
      leftConsistencyValue rightConsistencyValue projectionValue
  rcases
      exists_leftLabels_weightedMissMass_le_nativeConsistencyDeficit_of_representativeAggregation
        (G := G) (r := r) (M := M)
        Split ℓ leftDecoded leftVertexConsistency leftRep leftS B hB0
        leftFiberPairAgreement leftξ leftζ hleftξ hleftζ hleftPairWeight
        hleftMargL hleftMargR hleftFiber_le_coh hleftRobust hleftInter hleftFiber
        hαLi0 hαLf0 hleftK hleftInter1 hleftFiber1 with
    ⟨labU, hleftMiss⟩
  rcases
      exists_rightLabels_weightedMissMass_le_nativeConsistencyDeficit_of_representativeAggregation
        (G := G) (r := r) (M := M)
        Split ℓ rightDecoded rightVertexConsistency rightRep rightS B hB0
        rightFiberPairAgreement rightξ rightζ hrightξ hrightζ hrightPairWeight
        hrightMargL hrightMargR hrightFiber_le_coh hrightRobust hrightInter hrightFiber
        hαRi0 hαRf0 hrightK hrightInter1 hrightFiber1 with
    ⟨labV, hrightMiss⟩
  refine ⟨leftDecoded, rightDecoded, labU, labV, hprojection, ?_, ?_⟩
  · rw [uniformEdgeWeight_singletonLeftMiss_eq_weightedMissMass_leftDecodedVertexObservation]
    exact hleftMiss
  · rw [uniformEdgeWeight_singletonRightMiss_eq_weightedMissMass_rightDecodedVertexObservation]
    exact hrightMiss

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
