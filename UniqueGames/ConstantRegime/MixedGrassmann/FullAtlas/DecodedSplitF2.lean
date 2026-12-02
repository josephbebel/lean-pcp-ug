import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.EndpointF2
import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.SingletonF2

/-!
# Auxiliary full-atlas endpoint decoded split

This file connects the auxiliary full quotient-atlas endpoint route to the standard concrete
decoded-split interface consumed by the final mixed-Grassmann gap-output theorem, conditional on
the endpoint inputs and bounds on averaged deficits stated in the declarations below.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasDecodedSplit :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasDecodedSplit : NeZero 2 :=
  ⟨by decide⟩

namespace CompatibleEdgeMass

/--
If a normalized weighted average of agreements is at least `value`, then the corresponding
average of canonical deficits `1 - agreement` is at most `1 - value`.
-/
theorem weightedValue_one_sub_le_one_sub_of_le
    {Z : Type*} [Fintype Z]
    (weight : Z → NNReal) (hsum : (∑ z : Z, (weight z : ℝ)) = 1)
    (A : Z → ℝ) {value : ℝ}
    (hvalue : value ≤ weightedValue weight A) :
    weightedValue weight (fun z => 1 - A z) ≤ 1 - value := by
  classical
  unfold weightedValue at hvalue ⊢
  have hsumA :
      (∑ z : Z, (weight z : ℝ) * (1 - A z)) =
        1 - ∑ z : Z, (weight z : ℝ) * A z := by
    calc
      (∑ z : Z, (weight z : ℝ) * (1 - A z))
          = ∑ z : Z, ((weight z : ℝ) - (weight z : ℝ) * A z) := by
            apply Finset.sum_congr rfl
            intro z _
            ring
      _ = (∑ z : Z, (weight z : ℝ)) -
            ∑ z : Z, (weight z : ℝ) * A z := by
            rw [Finset.sum_sub_distrib]
      _ = 1 - ∑ z : Z, (weight z : ℝ) * A z := by
            rw [hsum]
  rw [hsumA]
  linarith

end CompatibleEdgeMass

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

def fullAtlasCanonicalFiberAgreement {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ :=
  fullAtlasRepresentativeCoherenceMass decoded rep

def fullAtlasCanonicalInterDeficit {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r) : ℝ :=
  1 - fullAtlasInterPairAgreement decoded

def fullAtlasCanonicalFiberDeficit {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ :=
  1 - fullAtlasCanonicalFiberAgreement decoded rep

theorem fullAtlasCanonicalEndpointBounds {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) :
    FullAtlasRobustEndpointBounds decoded rep
      (fullAtlasCanonicalFiberAgreement decoded rep)
      (fullAtlasCanonicalInterDeficit decoded)
      (fullAtlasCanonicalFiberDeficit decoded rep) := by
  refine ⟨?_, ?_, ?_⟩
  · exact le_rfl
  · unfold fullAtlasCanonicalInterDeficit
    have h :
        1 - (1 - fullAtlasInterPairAgreement decoded) =
          fullAtlasInterPairAgreement decoded := by
      ring
    rw [h]
  · unfold fullAtlasCanonicalFiberDeficit fullAtlasCanonicalFiberAgreement
    have h :
        1 - (1 - fullAtlasRepresentativeCoherenceMass decoded rep) =
          fullAtlasRepresentativeCoherenceMass decoded rep := by
      ring
    rw [h]

theorem leftAuxiliaryFullAtlasCanonicalInterDeficit_avg_le
    [Nonempty G.U]
    (decoded : AuxiliaryPatchDecoded G r)
    {value : ℝ}
    (hvalue :
      value ≤
        CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            fullAtlasInterPairAgreement
              (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u))) :
    CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          fullAtlasCanonicalInterDeficit
            (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u))
      ≤ 1 - value := by
  change
    CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          1 -
            fullAtlasInterPairAgreement
              (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u))
      ≤ 1 - value
  exact CompatibleEdgeMass.weightedValue_one_sub_le_one_sub_of_le
    (fun u : G.U => uniformObservationWeight u)
    (uniformObservationWeight_sum_eq_one (Patch := G.U))
    (fun u =>
      fullAtlasInterPairAgreement
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u))
    hvalue

theorem leftAuxiliaryFullAtlasCanonicalFiberDeficit_avg_le
    [Nonempty G.U]
    (decoded : AuxiliaryPatchDecoded G r)
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    {value : ℝ}
    (hvalue :
      value ≤
        CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            fullAtlasCanonicalFiberAgreement
              (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
              (leftRep u))) :
    CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          fullAtlasCanonicalFiberDeficit
            (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
            (leftRep u))
      ≤ 1 - value := by
  change
    CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          1 -
            fullAtlasCanonicalFiberAgreement
              (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
              (leftRep u))
      ≤ 1 - value
  exact CompatibleEdgeMass.weightedValue_one_sub_le_one_sub_of_le
    (fun u : G.U => uniformObservationWeight u)
    (uniformObservationWeight_sum_eq_one (Patch := G.U))
    (fun u =>
      fullAtlasCanonicalFiberAgreement
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    hvalue

theorem rightAuxiliaryFullAtlasCanonicalInterDeficit_avg_le
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (decoded : AuxiliaryPatchDecoded G r)
    {value : ℝ}
    (hvalue :
      value ≤
        CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v =>
            fullAtlasInterPairAgreement
              (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v))) :
    CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          fullAtlasCanonicalInterDeficit
            (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v))
      ≤ 1 - value := by
  change
    CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          1 -
            fullAtlasInterPairAgreement
              (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v))
      ≤ 1 - value
  exact CompatibleEdgeMass.weightedValue_one_sub_le_one_sub_of_le
    (rightVertexEdgeMarginalWeight (G := G) (r := r))
    (rightVertexEdgeMarginalWeight_sum_eq_one (G := G) (r := r))
    (fun v =>
      fullAtlasInterPairAgreement
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v))
    hvalue

theorem rightAuxiliaryFullAtlasCanonicalFiberDeficit_avg_le
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (decoded : AuxiliaryPatchDecoded G r)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    {value : ℝ}
    (hvalue :
      value ≤
        CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v =>
            fullAtlasCanonicalFiberAgreement
              (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
              (rightRep v))) :
    CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          fullAtlasCanonicalFiberDeficit
            (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
            (rightRep v))
      ≤ 1 - value := by
  change
    CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          1 -
            fullAtlasCanonicalFiberAgreement
              (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
              (rightRep v))
      ≤ 1 - value
  exact CompatibleEdgeMass.weightedValue_one_sub_le_one_sub_of_le
    (rightVertexEdgeMarginalWeight (G := G) (r := r))
    (rightVertexEdgeMarginalWeight_sum_eq_one (G := G) (r := r))
    (fun v =>
      fullAtlasCanonicalFiberAgreement
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    hvalue

/--
Auxiliary full-atlas endpoint data produces the concrete decoded-split witnesses used by the
final native mixed-Grassmann soundness route.

The decoded maps are the projection-induced left and right decoders obtained from the auxiliary
full-atlas decoded assignment.  The endpoint theorem supplies the left/right singleton miss
bounds after projecting the auxiliary atlas back to actual quotient projection edges.
-/
theorem exists_concreteDecodedSplit_of_auxiliaryFullAtlasEndpoint
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {Labeling : Type*} {K τP : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit)
    (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (hprojection :
      projectionValue ℓ ≤
          τP + (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonProjectionCompatible
                (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded)
                (auxiliaryProjectionRightDecoded (G := G) (r := r) decoded)))
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    (leftInput : ∀ u : G.U,
      FullAtlasRobustEndpointInput G.a r
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    (leftFiberPairAgreement leftξ leftζ : G.U → ℝ)
    (leftBounds : ∀ u : G.U,
      FullAtlasRobustEndpointBounds
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u) (leftFiberPairAgreement u) (leftξ u) (leftζ u))
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightInput : ∀ v : G.V,
      FullAtlasRobustEndpointInput G.b r
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    (rightFiberPairAgreement rightξ rightζ : G.V → ℝ)
    (rightBounds : ∀ v : G.V,
      FullAtlasRobustEndpointBounds
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v) (rightFiberPairAgreement v) (rightξ v) (rightζ v))
    {KLeft KRight : ℝ}
    (hleftξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hleftζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hrightξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hrightζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hleftK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αLf) ≤
          KLeft)
    (hrightK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αRf) ≤
          KRight)
    (hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1)
    (hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1)
    (hKLeft :
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K)
    (hKRight : KRight ≤ K)
    (hleftValue1 : leftConsistencyValue ℓ ≤ 1)
    (hrightValue1 : rightConsistencyValue ℓ ≤ 1) :
    ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
    ∃ labU : G.LeftLabeling,
    ∃ labV : G.RightLabeling,
      projectionValue ℓ ≤
          τP + (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonProjectionCompatible leftDecoded rightDecoded)
        ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU)
        ≤ K * (1 - leftConsistencyValue ℓ)
        ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonRightMiss rightDecoded labV)
        ≤ K * (1 - rightConsistencyValue ℓ) := by
  classical
  have hmisses :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        projectionLeftMissMass (G := G) (r := r) decoded labU ≤
          K * (1 - leftConsistencyValue ℓ) ∧
        projectionRightMissMass (G := G) (r := r) decoded labV ≤
          K * (1 - rightConsistencyValue ℓ) := by
    simpa [mixedGrassmannUGChosenWeights] using
      auxiliaryAtlas_projectionMisses_le_consistencyDeficits_of_fullAtlasEndpoint
        (G := G) (r := r)
        (M := mixedGrassmannUGChosenWeights K
          leftConsistencyValue rightConsistencyValue projectionValue)
        Split ℓ decoded
        leftRep leftInput leftFiberPairAgreement leftξ leftζ leftBounds
        rightRep rightInput rightFiberPairAgreement rightξ rightζ rightBounds
        hleftξ hleftζ hrightξ hrightζ hαLi0 hαLf0 hαRi0 hαRf0
        hleftK hrightK hleftInter1 hleftFiber1 hrightInter1 hrightFiber1
        hKLeft hKRight hleftValue1 hrightValue1
  rcases hmisses with ⟨labU, labV, hleftMiss, hrightMiss⟩
  refine
    ⟨auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded,
      auxiliaryProjectionRightDecoded (G := G) (r := r) decoded,
      labU, labV, hprojection, ?_, ?_⟩
  · rw [← projectionLeftMissMass_eq_uniformEdgeWeight_singletonLeftMiss
      (G := G) (r := r) decoded labU]
    exact hleftMiss
  · rw [← projectionRightMissMass_eq_uniformEdgeWeight_singletonRightMiss
      (G := G) (r := r) decoded labV]
    exact hrightMiss

/--
Canonical full-atlas endpoint data is enough for the concrete decoded-split interface.

This version removes the explicit per-vertex `ξ`/`ζ` and fiber-agreement inputs from callers:
`ξ` is the inter-pair deficit and `ζ` is the representative-coherence deficit.  The remaining
sampler work is therefore reduced to proving that the component consistency values are bounded by
the averaged native full-atlas inter and representative-coherence agreement quantities.
-/
theorem exists_concreteDecodedSplit_of_auxiliaryFullAtlasCanonicalEndpoint
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {Labeling : Type*} {K τP : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit)
    (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (hprojection :
      projectionValue ℓ ≤
          τP + (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonProjectionCompatible
                (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded)
                (auxiliaryProjectionRightDecoded (G := G) (r := r) decoded)))
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    (leftInput : ∀ u : G.U,
      FullAtlasRobustEndpointInput G.a r
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightInput : ∀ v : G.V,
      FullAtlasRobustEndpointInput G.b r
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    {KLeft KRight : ℝ}
    (hleftInterValue :
      Split.leftInterConsistencyValue ℓ ≤
        CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            fullAtlasInterPairAgreement
              (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)))
    (hleftFiberValue :
      Split.leftFiberConsistencyValue ℓ ≤
        CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            fullAtlasCanonicalFiberAgreement
              (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
              (leftRep u)))
    (hrightInterValue :
      Split.rightInterConsistencyValue ℓ ≤
        CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v =>
            fullAtlasInterPairAgreement
              (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)))
    (hrightFiberValue :
      Split.rightFiberConsistencyValue ℓ ≤
        CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v =>
            fullAtlasCanonicalFiberAgreement
              (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
              (rightRep v)))
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hleftK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αLf) ≤
          KLeft)
    (hrightK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αRf) ≤
          KRight)
    (hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1)
    (hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1)
    (hKLeft :
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K)
    (hKRight : KRight ≤ K)
    (hleftValue1 : leftConsistencyValue ℓ ≤ 1)
    (hrightValue1 : rightConsistencyValue ℓ ≤ 1) :
    ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
    ∃ labU : G.LeftLabeling,
    ∃ labV : G.RightLabeling,
      projectionValue ℓ ≤
          τP + (1 - τP) *
            CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonProjectionCompatible leftDecoded rightDecoded)
        ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU)
        ≤ K * (1 - leftConsistencyValue ℓ)
        ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonRightMiss rightDecoded labV)
        ≤ K * (1 - rightConsistencyValue ℓ) := by
  classical
  exact exists_concreteDecodedSplit_of_auxiliaryFullAtlasEndpoint
    (G := G) (r := r) (K := K) (τP := τP)
    leftConsistencyValue rightConsistencyValue projectionValue Split ℓ decoded
    hprojection
    leftRep leftInput
    (fun u =>
      fullAtlasCanonicalFiberAgreement
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    (fun u =>
      fullAtlasCanonicalInterDeficit
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u))
    (fun u =>
      fullAtlasCanonicalFiberDeficit
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    (fun u =>
      fullAtlasCanonicalEndpointBounds
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    rightRep rightInput
    (fun v =>
      fullAtlasCanonicalFiberAgreement
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    (fun v =>
      fullAtlasCanonicalInterDeficit
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v))
    (fun v =>
      fullAtlasCanonicalFiberDeficit
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    (fun v =>
      fullAtlasCanonicalEndpointBounds
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    (leftAuxiliaryFullAtlasCanonicalInterDeficit_avg_le
      (G := G) (r := r) decoded hleftInterValue)
    (leftAuxiliaryFullAtlasCanonicalFiberDeficit_avg_le
      (G := G) (r := r) decoded leftRep hleftFiberValue)
    (rightAuxiliaryFullAtlasCanonicalInterDeficit_avg_le
      (G := G) (r := r) decoded hrightInterValue)
    (rightAuxiliaryFullAtlasCanonicalFiberDeficit_avg_le
      (G := G) (r := r) decoded rightRep hrightFiberValue)
    hαLi0 hαLf0 hαRi0 hαRf0 hleftK hrightK
    hleftInter1 hleftFiber1 hrightInter1 hrightFiber1
    hKLeft hKRight hleftValue1 hrightValue1

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
