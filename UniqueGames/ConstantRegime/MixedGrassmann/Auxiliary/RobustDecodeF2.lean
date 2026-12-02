import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.AtlasF2
import UniqueGames.ConstantRegime.MixedGrassmann.RepresentativeSplitF2

/-!
# Robust decoding bridge for the auxiliary full quotient atlas

This file packages the full quotient-patch atlas as a `QuotientObservationSystem`, then connects
the existing representative-split robust theorem to the auxiliary atlas miss quantities from
`LongCodeVerifierCompressedQaryMixedGrassmannAuxiliaryAtlasF2`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryRobustDecode :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryRobustDecode : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- The full quotient-patch atlas as a quotient observation system. -/
def fullQuotientPatchObservation {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    QuotientObservationSystem 2 m r where
  Patch := QuotientPatch 2 m r
  fintypePatch := by
    classical
    infer_instance
  weight := uniformObservationWeight
  patch := id
  value := decoded
  consistencyValue := consistencyValue

/-- Full quotient-patch observations have normalized uniform patch weight. -/
theorem fullQuotientPatchObservation_weight_sum_eq_one
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    (∑ patch : (fullQuotientPatchObservation (m := m) (r := r)
        decoded consistencyValue).Patch,
      (((fullQuotientPatchObservation (m := m) (r := r)
        decoded consistencyValue).weight patch) : ℝ)) = 1 := by
  dsimp [fullQuotientPatchObservation]
  exact uniformObservationWeight_sum_eq_one

/-- Singleton miss in the full quotient-patch observation is the uniform patch miss mass. -/
theorem fullQuotientPatchObservation_missedMass_singleton_eq_uniformMiss
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (lam : AffineLabelSpace 2 m) :
    (fullQuotientPatchObservation (m := m) (r := r)
        decoded consistencyValue).missedMassBy
        ({lam} : Finset (AffineLabelSpace 2 m)) =
      CompatibleEdgeMass.weightedMass
        (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
        (fun patch : QuotientPatch 2 m r => decoded patch ≠ patch.eval lam) := by
  classical
  let Obs :=
    fullQuotientPatchObservation (m := m) (r := r) decoded consistencyValue
  calc
    Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 m))
        =
      CompatibleEdgeMass.weightedMass Obs.weight
        (fun patch => (Obs.patch patch).eval lam ≠ Obs.value patch) := by
          exact QuotientObservationSystem.missedMass_singleton_eq Obs lam
    _ =
      CompatibleEdgeMass.weightedMass
        (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
        (fun patch : QuotientPatch 2 m r => decoded patch ≠ patch.eval lam) := by
          unfold CompatibleEdgeMass.weightedMass
          apply Finset.sum_congr rfl
          intro patch _
          by_cases h : decoded patch = patch.eval lam
          · have hObs : (Obs.patch patch).eval lam = Obs.value patch := by
              change patch.eval lam = decoded patch
              exact h.symm
            simp [hObs, h]
          · have hObs : (Obs.patch patch).eval lam ≠ Obs.value patch := by
              change patch.eval lam ≠ decoded patch
              exact fun h' => h h'.symm
            simp [hObs, h]
            change uniformObservationWeight patch = uniformObservationWeight patch
            rfl

/-- Full left auxiliary atlas observation at one left vertex. -/
def leftFullAtlasObservation
    (decoded : AuxiliaryPatchDecoded G r)
    (leftConsistencyValue : G.U → ℝ) (u : G.U) :
    QuotientObservationSystem 2 G.a r :=
  fullQuotientPatchObservation
    (m := G.a) (r := r)
    (fun patch : QuotientPatch 2 G.a r =>
      decoded (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch))
    (leftConsistencyValue u)

/-- Full right auxiliary atlas observation at one right vertex. -/
def rightFullAtlasObservation
    (decoded : AuxiliaryPatchDecoded G r)
    (rightConsistencyValue : G.V → ℝ) (v : G.V) :
    QuotientObservationSystem 2 G.b r :=
  fullQuotientPatchObservation
    (m := G.b) (r := r)
    (fun patch : QuotientPatch 2 G.b r =>
      decoded (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch))
    (rightConsistencyValue v)

/-- Auxiliary left-atlas miss is the weighted miss mass of the full quotient-patch observations. -/
theorem leftAtlasMissMass_eq_weightedMissMass_leftFullAtlasObservation
    (decoded : AuxiliaryPatchDecoded G r)
    (leftConsistencyValue : G.U → ℝ)
    (labU : G.LeftLabeling) :
    leftAtlasMissMass (G := G) (r := r) decoded labU =
      weightedMissMass
        (fun u : G.U => uniformObservationWeight u)
        (fun u : G.U =>
          leftFullAtlasObservation (G := G) (r := r)
            decoded leftConsistencyValue u)
        labU := by
  classical
  unfold leftAtlasMissMass weightedMissMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  unfold leftAtlasLocalMissMass leftFullAtlasObservation
  exact
    (fullQuotientPatchObservation_missedMass_singleton_eq_uniformMiss
      (m := G.a) (r := r)
      (fun patch : QuotientPatch 2 G.a r =>
        decoded (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch))
      (leftConsistencyValue u) (labU u)).symm

/-- Auxiliary right-atlas miss is the weighted miss mass of the full quotient-patch observations. -/
theorem rightAtlasMissMass_eq_weightedMissMass_rightFullAtlasObservation
    (decoded : AuxiliaryPatchDecoded G r)
    (rightConsistencyValue : G.V → ℝ)
    (labV : G.RightLabeling) :
    rightAtlasMissMass (G := G) (r := r) decoded labV =
      weightedMissMass
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v : G.V =>
          rightFullAtlasObservation (G := G) (r := r)
            decoded rightConsistencyValue v)
        labV := by
  classical
  unfold rightAtlasMissMass weightedMissMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  unfold rightAtlasLocalMissMass rightFullAtlasObservation
  exact
    (fullQuotientPatchObservation_missedMass_singleton_eq_uniformMiss
      (m := G.b) (r := r)
      (fun patch : QuotientPatch 2 G.b r =>
        decoded (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch))
      (rightConsistencyValue v) (labV v)).symm

/--
Left auxiliary full-atlas robust miss bound from the generic representative-aggregation split.
-/
theorem exists_leftAtlasLabels_miss_le_valueDeficit
    [Nonempty (QuotientPatch 2 G.a r)]
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (leftConsistencyValue : G.U → ℝ)
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    (leftSampler : ∀ u : G.U,
      RepresentativePairSampler
        (leftFullAtlasObservation (G := G) (r := r)
          decoded leftConsistencyValue u)
        (leftRep u))
    (B : ℝ) (hB0 : 0 ≤ B)
    {KLeft : ℝ} (fiberPairAgreement ξ ζ : G.U → ℝ)
    (hξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) ξ
        ≤ 1 - Split.leftInterConsistencyValue ℓ)
    (hζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) ζ
        ≤ 1 - Split.leftFiberConsistencyValue ℓ)
    (hpairWeight : ∀ u : G.U,
      (∑ e : (leftSampler u).Pair, (((leftSampler u).pairWeight e) : ℝ)) = 1)
    (hmargL : ∀ u : G.U,
      (leftSampler u).leftCoherenceMiss =
        (leftFullAtlasObservation (G := G) (r := r)
          decoded leftConsistencyValue u).representativeCoherenceMiss (leftRep u))
    (hmargR : ∀ u : G.U,
      (leftSampler u).rightCoherenceMiss =
        (leftFullAtlasObservation (G := G) (r := r)
          decoded leftConsistencyValue u).representativeCoherenceMiss (leftRep u))
    (hfiber_le_coh : ∀ u : G.U,
      fiberPairAgreement u ≤
        (leftFullAtlasObservation (G := G) (r := r)
          decoded leftConsistencyValue u).representativeCoherenceMass (leftRep u))
    (hrobust : ∀ u : G.U,
      1 - (ξ u + 2 * ζ u) ≤ (leftSampler u).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.a,
          (leftFullAtlasObservation (G := G) (r := r)
            decoded leftConsistencyValue u).representativeMissMass (leftRep u) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ u + 2 * ζ u))
    (hinter : ∀ u : G.U, 1 - ξ u ≤ (leftSampler u).interPairAgreement)
    (hfiber : ∀ u : G.U, 1 - ζ u ≤ fiberPairAgreement u)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) / Split.αLf) ≤
          KLeft)
    (hInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1) :
    ∃ labU : G.LeftLabeling,
      leftAtlasMissMass (G := G) (r := r) decoded labU ≤
        KLeft * (1 - M.leftConsistencyValue ℓ) := by
  classical
  have hobsWeight : ∀ u : G.U,
      (∑ patch : (leftFullAtlasObservation (G := G) (r := r)
          decoded leftConsistencyValue u).Patch,
        (((leftFullAtlasObservation (G := G) (r := r)
          decoded leftConsistencyValue u).weight patch) : ℝ)) = 1 := by
    intro u
    exact fullQuotientPatchObservation_weight_sum_eq_one
      (m := G.a) (r := r)
      (fun patch : QuotientPatch 2 G.a r =>
        decoded (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch))
      (leftConsistencyValue u)
  rcases
      leftMiss_le_nativeConsistencyDeficit_of_representativeAggregation_withBase
        (Z := G.U) (dim := G.a) (r := r)
        Split ℓ
        (fun u : G.U => uniformObservationWeight u)
        (fun u : G.U =>
          leftFullAtlasObservation (G := G) (r := r)
            decoded leftConsistencyValue u)
        leftRep leftSampler B hB0 fiberPairAgreement ξ ζ hξ hζ
        hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
        hinter hfiber hαLi0 hαLf0 hK hInter1 hFiber1 with
    ⟨labU, hmiss⟩
  refine ⟨labU, ?_⟩
  rw [leftAtlasMissMass_eq_weightedMissMass_leftFullAtlasObservation
    (G := G) (r := r) decoded leftConsistencyValue labU]
  exact hmiss

/--
Right auxiliary full-atlas robust miss bound from the generic representative-aggregation split,
using the projection-induced right vertex marginal.
-/
theorem exists_rightAtlasLabels_miss_le_valueDeficit
    [Nonempty (QuotientPatch 2 G.b r)]
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (rightConsistencyValue : G.V → ℝ)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightSampler : ∀ v : G.V,
      RepresentativePairSampler
        (rightFullAtlasObservation (G := G) (r := r)
          decoded rightConsistencyValue v)
        (rightRep v))
    (B : ℝ) (hB0 : 0 ≤ B)
    {KRight : ℝ} (fiberPairAgreement ξ ζ : G.V → ℝ)
    (hξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) ξ
        ≤ 1 - Split.rightInterConsistencyValue ℓ)
    (hζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) ζ
        ≤ 1 - Split.rightFiberConsistencyValue ℓ)
    (hpairWeight : ∀ v : G.V,
      (∑ e : (rightSampler v).Pair, (((rightSampler v).pairWeight e) : ℝ)) = 1)
    (hmargL : ∀ v : G.V,
      (rightSampler v).leftCoherenceMiss =
        (rightFullAtlasObservation (G := G) (r := r)
          decoded rightConsistencyValue v).representativeCoherenceMiss (rightRep v))
    (hmargR : ∀ v : G.V,
      (rightSampler v).rightCoherenceMiss =
        (rightFullAtlasObservation (G := G) (r := r)
          decoded rightConsistencyValue v).representativeCoherenceMiss (rightRep v))
    (hfiber_le_coh : ∀ v : G.V,
      fiberPairAgreement v ≤
        (rightFullAtlasObservation (G := G) (r := r)
          decoded rightConsistencyValue v).representativeCoherenceMass (rightRep v))
    (hrobust : ∀ v : G.V,
      1 - (ξ v + 2 * ζ v) ≤ (rightSampler v).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.b,
          (rightFullAtlasObservation (G := G) (r := r)
            decoded rightConsistencyValue v).representativeMissMass (rightRep v) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ v + 2 * ζ v))
    (hinter : ∀ v : G.V, 1 - ξ v ≤ (rightSampler v).interPairAgreement)
    (hfiber : ∀ v : G.V, 1 - ζ v ≤ fiberPairAgreement v)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) / Split.αRf) ≤
          KRight)
    (hInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1) :
    ∃ labV : G.RightLabeling,
      rightAtlasMissMass (G := G) (r := r) decoded labV ≤
        KRight * (1 - M.rightConsistencyValue ℓ) := by
  classical
  have hobsWeight : ∀ v : G.V,
      (∑ patch : (rightFullAtlasObservation (G := G) (r := r)
          decoded rightConsistencyValue v).Patch,
        (((rightFullAtlasObservation (G := G) (r := r)
          decoded rightConsistencyValue v).weight patch) : ℝ)) = 1 := by
    intro v
    exact fullQuotientPatchObservation_weight_sum_eq_one
      (m := G.b) (r := r)
      (fun patch : QuotientPatch 2 G.b r =>
        decoded (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch))
      (rightConsistencyValue v)
  rcases
      rightMiss_le_nativeConsistencyDeficit_of_representativeAggregation_withBase
        (Z := G.V) (dim := G.b) (r := r)
        Split ℓ
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v : G.V =>
          rightFullAtlasObservation (G := G) (r := r)
            decoded rightConsistencyValue v)
        rightRep rightSampler B hB0 fiberPairAgreement ξ ζ hξ hζ
        hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
        hinter hfiber hαRi0 hαRf0 hK hInter1 hFiber1 with
    ⟨labV, hmiss⟩
  refine ⟨labV, ?_⟩
  rw [rightAtlasMissMass_eq_weightedMissMass_rightFullAtlasObservation
    (G := G) (r := r) decoded rightConsistencyValue labV]
  exact hmiss

/--
Projection endpoint misses are controlled by auxiliary atlas consistency deficits after applying
left domination and right marginal equality.
-/
theorem auxiliaryAtlas_projectionMisses_le_consistencyDeficits
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    (decoded : AuxiliaryPatchDecoded G r)
    {leftConsistencyValue rightConsistencyValue KLeft KRight K : ℝ}
    (hleftAtlas :
      ∃ labU : G.LeftLabeling,
        leftAtlasMissMass (G := G) (r := r) decoded labU ≤
          KLeft * (1 - leftConsistencyValue))
    (hrightAtlas :
      ∃ labV : G.RightLabeling,
        rightAtlasMissMass (G := G) (r := r) decoded labV ≤
          KRight * (1 - rightConsistencyValue))
    (hKLeft :
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K)
    (hKRight : KRight ≤ K)
    (hleftValue1 : leftConsistencyValue ≤ 1)
    (hrightValue1 : rightConsistencyValue ≤ 1) :
    ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      projectionLeftMissMass (G := G) (r := r) decoded labU ≤
        K * (1 - leftConsistencyValue) ∧
      projectionRightMissMass (G := G) (r := r) decoded labV ≤
        K * (1 - rightConsistencyValue) := by
  classical
  rcases hleftAtlas with ⟨labU, hleft⟩
  rcases hrightAtlas with ⟨labV, hright⟩
  refine ⟨labU, labV, ?_, ?_⟩
  · calc
      projectionLeftMissMass (G := G) (r := r) decoded labU
          ≤
        (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
          leftAtlasMissMass (G := G) (r := r) decoded labU :=
            projectionLeftMiss_le_card_mul_leftAtlasMiss
              (G := G) (r := r) decoded labU
      _ ≤
        (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
          (KLeft * (1 - leftConsistencyValue)) := by
            exact mul_le_mul_of_nonneg_left hleft (by positivity)
      _ =
        ((Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft) *
          (1 - leftConsistencyValue) := by
            ring
      _ ≤ K * (1 - leftConsistencyValue) := by
            exact mul_le_mul_of_nonneg_right hKLeft (by linarith)
  · calc
      projectionRightMissMass (G := G) (r := r) decoded labV
          =
        rightAtlasMissMass (G := G) (r := r) decoded labV :=
            projectionRightMiss_eq_rightAtlasMiss (G := G) (r := r) decoded labV
      _ ≤ KRight * (1 - rightConsistencyValue) := hright
      _ ≤ K * (1 - rightConsistencyValue) := by
            exact mul_le_mul_of_nonneg_right hKRight (by linarith)

/-- Projection value bound after auxiliary-atlas miss decoding. -/
theorem projectionValue_le_tau_add_consistencyDeficits_auxiliaryAtlas
    (decoded : AuxiliaryPatchDecoded G r)
    {τP K χ s projectionValue compatibleMass leftConsistencyValue rightConsistencyValue : ℝ}
    (hτP1 : τP ≤ 1)
    (hprojection : projectionValue ≤ τP + (1 - τP) * compatibleMass)
    (hcompatible : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
      compatibleMass ≤
        projectionLeftMissMass (G := G) (r := r) decoded labU +
          projectionRightMissMass (G := G) (r := r) decoded labV + χ + s)
    (hmisses :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        projectionLeftMissMass (G := G) (r := r) decoded labU ≤
          K * (1 - leftConsistencyValue) ∧
        projectionRightMissMass (G := G) (r := r) decoded labV ≤
          K * (1 - rightConsistencyValue)) :
    projectionValue ≤
      τP + (1 - τP) *
        (K * (1 - leftConsistencyValue) +
          K * (1 - rightConsistencyValue) + χ + s) := by
  rcases hmisses with ⟨labU, labV, hleft, hright⟩
  exact projectionValue_le_tau_add_consistencyDeficits
    hτP1 hprojection (hcompatible labU labV) hleft hright

/--
Chosen-weight constant-gap closure for the auxiliary-atlas projection tradeoff.
-/
theorem mixedGrassmannAuxiliary_constantGap
    (decoded : AuxiliaryPatchDecoded G r)
    {K τP χ s γ projectionValue compatibleMass leftConsistencyValue rightConsistencyValue : ℝ}
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP)
    (hτP1 : τP ≤ 1)
    (hτPgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + s ≤ 1 / 4)
    (hleftValue1 : leftConsistencyValue ≤ 1)
    (hrightValue1 : rightConsistencyValue ≤ 1)
    (hprojection : projectionValue ≤ τP + (1 - τP) * compatibleMass)
    (hcompatible : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
      compatibleMass ≤
        projectionLeftMissMass (G := G) (r := r) decoded labU +
          projectionRightMissMass (G := G) (r := r) decoded labV + χ + s)
    (hmisses :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        projectionLeftMissMass (G := G) (r := r) decoded labU ≤
          K * (1 - leftConsistencyValue) ∧
        projectionRightMissMass (G := G) (r := r) decoded labV ≤
          K * (1 - rightConsistencyValue)) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue ≤
      1 - 3 * wP / 16 := by
  have hVP_bound :
      projectionValue ≤
        τP + (1 - τP) *
          (K * (1 - leftConsistencyValue) +
            K * (1 - rightConsistencyValue) + χ + s) :=
    projectionValue_le_tau_add_consistencyDeficits_auxiliaryAtlas
      (G := G) (r := r) decoded hτP1 hprojection hcompatible hmisses
  exact mixedValue_le_constantGap_of_projectionTradeoff_chosenWeights
    (K := K) (τ := τP) (χ := χ) (s := s) (γ := γ)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue)
    (VP := projectionValue)
    hK0 hτP0 hτP1 hτPgap hγ hχs hleftValue1 hrightValue1 hVP_bound

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
