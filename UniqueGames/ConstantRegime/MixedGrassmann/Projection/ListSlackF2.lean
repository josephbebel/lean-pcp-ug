import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListBinaryF2
import UniqueGames.ConstantRegime.CompressedQary.ListCover.Defs

/-!
# List-valued projection stitching with endpoint cover slack

The full-atlas list-cover theorem produces endpoint non-cover bounds with an additive cover slack.
This file extends the list-valued projection endpoint so that the final scalar budget includes
that slack explicitly:

`σL + σR + binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

universe u v

/-- Default endpoint cover slack used by the list-cover route. -/
def fullAtlasListCoverDefaultEta : ℝ :=
  1 / 64

/-- Default global-list size obtained from the full-atlas list-cover parameter choice. -/
def fullAtlasListCoverDefaultGlobalListSize (r M : ℕ) : ℕ :=
  AffineProjectionQuotientEdge.fullAtlasListCoverGlobalListSize
    r M fullAtlasListCoverDefaultEta

/-- Collision budget closure for the list size produced by a full-atlas cover theorem. -/
theorem fullAtlasListCoverGlobalListSize_collisionBudget_le_sixteenth_of_pow_ge
    {r M : ℕ} {η : ℝ}
    (hpow :
      32 *
          (AffineProjectionQuotientEdge.fullAtlasListCoverGlobalListSize r M η : ℝ) *
          (AffineProjectionQuotientEdge.fullAtlasListCoverGlobalListSize r M η : ℝ) ≤
        (2 : ℝ) ^ r) :
    binaryQuotientListCollisionBudgetF2 r
        (AffineProjectionQuotientEdge.fullAtlasListCoverGlobalListSize r M η)
        (AffineProjectionQuotientEdge.fullAtlasListCoverGlobalListSize r M η) ≤
      1 / 16 :=
  binaryQuotientListCollisionBudgetF2_le_sixteenth_of_pow_ge hpow

/-- Collision budget closure for the default symmetric full-atlas list-cover size. -/
theorem fullAtlasListCoverDefaultGlobalListSize_collisionBudget_le_sixteenth_of_pow_ge
    {r M : ℕ}
    (hpow :
      32 *
          (fullAtlasListCoverDefaultGlobalListSize r M : ℝ) *
          (fullAtlasListCoverDefaultGlobalListSize r M : ℝ) ≤
        (2 : ℝ) ^ r) :
    binaryQuotientListCollisionBudgetF2 r
        (fullAtlasListCoverDefaultGlobalListSize r M)
        (fullAtlasListCoverDefaultGlobalListSize r M) ≤
      1 / 16 :=
  binaryQuotientListCollisionBudgetF2_le_sixteenth_of_pow_ge hpow

/--
Concrete slack budget for the symmetric cover route: two endpoint cover errors
of `1/64`, plus collision budget at most `1/16`, plus outer list soundness at
most `1/16`, fit under `1/4`.
-/
theorem fullAtlasListCover_defaultEta_budget
    {r NU NV : ℕ} {sList : ℝ}
    (hcollision :
      binaryQuotientListCollisionBudgetF2 r NU NV ≤ 1 / 16)
    (houter : sList ≤ 1 / 16) :
    2 * fullAtlasListCoverDefaultEta +
        binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4 := by
  unfold fullAtlasListCoverDefaultEta
  nlinarith

/--
Default symmetric slack budget closed from a concrete quotient-rank dominance condition.

This is the parameter form expected after `fullAtlasListZeroDeficitApproxCover_F2`: choose `r`
so that the binary quotient collision kernel beats the square of the resulting global-list size.
-/
theorem fullAtlasListCover_defaultEta_budget_of_pow_ge
    {r M : ℕ} {sList : ℝ}
    (hpow :
      32 *
          (fullAtlasListCoverDefaultGlobalListSize r M : ℝ) *
          (fullAtlasListCoverDefaultGlobalListSize r M : ℝ) ≤
        (2 : ℝ) ^ r)
    (houter : sList ≤ 1 / 16) :
    2 * fullAtlasListCoverDefaultEta +
        binaryQuotientListCollisionBudgetF2 r
          (fullAtlasListCoverDefaultGlobalListSize r M)
          (fullAtlasListCoverDefaultGlobalListSize r M) +
        sList ≤ 1 / 4 :=
  fullAtlasListCover_defaultEta_budget
    (fullAtlasListCoverDefaultGlobalListSize_collisionBudget_le_sixteenth_of_pow_ge hpow)
    houter

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}

/-- Projection value bound from list-valued endpoint cover with additive non-cover slack. -/
theorem projectionValue_le_tau_add_consistencyDeficits_list_withSlack
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ sList σL σR τP K projectionValue leftConsistencyValue rightConsistencyValue : ℝ}
    (leftValue rightValue :
      AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (hτP1 : τP ≤ 1)
    (hprojection :
      projectionValue ≤
        τP + (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible leftValue rightValue))
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r) LU LV) ≤ χ)
    (houterSound : G.listValue LU LV ≤ sList)
    (hmissL :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listLeftNoncover leftValue LU)
        ≤ σL + K * (1 - leftConsistencyValue))
    (hmissR :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listRightNoncover rightValue LV)
        ≤ σR + K * (1 - rightConsistencyValue)) :
    projectionValue ≤
      τP + (1 - τP) *
        (K * (1 - leftConsistencyValue) +
          K * (1 - rightConsistencyValue) + (σL + σR + χ) + sList) := by
  let w := uniformEdgeWeight (G := G) (r := r)
  let Compatible := listProjectionCompatible leftValue rightValue
  let LeftMiss := listLeftNoncover leftValue LU
  let RightMiss := listRightNoncover rightValue LV
  have hcompatible_raw :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        CompatibleEdgeMass.weightedMass w LeftMiss +
          CompatibleEdgeMass.weightedMass w RightMiss + χ + sList := by
    exact projectionCompatibleMass_le_noncover_add_collision_add_outerListValue_list
      (G := G) (r := r) leftValue rightValue LU LV hcollision houterSound
  have hcompatible :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        K * (1 - leftConsistencyValue) +
          K * (1 - rightConsistencyValue) + (σL + σR + χ) + sList := by
    nlinarith
  have hcoef : 0 ≤ 1 - τP := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcompatible hcoef
  nlinarith

/-- Scalar chosen-weight endpoint for list-valued projection composition with cover slack. -/
theorem mixedValue_le_constantGap_of_listProjection_chosenWeights_withSlack
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ sList σL σR τP K γ leftConsistencyValue rightConsistencyValue projectionValue : ℝ}
    (leftValue rightValue :
      AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : σL + σR + χ + sList ≤ 1 / 4)
    (hleftOne : leftConsistencyValue ≤ 1)
    (hrightOne : rightConsistencyValue ≤ 1)
    (hprojection :
      projectionValue ≤
        τP + (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible leftValue rightValue))
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r) LU LV) ≤ χ)
    (houterSound : G.listValue LU LV ≤ sList)
    (hmissL :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listLeftNoncover leftValue LU)
        ≤ σL + K * (1 - leftConsistencyValue))
    (hmissR :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listRightNoncover rightValue LV)
        ≤ σR + K * (1 - rightConsistencyValue)) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue
      ≤ 1 - 3 * wP / 16 := by
  have hVP_bound :
      projectionValue ≤
        τP + (1 - τP) *
          (K * (1 - leftConsistencyValue) +
            K * (1 - rightConsistencyValue) + (σL + σR + χ) + sList) :=
    projectionValue_le_tau_add_consistencyDeficits_list_withSlack
      (G := G) (r := r) leftValue rightValue LU LV
      hτP1 hprojection hcollision houterSound hmissL hmissR
  exact mixedValue_le_constantGap_of_projectionTradeoff_chosenWeights
    (K := K) (τ := τP) (χ := σL + σR + χ) (s := sList) (γ := γ)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue) (VP := projectionValue)
    hK0 hτP0 hτP1 hτgap hγ hχs hleftOne hrightOne hVP_bound

end AffineProjectionQuotientEdge

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Object-level list projection theorem with additive endpoint non-cover slack.

The caller supplies bounded global outer lists through `hdecoded`; outer list soundness is used
directly.
-/
theorem value_le_constantGap_of_listProjection_chosenWeights_of_listSound_withSlack
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {NU NV : ℕ} {χ sList σL σR τP K γ : ℝ}
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : σL + σR + χ + sList ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterListSound : G.ListSound NU NV sList)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftValue rightValue :
          AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r),
        ∃ LU : G.U → Finset (AffineLabelSpace 2 G.a),
        ∃ LV : G.V → Finset (AffineLabelSpace 2 G.b),
          (∀ u, (LU u).card ≤ NU) ∧
          (∀ v, (LV v).card ≤ NV) ∧
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.listProjectionCompatible
                    leftValue rightValue)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listFalseCollision (G := G) (r := r) LU LV)
            ≤ χ
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listLeftNoncover leftValue LU)
            ≤ σL + K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
            ≤ σR + K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  intro ℓ
  rcases hdecoded ℓ with
    ⟨leftValue, rightValue, LU, LV, hLU, hLV, hprojection, hcollision, hmissL, hmissR⟩
  have houter : G.listValue LU LV ≤ sList :=
    houterListSound LU LV hLU hLV
  have hscalar :=
    AffineProjectionQuotientEdge.mixedValue_le_constantGap_of_listProjection_chosenWeights_withSlack
      (G := G) (r := r)
      leftValue rightValue LU LV hK0 hτP0 hτP1 hτgap hγ hχs
      (hleftOne ℓ) (hrightOne ℓ) hprojection hcollision houter hmissL hmissR
  simpa [MixedGrassmannUG.value, hwL, hwR, hwP] using hscalar

/--
Object-level list projection theorem with slack and the list false-collision bound derived from
the fixed-pair quotient-patch collision interface.
-/
theorem value_le_constantGap_of_listProjection_chosenWeights_of_pairCollision_listSound_withSlack
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {NU NV : ℕ} {χ sList σL σR τP K γ : ℝ}
    (hCollision : QuotientPatchPairCollisionBound 2 r χ)
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : σL + σR + (NU : ℝ) * (NV : ℝ) * χ + sList ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterListSound : G.ListSound NU NV sList)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftValue rightValue :
          AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r),
        ∃ LU : G.U → Finset (AffineLabelSpace 2 G.a),
        ∃ LV : G.V → Finset (AffineLabelSpace 2 G.b),
          (∀ u, (LU u).card ≤ NU) ∧
          (∀ v, (LV v).card ≤ NV) ∧
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.listProjectionCompatible
                    leftValue rightValue)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listLeftNoncover leftValue LU)
            ≤ σL + K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
            ≤ σR + K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  refine
    M.value_le_constantGap_of_listProjection_chosenWeights_of_listSound_withSlack
      (G := G) (r := r) (NU := NU) (NV := NV)
      (χ := (NU : ℝ) * (NV : ℝ) * χ) (sList := sList)
      (σL := σL) (σR := σR)
      hwP hwL hwR hK0 hτP0 hτP1 hτgap hγ hχs
      hleftOne hrightOne houterListSound ?_
  intro ℓ
  rcases hdecoded ℓ with
    ⟨leftValue, rightValue, LU, LV, hLU, hLV, hprojection, hmissL, hmissR⟩
  refine ⟨leftValue, rightValue, LU, LV, hLU, hLV, hprojection, ?_, hmissL, hmissR⟩
  exact AffineProjectionQuotientEdge.listFalseCollision_mass_le_card_mul_pairCollision
    (G := G) (r := r) hCollision LU LV hLU hLV

/--
Concrete F2 object-level constant-gap theorem for list projection composition with endpoint
cover slack.
-/
theorem value_le_constantGap_of_listProjection_binaryQuotientPatch_of_listSound_withSlack
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {NU NV : ℕ} {sList σL σR τP K γ : ℝ}
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : σL + σR + binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterListSound : G.ListSound NU NV sList)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftValue rightValue :
          AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r),
        ∃ LU : G.U → Finset (AffineLabelSpace 2 G.a),
        ∃ LV : G.V → Finset (AffineLabelSpace 2 G.b),
          (∀ u, (LU u).card ≤ NU) ∧
          (∀ v, (LV v).card ≤ NV) ∧
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.listProjectionCompatible
                    leftValue rightValue)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listLeftNoncover leftValue LU)
            ≤ σL + K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
            ≤ σR + K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  have hχs' :
      σL + σR + (NU : ℝ) * (NV : ℝ) * binaryQuotientCollisionBudgetF2 r + sList ≤
        1 / 4 := by
    simpa [binaryQuotientListCollisionBudgetF2] using hχs
  exact
    M.value_le_constantGap_of_listProjection_chosenWeights_of_pairCollision_listSound_withSlack
      (G := G) (r := r)
      (χ := binaryQuotientCollisionBudgetF2 r)
      (hCollision :=
        quotientPatchPairCollisionBound_of_kernelCollisionBound
          (quotientPatchKernelCollisionBoundF2 r))
      hwP hwL hwR hK0 hτP0 hτP1 hτgap hγ hχs'
      hleftOne hrightOne houterListSound hdecoded

/-- Bundled list-valued decoded output with additive endpoint non-cover slack. -/
structure ListProjectionDecodedOutputWithSlack
    {Labeling : Type*} {D r : ℕ}
    (G : AffineProjectionOuter.{u, v} 2 D)
    (M : MixedGrassmannUG Labeling)
    (NU NV : ℕ) (τP K σL σR : ℝ) (ℓ : Labeling) where
  leftValue :
    AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r)
  rightValue :
    AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r)
  LU : G.U → Finset (AffineLabelSpace 2 G.a)
  LV : G.V → Finset (AffineLabelSpace 2 G.b)
  leftCard_le : ∀ u, (LU u).card ≤ NU
  rightCard_le : ∀ v, (LV v).card ≤ NV
  projection :
    M.projectionValue ℓ ≤
      τP + (1 - τP) *
        CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.listProjectionCompatible leftValue rightValue)
  leftNoncover :
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.listLeftNoncover leftValue LU)
      ≤ σL + K * (1 - M.leftConsistencyValue ℓ)
  rightNoncover :
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
      ≤ σR + K * (1 - M.rightConsistencyValue ℓ)

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
