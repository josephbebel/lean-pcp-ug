import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Selection
import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.ListF2
import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListSlackF2
import UniqueGames.ConstantRegime.CompressedQary.ListCover.Mass

/-!
# Auxiliary full-atlas list-cover bridge

This file names the exact output that a list-valued full-atlas robust theorem must provide for
the mixed-Grassmann final route: bounded global label lists at each outer vertex, projection
list-compatible mass, and endpoint non-cover bounds.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasListCover :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasListCover : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- The left endpoint candidate list read from auxiliary full-atlas patch lists. -/
def auxiliaryProjectionLeftList
    (lists : AuxiliaryPatchListDecoded G r)
    (e : AffineProjectionQuotientEdge G r) :
    Finset (SmallLabelSpace 2 r) :=
  lists
    (auxiliaryLeftPatchVertex (G := G) (r := r) (u := e.u)
      (projectionLeftPatch (G := G) (r := r) e))

/-- The right endpoint candidate list read from auxiliary full-atlas patch lists. -/
def auxiliaryProjectionRightList
    (lists : AuxiliaryPatchListDecoded G r)
    (e : AffineProjectionQuotientEdge G r) :
    Finset (SmallLabelSpace 2 r) :=
  lists
    (auxiliaryRightPatchVertex (G := G) (r := r) (v := G.edgeVertex e.u e.k)
      (projectionRightPatch (G := G) (r := r) e))

/-- Endpoint global label lists with independent left/right size budgets. -/
structure AuxiliaryFullAtlasGlobalListPair
    (G : AffineProjectionOuter 2 D) (NU NV : ℕ) where
  LU : G.U → FullAtlasGlobalList G.a
  LV : G.V → FullAtlasGlobalList G.b
  leftCard_le : ∀ u, (LU u).card ≤ NU
  rightCard_le : ∀ v, (LV v).card ≤ NV

/--
List-cover selection output for one auxiliary full-atlas list-decoded input.

This is the honest replacement for `FullAtlasListToSingletonSelection`: it never chooses one local
candidate per patch.  Instead it supplies bounded global label lists whose projection non-cover
masses are already controlled by the left and right consistency deficits.
-/
structure AuxiliaryFullAtlasListCoverSelection
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (NU NV : ℕ) extends AuxiliaryFullAtlasGlobalListPair G NU NV where
  projectionListMass_le_compatible :
    input.projection.mass ≤
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible
          (auxiliaryProjectionLeftList (G := G) (r := r) input.lists)
          (auxiliaryProjectionRightList (G := G) (r := r) input.lists))
  leftNoncover :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listLeftNoncover
          (auxiliaryProjectionLeftList (G := G) (r := r) input.lists) LU)
      ≤ K * (1 - leftConsistencyValue ℓ)
  rightNoncover :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listRightNoncover
          (auxiliaryProjectionRightList (G := G) (r := r) input.lists) LV)
      ≤ K * (1 - rightConsistencyValue ℓ)

/--
Slack-aware list-cover selection output for one auxiliary full-atlas list-decoded input.

This is the output shape produced by a cover theorem with residual cover error.  The final
projection budget charges `σL + σR` explicitly.
-/
structure AuxiliaryFullAtlasListCoverSelectionWithSlack
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (NU NV : ℕ) (σL σR : ℝ) extends AuxiliaryFullAtlasGlobalListPair G NU NV where
  projectionListMass_le_compatible :
    input.projection.mass ≤
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible
          (auxiliaryProjectionLeftList (G := G) (r := r) input.lists)
          (auxiliaryProjectionRightList (G := G) (r := r) input.lists))
  leftNoncover :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listLeftNoncover
          (auxiliaryProjectionLeftList (G := G) (r := r) input.lists) LU)
      ≤ σL + K * (1 - leftConsistencyValue ℓ)
  rightNoncover :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listRightNoncover
          (auxiliaryProjectionRightList (G := G) (r := r) input.lists) LV)
      ≤ σR + K * (1 - rightConsistencyValue ℓ)

/--
Per-vertex cover-style full-atlas inputs for the auxiliary list route.

The full-atlas list-cover theorem is applied independently at each outer vertex, so this contract
keeps the per-vertex candidate lists and cover-style agreement deficits explicit.
-/
structure AuxiliaryFullAtlasPerVertexListInputs
    (G : AffineProjectionOuter 2 D) (r M : ℕ)
    (lists : AuxiliaryPatchListDecoded G r) where
  leftInput :
    G.U → FullAtlasListCoverAgreementInput G.a r M
  rightInput :
    G.V → FullAtlasListCoverAgreementInput G.b r M
  leftInput_lists :
    ∀ u, (leftInput u).candidates.lists =
      leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists u
  rightInput_lists :
    ∀ v, (rightInput v).candidates.lists =
      rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists v

/-- Vertexwise output of a full-atlas list-cover theorem on auxiliary endpoint lists. -/
structure AuxiliaryFullAtlasPerVertexListCoverOutput
    (T : FullAtlasListRobustCoverTheorem)
    {M : ℕ} {lists : AuxiliaryPatchListDecoded G r}
    (inputs : AuxiliaryFullAtlasPerVertexListInputs G r M lists)
    (η : ℝ) extends
      AuxiliaryFullAtlasGlobalListPair
        G (T.params.globalListSize r M η) (T.params.globalListSize r M η) where
  leftNoncover :
    ∀ u,
      fullAtlasListNoncoverMass
          (leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists u)
          (LU u)
        ≤ η + T.params.error G.a r M (inputs.leftInput u).ξ (inputs.leftInput u).ζ
  rightNoncover :
    ∀ v,
      fullAtlasListNoncoverMass
          (rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists v)
          (LV v)
        ≤ η + T.params.error G.b r M (inputs.rightInput v).ξ (inputs.rightInput v).ζ

/-- Apply a full-atlas list-cover theorem independently at each auxiliary endpoint vertex. -/
def auxiliaryFullAtlasPerVertexListCoverOutput_of_coverTheorem
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    (T : FullAtlasListRobustCoverTheorem)
    {M : ℕ} {lists : AuxiliaryPatchListDecoded G r}
    (hr2 : 2 ≤ r)
    (hleftDim : r ≤ G.a)
    (hrightDim : r ≤ G.b)
    (inputs : AuxiliaryFullAtlasPerVertexListInputs G r M lists)
    {η : ℝ} (hη : 0 < η) :
    AuxiliaryFullAtlasPerVertexListCoverOutput (G := G) (r := r) T inputs η := by
  classical
  have hleft :
      ∀ u : G.U,
        ∃ Λ : Finset (AffineLabelSpace 2 G.a),
          Λ.card ≤ T.params.globalListSize r M η ∧
          fullAtlasListNoncoverMass (inputs.leftInput u).candidates.lists Λ ≤
            η + T.params.error G.a r M (inputs.leftInput u).ξ (inputs.leftInput u).ζ := by
    intro u
    exact T.decode_noncover hr2 hleftDim (inputs.leftInput u) hη
  choose LU hLU using hleft
  have hright :
      ∀ v : G.V,
        ∃ Λ : Finset (AffineLabelSpace 2 G.b),
          Λ.card ≤ T.params.globalListSize r M η ∧
          fullAtlasListNoncoverMass (inputs.rightInput v).candidates.lists Λ ≤
            η + T.params.error G.b r M (inputs.rightInput v).ξ (inputs.rightInput v).ζ := by
    intro v
    exact T.decode_noncover hr2 hrightDim (inputs.rightInput v) hη
  choose LV hLV using hright
  refine
    { LU := LU
      LV := LV
      leftCard_le := fun u => (hLU u).1
      rightCard_le := fun v => (hLV v).1
      leftNoncover := ?_
      rightNoncover := ?_ }
  · intro u
    rw [← inputs.leftInput_lists u]
    exact (hLU u).2
  · intro v
    rw [← inputs.rightInput_lists v]
    exact (hLV v).2

/--
Convert auxiliary full-atlas list-cover output into the generic list-projection decoded output
consumed by the final mixed-Grassmann route.
-/
def listProjectionDecodedOutput_of_auxiliaryFullAtlasListCoverSelection
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling} {NU NV : ℕ}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (cover : AuxiliaryFullAtlasListCoverSelection (G := G) (r := r) input NU NV) :
    MixedGrassmannUG.ListProjectionDecodedOutput
      (D := D) (r := r)
      G
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue)
      NU NV τP K ℓ := by
  refine
    { leftValue := auxiliaryProjectionLeftList (G := G) (r := r) input.lists
      rightValue := auxiliaryProjectionRightList (G := G) (r := r) input.lists
      LU := cover.LU
      LV := cover.LV
      leftCard_le := cover.leftCard_le
      rightCard_le := cover.rightCard_le
      projection := ?_
      leftNoncover := cover.leftNoncover
      rightNoncover := cover.rightNoncover }
  have hcoef : 0 ≤ 1 - τP := by
    linarith [input.projection.tau_lt_one]
  have hmul :
      (1 - τP) * input.projection.mass ≤
        (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible
              (auxiliaryProjectionLeftList (G := G) (r := r) input.lists)
              (auxiliaryProjectionRightList (G := G) (r := r) input.lists)) :=
    mul_le_mul_of_nonneg_left cover.projectionListMass_le_compatible hcoef
  change
    projectionValue ℓ ≤
      τP + (1 - τP) *
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (auxiliaryProjectionLeftList (G := G) (r := r) input.lists)
            (auxiliaryProjectionRightList (G := G) (r := r) input.lists))
  linarith [input.projection.value_le, hmul]

/--
Convert slack-aware auxiliary list-cover output into the generic slack-aware list-projection
decoded output consumed by the final mixed-Grassmann route.
-/
def listProjectionDecodedOutputWithSlack_of_auxiliaryFullAtlasListCoverSelection
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling} {NU NV : ℕ} {σL σR : ℝ}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (cover :
      AuxiliaryFullAtlasListCoverSelectionWithSlack (G := G) (r := r) input NU NV σL σR) :
    MixedGrassmannUG.ListProjectionDecodedOutputWithSlack
      (D := D) (r := r)
      G
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue)
      NU NV τP K σL σR ℓ := by
  refine
    { leftValue := auxiliaryProjectionLeftList (G := G) (r := r) input.lists
      rightValue := auxiliaryProjectionRightList (G := G) (r := r) input.lists
      LU := cover.LU
      LV := cover.LV
      leftCard_le := cover.leftCard_le
      rightCard_le := cover.rightCard_le
      projection := ?_
      leftNoncover := cover.leftNoncover
      rightNoncover := cover.rightNoncover }
  have hcoef : 0 ≤ 1 - τP := by
    linarith [input.projection.tau_lt_one]
  have hmul :
      (1 - τP) * input.projection.mass ≤
        (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible
              (auxiliaryProjectionLeftList (G := G) (r := r) input.lists)
              (auxiliaryProjectionRightList (G := G) (r := r) input.lists)) :=
    mul_le_mul_of_nonneg_left cover.projectionListMass_le_compatible hcoef
  change
    projectionValue ℓ ≤
      τP + (1 - τP) *
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (auxiliaryProjectionLeftList (G := G) (r := r) input.lists)
            (auxiliaryProjectionRightList (G := G) (r := r) input.lists))
  linarith [input.projection.value_le, hmul]

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
