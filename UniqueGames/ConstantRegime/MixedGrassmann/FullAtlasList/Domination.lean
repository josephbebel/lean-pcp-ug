import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Cover

/-!
# Projection non-cover domination for auxiliary full-atlas lists

The full-atlas list-cover theorem controls uniform non-cover mass over every endpoint atlas.
Projection composition needs non-cover mass under the quotient-edge sampler.  This file proves the
finite domination estimates that transfer those endpoint atlas bounds to projection edges.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasListDomination :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasListDomination : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Uniform full-left-atlas non-cover mass at one left vertex. -/
def leftAtlasLocalListNoncoverMass
    (lists : AuxiliaryPatchListDecoded G r)
    (LU : G.U → Finset (AffineLabelSpace 2 G.a)) (u : G.U) : ℝ :=
  fullAtlasListNoncoverMass
    (leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists u)
    (LU u)

/-- Projection-left non-cover mass conditioned on one left vertex. -/
def projectionLeftLocalListNoncoverMass
    (lists : AuxiliaryPatchListDecoded G r)
    (LU : G.U → Finset (AffineLabelSpace 2 G.a)) (u : G.U) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
      uniformObservationWeight edge)
    (fun edge =>
      ¬ fullAtlasGlobalListCoversPatch
        (leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists u)
        (LU u)
        (projectionLeftPatch (G := G) (r := r) edge.1))

/-- The fixed-vertex local non-cover mass is the local fiber form of projection-left non-cover. -/
theorem projectionLeftLocalListNoncoverMass_eq_edgePredicate
    (lists : AuxiliaryPatchListDecoded G r)
    (LU : G.U → Finset (AffineLabelSpace 2 G.a)) (u : G.U) :
    projectionLeftLocalListNoncoverMass (G := G) (r := r) lists LU u =
      CompatibleEdgeMass.weightedMass
        (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
          uniformObservationWeight edge)
        (fun edge =>
          listLeftNoncover
            (auxiliaryProjectionLeftList (G := G) (r := r) lists) LU edge.1) := by
  classical
  unfold projectionLeftLocalListNoncoverMass
  exact CompatibleEdgeMass.weightedMass_congr
    (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
      uniformObservationWeight edge)
    (fun edge => by
      rcases edge with ⟨edge, hedge⟩
      cases hedge
      simp [listLeftNoncover, listLeftCover, auxiliaryProjectionLeftList,
        leftAuxiliaryFullAtlasListDecoded, fullAtlasGlobalListCoversPatch, projectionLeftPatch])

/--
The projection-left patch distribution over one left vertex is dominated by the uniform full-left
atlas with constant `|QuotientPatch 2 G.a r|`.
-/
theorem projectionLeftLocalListNoncover_le_card_mul_leftAtlasLocalListNoncover
    [Nonempty (QuotientPatch 2 G.a r)]
    (lists : AuxiliaryPatchListDecoded G r)
    (LU : G.U → Finset (AffineLabelSpace 2 G.a)) (u : G.U) :
    projectionLeftLocalListNoncoverMass (G := G) (r := r) lists LU u
      ≤
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
      leftAtlasLocalListNoncoverMass (G := G) (r := r) lists LU u := by
  classical
  let toLeftPatch :
      {edge : AffineProjectionQuotientEdge G r // edge.u = u} →
        QuotientPatch 2 G.a r :=
    fun edge => projectionLeftPatch (G := G) (r := r) edge.1
  let bad : QuotientPatch 2 G.a r → Prop :=
    fun patch =>
      ¬ fullAtlasGlobalListCoversPatch
        (leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists u)
        (LU u) patch
  have hdom :=
    AuxiliaryFiniteDomination.uniform_preimage_weightedMass_le_card_mul_uniform_weightedMass
      toLeftPatch bad
  simpa [projectionLeftLocalListNoncoverMass, leftAtlasLocalListNoncoverMass,
    fullAtlasListNoncoverMass, toLeftPatch, bad, listLeftNoncover, listLeftCover,
    auxiliaryProjectionLeftList, leftAuxiliaryFullAtlasListDecoded, fullAtlasGlobalListCoversPatch,
    projectionLeftPatch] using hdom

/-- Uniform quotient-edge mass decomposes into the uniform left-vertex marginal and local fibers. -/
theorem uniformEdgeWeight_weightedMass_eq_leftVertexWeightedLocalMass
    (pred : AffineProjectionQuotientEdge G r → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r)) pred =
      CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          CompatibleEdgeMass.weightedMass
            (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
              uniformObservationWeight edge)
            (fun edge => pred edge.1)) := by
  classical
  let fiberData := Fin D × QuotientPatch 2 G.b r
  let indicator : G.U → fiberData → ℝ :=
    fun u data =>
      if pred (⟨u, data.1, data.2⟩ : AffineProjectionQuotientEdge G r) then
        (1 : ℝ)
      else
        0
  have hlocal :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            CompatibleEdgeMass.weightedMass
              (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
                uniformObservationWeight edge)
              (fun edge => pred edge.1))
        =
      Probability.avg (fun u : G.U => Probability.avg (fun data : fiberData => indicator u data)) := by
    rw [CompatibleEdgeMass.weightedValue_uniformObservationWeight_eq_avg]
    apply avg_congr
    intro u
    rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
    exact avg_equiv (leftVertexFiberEquiv (G := G) (r := r) u)
      (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
        if pred edge.1 then (1 : ℝ) else 0)
      (fun data : fiberData => indicator u data)
      (fun edge => by
        rcases edge with ⟨edge, hedge⟩
        subst hedge
        rfl)
  calc
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r)) pred
        =
      Probability.avg (fun edge : AffineProjectionQuotientEdge G r =>
        if pred edge then (1 : ℝ) else 0) := by
          exact uniformEdgeWeight_weightedMass_eq_avg (G := G) (r := r) pred
    _ =
      Probability.avg (fun data : G.U × fiberData => indicator data.1 data.2) := by
          exact avg_equiv (leftUniformEdgeEquiv (G := G) (r := r))
            (fun edge : AffineProjectionQuotientEdge G r =>
              if pred edge then (1 : ℝ) else 0)
            (fun data : G.U × fiberData => indicator data.1 data.2)
            (fun edge => by
              cases edge
              rfl)
    _ =
      Probability.avg (fun u : G.U => Probability.avg (fun data : fiberData => indicator u data)) := by
          exact vertexMiss_avg_prod_eq_avg_avg indicator
    _ =
      CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          CompatibleEdgeMass.weightedMass
            (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
              uniformObservationWeight edge)
            (fun edge => pred edge.1)) := hlocal.symm

/-- Uniform full-left-atlas non-cover mass averaged over left vertices. -/
def leftAtlasListNoncoverMass
    (lists : AuxiliaryPatchListDecoded G r)
    (LU : G.U → Finset (AffineLabelSpace 2 G.a)) : ℝ :=
  CompatibleEdgeMass.weightedValue
    (fun u : G.U => uniformObservationWeight u)
    (fun u => leftAtlasLocalListNoncoverMass (G := G) (r := r) lists LU u)

/--
Projection-left list non-cover is dominated by auxiliary full-left-atlas non-cover with the finite
quotient-patch cardinality constant.
-/
theorem projectionLeftListNoncover_le_card_mul_leftAtlasListNoncover
    [Nonempty (QuotientPatch 2 G.a r)]
    (lists : AuxiliaryPatchListDecoded G r)
    (LU : G.U → Finset (AffineLabelSpace 2 G.a)) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listLeftNoncover (auxiliaryProjectionLeftList (G := G) (r := r) lists) LU)
      ≤
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
      leftAtlasListNoncoverMass (G := G) (r := r) lists LU := by
  classical
  rw [uniformEdgeWeight_weightedMass_eq_leftVertexWeightedLocalMass]
  have hlocal :
      ∀ u : G.U,
        CompatibleEdgeMass.weightedMass
            (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
              uniformObservationWeight edge)
            (fun edge =>
              listLeftNoncover
                (auxiliaryProjectionLeftList (G := G) (r := r) lists) LU edge.1)
          =
        projectionLeftLocalListNoncoverMass (G := G) (r := r) lists LU u := by
    intro u
    rw [projectionLeftLocalListNoncoverMass_eq_edgePredicate]
  unfold leftAtlasListNoncoverMass CompatibleEdgeMass.weightedValue
  calc
    (∑ u : G.U,
        (uniformObservationWeight u : ℝ) *
          CompatibleEdgeMass.weightedMass
            (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
              uniformObservationWeight edge)
            (fun edge =>
              listLeftNoncover
                (auxiliaryProjectionLeftList (G := G) (r := r) lists) LU edge.1))
        =
      ∑ u : G.U,
        (uniformObservationWeight u : ℝ) *
          projectionLeftLocalListNoncoverMass (G := G) (r := r) lists LU u := by
          apply Finset.sum_congr rfl
          intro u _
          rw [hlocal u]
    _ ≤
      ∑ u : G.U,
        (uniformObservationWeight u : ℝ) *
          ((Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
            leftAtlasLocalListNoncoverMass (G := G) (r := r) lists LU u) := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_left
            (projectionLeftLocalListNoncover_le_card_mul_leftAtlasLocalListNoncover
              (G := G) (r := r) lists LU u)
            (NNReal.coe_nonneg _)
    _ =
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
        ∑ u : G.U,
          (uniformObservationWeight u : ℝ) *
            leftAtlasLocalListNoncoverMass (G := G) (r := r) lists LU u := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring

/-- Uniform full-right-atlas non-cover mass at one right vertex. -/
def rightAtlasLocalListNoncoverMass
    (lists : AuxiliaryPatchListDecoded G r)
    (LV : G.V → Finset (AffineLabelSpace 2 G.b)) (v : G.V) : ℝ :=
  fullAtlasListNoncoverMass
    (rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists v)
    (LV v)

/-- Auxiliary right-atlas non-cover mass with the projection-induced right-vertex marginal. -/
def rightAtlasListNoncoverMass
    (lists : AuxiliaryPatchListDecoded G r)
    (LV : G.V → Finset (AffineLabelSpace 2 G.b)) : ℝ :=
  ∑ v : G.V,
    (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
      rightAtlasLocalListNoncoverMass (G := G) (r := r) lists LV v

/-- Conditioned on a fixed right vertex, projection-right list non-cover is uniform atlas mass. -/
theorem projectionRightLocalListNoncover_eq_rightAtlasLocalListNoncover
    [Nonempty (QuotientPatch 2 G.b r)]
    (lists : AuxiliaryPatchListDecoded G r)
    (LV : G.V → Finset (AffineLabelSpace 2 G.b)) (v : G.V)
    [Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}] :
    CompatibleEdgeMass.weightedMass
        (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
          uniformObservationWeight edge)
        (fun edge =>
          listRightNoncover
            (auxiliaryProjectionRightList (G := G) (r := r) lists) LV edge.1)
      =
    rightAtlasLocalListNoncoverMass (G := G) (r := r) lists LV v := by
  classical
  unfold rightAtlasLocalListNoncoverMass fullAtlasListNoncoverMass
  rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg,
    CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
  let localIndicator :
      {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v} × QuotientPatch 2 G.b r →
        ℝ :=
    fun data =>
      if ¬ fullAtlasGlobalListCoversPatch
          (rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists v)
          (LV v) data.2 then
        (1 : ℝ)
      else
        0
  have hfiber :
      Probability.avg
          (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
            if listRightNoncover
                (auxiliaryProjectionRightList (G := G) (r := r) lists) LV edge.1 then
              (1 : ℝ)
            else
              0)
        =
      Probability.avg localIndicator := by
    exact avg_equiv
      (rightVertexFiberEquiv (G := G) (r := r) v)
      (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
        if listRightNoncover
            (auxiliaryProjectionRightList (G := G) (r := r) lists) LV edge.1 then
          (1 : ℝ)
        else
          0)
      localIndicator
      (fun edge => by
        rcases edge with ⟨⟨u, k, patch⟩, hv⟩
        cases hv
        simp [localIndicator, rightVertexFiberEquiv, listRightNoncover, listRightCover,
          auxiliaryProjectionRightList, rightAuxiliaryFullAtlasListDecoded,
          fullAtlasGlobalListCoversPatch, AffineProjectionQuotientEdge.rightPatch,
          projectionRightPatch])
  calc
    Probability.avg
        (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
          if listRightNoncover
              (auxiliaryProjectionRightList (G := G) (r := r) lists) LV edge.1 then
            (1 : ℝ)
          else
            0)
        =
      Probability.avg localIndicator := hfiber
    _ =
      Probability.avg
        (fun patch : QuotientPatch 2 G.b r =>
          if ¬ fullAtlasGlobalListCoversPatch
              (rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists v)
              (LV v) patch then
            (1 : ℝ)
          else
            0) := by
          exact auxiliary_avg_prod_ignore_left
            (fun patch : QuotientPatch 2 G.b r =>
              if ¬ fullAtlasGlobalListCoversPatch
                  (rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) lists v)
                  (LV v) patch then
                (1 : ℝ)
              else
                0)

/--
Projection-right list non-cover equals auxiliary full-right-atlas non-cover when the right atlas
uses the projection-induced right-vertex marginal.
-/
theorem projectionRightListNoncover_eq_rightAtlasListNoncover
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    (lists : AuxiliaryPatchListDecoded G r)
    (LV : G.V → Finset (AffineLabelSpace 2 G.b)) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listRightNoncover (auxiliaryProjectionRightList (G := G) (r := r) lists) LV)
      =
    rightAtlasListNoncoverMass (G := G) (r := r) lists LV := by
  classical
  unfold rightAtlasListNoncoverMass
  rw [uniformEdgeWeight_weightedMass_eq_rightVertexWeightedLocalMass]
  apply Finset.sum_congr rfl
  intro v _
  rw [projectionRightLocalListNoncover_eq_rightAtlasLocalListNoncover
    (G := G) (r := r) lists LV v]

/--
Vertexwise full-left-atlas cover bounds imply the corresponding projection-left non-cover bound,
with the finite domination constant for the left pullback patch distribution.
-/
theorem projectionLeftListNoncover_le_card_mul_vertexCoverError
    [Nonempty (QuotientPatch 2 G.a r)]
    {T : FullAtlasListRobustCoverTheorem}
    {M : ℕ} {lists : AuxiliaryPatchListDecoded G r}
    {inputs : AuxiliaryFullAtlasPerVertexListInputs G r M lists}
    {η : ℝ}
    (output : AuxiliaryFullAtlasPerVertexListCoverOutput (G := G) (r := r) T inputs η) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listLeftNoncover
          (auxiliaryProjectionLeftList (G := G) (r := r) lists) output.LU)
      ≤
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
      CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          η + T.params.error G.a r M (inputs.leftInput u).ξ (inputs.leftInput u).ζ) := by
  classical
  have hproj :=
    projectionLeftListNoncover_le_card_mul_leftAtlasListNoncover
      (G := G) (r := r) lists output.LU
  have hatlas :
      leftAtlasListNoncoverMass (G := G) (r := r) lists output.LU ≤
        CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            η + T.params.error G.a r M (inputs.leftInput u).ξ (inputs.leftInput u).ζ) := by
    unfold leftAtlasListNoncoverMass CompatibleEdgeMass.weightedValue
    apply Finset.sum_le_sum
    intro u _
    exact mul_le_mul_of_nonneg_left (output.leftNoncover u) (NNReal.coe_nonneg _)
  exact le_trans hproj (mul_le_mul_of_nonneg_left hatlas (Nat.cast_nonneg _))

/--
Vertexwise full-right-atlas cover bounds imply the projection-right non-cover bound for the
projection-induced right-vertex marginal.
-/
theorem projectionRightListNoncover_le_vertexCoverError
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {T : FullAtlasListRobustCoverTheorem}
    {M : ℕ} {lists : AuxiliaryPatchListDecoded G r}
    {inputs : AuxiliaryFullAtlasPerVertexListInputs G r M lists}
    {η : ℝ}
    (output : AuxiliaryFullAtlasPerVertexListCoverOutput (G := G) (r := r) T inputs η) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listRightNoncover
          (auxiliaryProjectionRightList (G := G) (r := r) lists) output.LV)
      ≤
    ∑ v : G.V,
      (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
        (η + T.params.error G.b r M (inputs.rightInput v).ξ (inputs.rightInput v).ζ) := by
  classical
  rw [projectionRightListNoncover_eq_rightAtlasListNoncover]
  unfold rightAtlasListNoncoverMass
  apply Finset.sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left (output.rightNoncover v) (NNReal.coe_nonneg _)

/--
Assemble a slack-aware auxiliary list-cover selection from per-vertex full-atlas cover outputs.

The left and right cover decoders may use different cover parameters.  The caller supplies the
resulting projected non-cover budgets `σL` and `σR`, including the left domination factor.
-/
def auxiliaryFullAtlasListCoverSelectionWithSlack_of_perVertexCoverOutput
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    {T : FullAtlasListRobustCoverTheorem}
    {M NU NV : ℕ} {ηL ηR σL σR : ℝ}
    {inputs : AuxiliaryFullAtlasPerVertexListInputs G r M input.lists}
    (leftCover :
      AuxiliaryFullAtlasPerVertexListCoverOutput (G := G) (r := r) T inputs ηL)
    (rightCover :
      AuxiliaryFullAtlasPerVertexListCoverOutput (G := G) (r := r) T inputs ηR)
    (hNU : T.params.globalListSize r M ηL ≤ NU)
    (hNV : T.params.globalListSize r M ηR ≤ NV)
    (hprojection :
      input.projection.mass ≤
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (auxiliaryProjectionLeftList (G := G) (r := r) input.lists)
            (auxiliaryProjectionRightList (G := G) (r := r) input.lists)))
    (hleftBudget :
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
          CompatibleEdgeMass.weightedValue
            (fun u : G.U => uniformObservationWeight u)
            (fun u =>
              ηL + T.params.error G.a r M (inputs.leftInput u).ξ (inputs.leftInput u).ζ)
        ≤ σL + K * (1 - leftConsistencyValue ℓ))
    (hrightBudget :
      (∑ v : G.V,
        (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
          (ηR + T.params.error G.b r M (inputs.rightInput v).ξ (inputs.rightInput v).ζ))
        ≤ σR + K * (1 - rightConsistencyValue ℓ)) :
    AuxiliaryFullAtlasListCoverSelectionWithSlack (G := G) (r := r)
      input NU NV σL σR where
  LU := leftCover.LU
  LV := rightCover.LV
  leftCard_le := fun u => le_trans (leftCover.leftCard_le u) hNU
  rightCard_le := fun v => le_trans (rightCover.rightCard_le v) hNV
  projectionListMass_le_compatible := hprojection
  leftNoncover := by
    exact le_trans
      (projectionLeftListNoncover_le_card_mul_vertexCoverError
        (G := G) (r := r) leftCover)
      hleftBudget
  rightNoncover := by
    exact le_trans
      (projectionRightListNoncover_le_vertexCoverError
        (G := G) (r := r) rightCover)
      hrightBudget

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
