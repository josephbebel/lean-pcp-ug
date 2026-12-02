import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.SingletonF2
import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListBinaryF2

/-!
# Final mixed-Grassmann route from list-valued projection output

This is the list-valued analogue of the singleton decoded-split final route.  It consumes bounded
outer label lists and `G.ListSound` directly, using the concrete binary quotient-patch collision
bound with the expected `NU * NV` list-size loss.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v

namespace MixedGrassmannUG

/-- Bundled list-valued decoded output for one mixed-Grassmann labeling. -/
structure ListProjectionDecodedOutput
    {Labeling : Type*} {D r : ℕ}
    (G : AffineProjectionOuter.{u, v} 2 D)
    (M : MixedGrassmannUG Labeling)
    (NU NV : ℕ) (τP K : ℝ) (ℓ : Labeling) where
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
      ≤ K * (1 - M.leftConsistencyValue ℓ)
  rightNoncover :
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
      ≤ K * (1 - M.rightConsistencyValue ℓ)

end MixedGrassmannUG

/--
Native compressed-UG constant-gap output from list-valued projection decoding.

Compared with the singleton route, this endpoint assumes outer bounded-list soundness and a
decoded list output with endpoint non-cover masses.  The quotient-patch collision loss is the
concrete binary `NU * NV * χ_r` list union bound.
-/
def mixedGrassmannChosenGapOutput_of_listProjectionWithBase
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    (game : Games.Unique.UG V Label E)
    {NU NV : ℕ} {K ε sList τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hχs : binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : V → Label, leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : V → Label, rightConsistencyValue ℓ ≤ 1)
    (hcomplete : p → ∃ ℓ : V → Label, 1 - ε < game.val ℓ)
    (hvalue :
      ∀ ℓ : V → Label,
        game.val ℓ =
          (mixedGrassmannUGChosenWeights K
            leftConsistencyValue rightConsistencyValue projectionValue).value ℓ)
    (houterListSound :
      ¬ p → G.ListSound NU NV sList)
    (hdecoded :
      ¬ p →
      ∀ ℓ : V → Label,
        MixedGrassmannUG.ListProjectionDecodedOutput
          (D := D) (r := r)
          G
          (mixedGrassmannUGChosenWeights K
            leftConsistencyValue rightConsistencyValue projectionValue)
          NU NV τP K ℓ) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) where
  V := V
  Label := Label
  E := E
  fintypeV := by infer_instance
  fintypeLabel := by infer_instance
  fintypeE := by infer_instance
  game := game
  completeness := hcomplete
  soundness := by
    intro hno ℓ
    let M :=
      mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue
    have hdecoded' :
        ∀ ℓ : V → Label,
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
              ≤ K * (1 - M.leftConsistencyValue ℓ)
              ∧
            CompatibleEdgeMass.weightedMass
                (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
              ≤ K * (1 - M.rightConsistencyValue ℓ) := by
      intro ℓ
      let out := hdecoded hno ℓ
      refine
        ⟨out.leftValue, out.rightValue, out.LU, out.LV,
          out.leftCard_le, out.rightCard_le, ?_, ?_, ?_⟩
      · exact out.projection
      · exact out.leftNoncover
      · exact out.rightNoncover
    calc
      game.val ℓ = M.value ℓ := hvalue ℓ
      _ ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 16 := by
            have hM :=
              M.value_le_constantGap_of_listProjection_binaryQuotientPatch_of_listSound
                (G := G) (r := r) (NU := NU) (NV := NV)
                rfl rfl rfl hK0 hτP0 hτP1 hτgap hγ hχs
                hleftOne hrightOne (houterListSound hno) hdecoded'
            simpa [M, mixedGrassmannUGChosenWeights] using hM ℓ

/-- Amplified output from list-valued projection decoding. -/
def mixedGrassmannChosenGapOutput_amplified_of_listProjectionWithBase
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    (game : Games.Unique.UG V Label E)
    {NU NV : ℕ} {K ε δ sList τP γ : ℝ}
    (hδ : 0 < δ)
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hχs : binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : V → Label, leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : V → Label, rightConsistencyValue ℓ ≤ 1)
    (hcomplete : p → ∃ ℓ : V → Label, 1 - ε < game.val ℓ)
    (hvalue :
      ∀ ℓ : V → Label,
        game.val ℓ =
          (mixedGrassmannUGChosenWeights K
            leftConsistencyValue rightConsistencyValue projectionValue).value ℓ)
    (houterListSound :
      ¬ p → G.ListSound NU NV sList)
    (hdecoded :
      ¬ p →
      ∀ ℓ : V → Label,
        MixedGrassmannUG.ListProjectionDecodedOutput
          (D := D) (r := r)
          G
          (mixedGrassmannUGChosenWeights K
            leftConsistencyValue rightConsistencyValue projectionValue)
          NU NV τP K ℓ) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let out :=
    mixedGrassmannChosenGapOutput_of_listProjectionWithBase
      (G := G) (r := r) game
      leftConsistencyValue rightConsistencyValue projectionValue
      hχs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcomplete hvalue houterListSound hdecoded
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end

end UniqueGames.ConstantRegime
