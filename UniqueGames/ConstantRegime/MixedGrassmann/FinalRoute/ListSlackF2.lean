import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.ListF2
import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListSlackF2

/-!
# Final mixed-Grassmann route from list-valued projection output with cover slack

This is the budget-correct endpoint for the list-cover route.  If the left and right full-atlas
cover decoders each leave additive non-cover slack, those two slack terms are charged explicitly
in the final projection budget.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v

/-- Native compressed-UG constant-gap output from list-valued decoding with endpoint cover slack. -/
def mixedGrassmannChosenGapOutput_of_listProjectionWithSlackWithBase
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    (game : Games.Unique.UG V Label E)
    {NU NV : ℕ} {K ε sList σL σR τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hχs :
      σL + σR + binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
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
        MixedGrassmannUG.ListProjectionDecodedOutputWithSlack
          (D := D) (r := r)
          G
          (mixedGrassmannUGChosenWeights K
            leftConsistencyValue rightConsistencyValue projectionValue)
          NU NV τP K σL σR ℓ) :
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
              ≤ σL + K * (1 - M.leftConsistencyValue ℓ)
              ∧
            CompatibleEdgeMass.weightedMass
                (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
              ≤ σR + K * (1 - M.rightConsistencyValue ℓ) := by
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
              M.value_le_constantGap_of_listProjection_binaryQuotientPatch_of_listSound_withSlack
                (G := G) (r := r) (NU := NU) (NV := NV)
                rfl rfl rfl hK0 hτP0 hτP1 hτgap hγ hχs
                hleftOne hrightOne (houterListSound hno) hdecoded'
            simpa [M, mixedGrassmannUGChosenWeights] using hM ℓ

/-- Amplified output from list-valued projection decoding with endpoint cover slack. -/
def mixedGrassmannChosenGapOutput_amplified_of_listProjectionWithSlackWithBase
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    (game : Games.Unique.UG V Label E)
    {NU NV : ℕ} {K ε δ sList σL σR τP γ : ℝ}
    (hδ : 0 < δ)
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hχs :
      σL + σR + binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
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
        MixedGrassmannUG.ListProjectionDecodedOutputWithSlack
          (D := D) (r := r)
          G
          (mixedGrassmannUGChosenWeights K
            leftConsistencyValue rightConsistencyValue projectionValue)
          NU NV τP K σL σR ℓ) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let out :=
    mixedGrassmannChosenGapOutput_of_listProjectionWithSlackWithBase
      (G := G) (r := r) game
      leftConsistencyValue rightConsistencyValue projectionValue
      hχs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcomplete hvalue houterListSound hdecoded
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end

end UniqueGames.ConstantRegime
