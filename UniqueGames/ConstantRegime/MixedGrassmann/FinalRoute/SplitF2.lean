import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.SingletonF2

/-!
# Final mixed-Grassmann route from split-derived singleton misses

This file implements the split-hit final endpoint.  It is intentionally
downstream of the representative/inter-fiber split work: the caller supplies
decoded quotient values and singleton left/right labels whose global miss masses are already
bounded by the native left/right consistency deficits.  The final route then uses the completed
singleton projection, binary quotient-collision, chosen-weight absorption, and native compressed
UG output APIs.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v

/--
Native compressed-UG constant-gap output from split-derived singleton miss bounds.

This is the final route theorem to use after representative aggregation and the inter/fiber split
have already produced the two global singleton miss inequalities.  Compared with
`mixedGrassmannChosenGapOutput_of_robustVertexHitsWithBase`, this endpoint deliberately skips the
internal vertexwise robust-hit conversion and consumes the decoded split output directly.
-/
def mixedGrassmannChosenGapOutput_of_representativeSplitHitsWithBase
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    (game : Games.Unique.UG V Label E)
    {K ε s τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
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
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ¬ p →
      ∀ ℓ : V → Label,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ labU : G.LeftLabeling,
        ∃ labV : G.RightLabeling,
          projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU)
            ≤ K * (1 - leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV)
            ≤ K * (1 - rightConsistencyValue ℓ)) :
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
    calc
      game.val ℓ =
          (mixedGrassmannUGChosenWeights K
            leftConsistencyValue rightConsistencyValue projectionValue).value ℓ := hvalue ℓ
      _ ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 16 := by
            exact
              mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch
                (G := G) (r := r)
                leftConsistencyValue rightConsistencyValue projectionValue
                hr hs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne
                (houterSound hno) (hdecoded hno) ℓ

/--
Arbitrary-small-soundness output from split-derived singleton miss bounds.

The fixed pre-amplification soundness is
`1 - 3 * mixedGrassmannChosenProjectionWeight K / 16`; the existing native Unique-Games
parallel-repetition interface amplifies it to any target `δ > 0`.
-/
def mixedGrassmannChosenGapOutput_amplified_of_representativeSplitHitsWithBase
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    (game : Games.Unique.UG V Label E)
    {K ε δ s τP γ : ℝ}
    (hδ : 0 < δ)
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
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
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ¬ p →
      ∀ ℓ : V → Label,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ labU : G.LeftLabeling,
        ∃ labV : G.RightLabeling,
          projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU)
            ≤ K * (1 - leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV)
            ≤ K * (1 - rightConsistencyValue ℓ)) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let out :=
    mixedGrassmannChosenGapOutput_of_representativeSplitHitsWithBase
      (G := G) (r := r) game
      leftConsistencyValue rightConsistencyValue projectionValue
      hr hs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcomplete hvalue houterSound hdecoded
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end

end UniqueGames.ConstantRegime
