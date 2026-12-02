import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.SingletonF2
import UniqueGames.ConstantRegime.MixedGrassmann.GlobalMissWithBaseF2

/-!
# Final mixed-Grassmann route with a parameterized robust Grassmann budget

This file is the final with-base hookup.  The existing final route consumes
robust vertex-hit hypotheses stated with `robustGrassmannErrorF2`; the endpoints
below consume `robustGrassmannErrorF2WithBase B r`, so the current concrete planar constant `14`
can feed the native compressed-UG gap output without first weakening through the old budget.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v

/--
Chosen binary quotient-patch soundness from robust vertexwise hit data with a parameterized
Grassmann budget.
-/
theorem mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch_of_robustVertexHitsWithBase
    {Labeling : Type*}
    {D r : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V,
      Nonempty (AffineProjectionQuotientEdge.rightVertexEdgeFiber (G := G) (r := r) v)]
    (B : ℝ)
    {s τC τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hB0 : 0 ≤ B)
    (hτC1 : τC < 1)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, rightConsistencyValue ℓ ≤ 1)
    (houterSound : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hrobustDecoded :
      ∀ ℓ : Labeling,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ leftVertexConsistency : G.U → ℝ,
        ∃ rightVertexConsistency : G.V → ℝ,
          projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          leftConsistencyValue ℓ ≤ τC + (1 - τC) *
            weightedConsistencyValue
              (fun u : G.U => uniformObservationWeight u)
              (fun u =>
                AffineProjectionQuotientEdge.leftVertexObservation (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1) (leftVertexConsistency u))
            ∧
          rightConsistencyValue ℓ ≤ τC + (1 - τC) *
            weightedConsistencyValue
              (AffineProjectionQuotientEdge.rightVertexEdgeMarginalWeight
                (G := G) (r := r))
              (fun v =>
                AffineProjectionQuotientEdge.rightVertexObservation (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1) (rightVertexConsistency v))
            ∧
          (∀ u : G.U,
            ∃ label : AffineLabelSpace 2 G.a,
              1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
                  (1 -
                    (AffineProjectionQuotientEdge.leftVertexObservation
                      (G := G) (r := r) u
                      (fun edge => leftDecoded edge.1)
                      (leftVertexConsistency u)).consistencyValue) ≤
                (AffineProjectionQuotientEdge.leftVertexObservation
                  (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1)
                  (leftVertexConsistency u)).hitMass
                  ({label} : Finset (AffineLabelSpace 2 G.a)))
            ∧
          (∀ v : G.V,
            ∃ label : AffineLabelSpace 2 G.b,
              1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
                  (1 -
                    (AffineProjectionQuotientEdge.rightVertexObservation
                      (G := G) (r := r) v
                      (fun edge => rightDecoded edge.1)
                      (rightVertexConsistency v)).consistencyValue) ≤
                (AffineProjectionQuotientEdge.rightVertexObservation
                  (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1)
                  (rightVertexConsistency v)).hitMass
                  ({label} : Finset (AffineLabelSpace 2 G.b)))) :
    ∀ ℓ : Labeling,
      (mixedGrassmannUGChosenWeights
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC))
        leftConsistencyValue rightConsistencyValue projectionValue).value ℓ
        ≤
      1 - 3 * mixedGrassmannChosenProjectionWeight
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC)) / 16 := by
  let K := GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC)
  have hK0 : 0 ≤ K := by
    have hCr0 : 0 ≤ GrassmannAgreement.robustGrassmannConstantF2WithBase B r :=
      GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg hB0 r
    have hden0 : 0 ≤ 1 - τC := by
      linarith
    exact div_nonneg hCr0 hden0
  change ∀ ℓ : Labeling,
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).value ℓ
        ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 16
  exact mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch
    (G := G) (r := r)
    leftConsistencyValue rightConsistencyValue projectionValue
    hr hs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne houterSound
    (by
      intro ℓ
      rcases hrobustDecoded ℓ with
        ⟨leftDecoded, rightDecoded, leftVertexConsistency, rightVertexConsistency,
          hprojection, hleftLocal, hrightLocal, hleftHit, hrightHit⟩
      rcases
        (AffineProjectionQuotientEdge.exists_vertexLabels_globalSingletonMisses_le_valueDeficit_of_robustGrassmannHitMassWithBase
            (G := G) (r := r)
            leftDecoded rightDecoded leftVertexConsistency rightVertexConsistency B
            hτC1 hB0 hleftLocal hrightLocal hleftHit hrightHit) with
        ⟨labU, labV, hmissL, hmissR⟩
      exact ⟨leftDecoded, rightDecoded, labU, labV, hprojection, hmissL, hmissR⟩)

/--
Native compressed-UG constant-gap output from robust binary mixed-Grassmann data with a
base-parameterized Grassmann budget.
-/
def mixedGrassmannChosenGapOutput_of_robustVertexHitsWithBase
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V,
      Nonempty (AffineProjectionQuotientEdge.rightVertexEdgeFiber (G := G) (r := r) v)]
    (game : Games.Unique.UG V Label E)
    (B : ℝ)
    {ε s τC τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hB0 : 0 ≤ B)
    (hτC1 : τC < 1)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : V → Label, leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : V → Label, rightConsistencyValue ℓ ≤ 1)
    (hcomplete : p → ∃ ℓ : V → Label, 1 - ε < game.val ℓ)
    (hvalue :
      ∀ ℓ : V → Label,
        game.val ℓ =
          (mixedGrassmannUGChosenWeights
            (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC))
            leftConsistencyValue rightConsistencyValue projectionValue).value ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hrobustDecoded :
      ¬ p →
      ∀ ℓ : V → Label,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ leftVertexConsistency : G.U → ℝ,
        ∃ rightVertexConsistency : G.V → ℝ,
          projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          leftConsistencyValue ℓ ≤ τC + (1 - τC) *
            weightedConsistencyValue
              (fun u : G.U => uniformObservationWeight u)
              (fun u =>
                AffineProjectionQuotientEdge.leftVertexObservation (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1) (leftVertexConsistency u))
            ∧
          rightConsistencyValue ℓ ≤ τC + (1 - τC) *
            weightedConsistencyValue
              (AffineProjectionQuotientEdge.rightVertexEdgeMarginalWeight
                (G := G) (r := r))
              (fun v =>
                AffineProjectionQuotientEdge.rightVertexObservation (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1) (rightVertexConsistency v))
            ∧
          (∀ u : G.U,
            ∃ label : AffineLabelSpace 2 G.a,
              1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
                  (1 -
                    (AffineProjectionQuotientEdge.leftVertexObservation
                      (G := G) (r := r) u
                      (fun edge => leftDecoded edge.1)
                      (leftVertexConsistency u)).consistencyValue) ≤
                (AffineProjectionQuotientEdge.leftVertexObservation
                  (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1)
                  (leftVertexConsistency u)).hitMass
                  ({label} : Finset (AffineLabelSpace 2 G.a)))
            ∧
          (∀ v : G.V,
            ∃ label : AffineLabelSpace 2 G.b,
              1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
                  (1 -
                    (AffineProjectionQuotientEdge.rightVertexObservation
                      (G := G) (r := r) v
                      (fun edge => rightDecoded edge.1)
                      (rightVertexConsistency v)).consistencyValue) ≤
                (AffineProjectionQuotientEdge.rightVertexObservation
                  (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1)
                  (rightVertexConsistency v)).hitMass
                  ({label} : Finset (AffineLabelSpace 2 G.b)))) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC)) / 16) where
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
          (mixedGrassmannUGChosenWeights
            (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC))
            leftConsistencyValue rightConsistencyValue projectionValue).value ℓ := hvalue ℓ
      _ ≤
          1 - 3 * mixedGrassmannChosenProjectionWeight
            (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC)) / 16 := by
            exact
              mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch_of_robustVertexHitsWithBase
                (G := G) (r := r)
                B leftConsistencyValue rightConsistencyValue projectionValue
                hr hs hB0 hτC1 hτP0 hτP1 hτgap hγ
                hleftOne hrightOne (houterSound hno) (hrobustDecoded hno) ℓ

/--
Arbitrary-small-soundness native output from robust binary mixed-Grassmann data with a
base-parameterized Grassmann budget.
-/
def mixedGrassmannChosenGapOutput_amplified_of_robustVertexHitsWithBase
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    {D r : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V,
      Nonempty (AffineProjectionQuotientEdge.rightVertexEdgeFiber (G := G) (r := r) v)]
    (game : Games.Unique.UG V Label E)
    (B : ℝ)
    {ε δ s τC τP γ : ℝ}
    (hδ : 0 < δ)
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hB0 : 0 ≤ B)
    (hτC1 : τC < 1)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : V → Label, leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : V → Label, rightConsistencyValue ℓ ≤ 1)
    (hcomplete : p → ∃ ℓ : V → Label, 1 - ε < game.val ℓ)
    (hvalue :
      ∀ ℓ : V → Label,
        game.val ℓ =
          (mixedGrassmannUGChosenWeights
            (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC))
            leftConsistencyValue rightConsistencyValue projectionValue).value ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hrobustDecoded :
      ¬ p →
      ∀ ℓ : V → Label,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ leftVertexConsistency : G.U → ℝ,
        ∃ rightVertexConsistency : G.V → ℝ,
          projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          leftConsistencyValue ℓ ≤ τC + (1 - τC) *
            weightedConsistencyValue
              (fun u : G.U => uniformObservationWeight u)
              (fun u =>
                AffineProjectionQuotientEdge.leftVertexObservation (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1) (leftVertexConsistency u))
            ∧
          rightConsistencyValue ℓ ≤ τC + (1 - τC) *
            weightedConsistencyValue
              (AffineProjectionQuotientEdge.rightVertexEdgeMarginalWeight
                (G := G) (r := r))
              (fun v =>
                AffineProjectionQuotientEdge.rightVertexObservation (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1) (rightVertexConsistency v))
            ∧
          (∀ u : G.U,
            ∃ label : AffineLabelSpace 2 G.a,
              1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
                  (1 -
                    (AffineProjectionQuotientEdge.leftVertexObservation
                      (G := G) (r := r) u
                      (fun edge => leftDecoded edge.1)
                      (leftVertexConsistency u)).consistencyValue) ≤
                (AffineProjectionQuotientEdge.leftVertexObservation
                  (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1)
                  (leftVertexConsistency u)).hitMass
                  ({label} : Finset (AffineLabelSpace 2 G.a)))
            ∧
          (∀ v : G.V,
            ∃ label : AffineLabelSpace 2 G.b,
              1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
                  (1 -
                    (AffineProjectionQuotientEdge.rightVertexObservation
                      (G := G) (r := r) v
                      (fun edge => rightDecoded edge.1)
                      (rightVertexConsistency v)).consistencyValue) ≤
                (AffineProjectionQuotientEdge.rightVertexObservation
                  (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1)
                  (rightVertexConsistency v)).hitMass
                  ({label} : Finset (AffineLabelSpace 2 G.b)))) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let K := GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τC)
  let out :=
    mixedGrassmannChosenGapOutput_of_robustVertexHitsWithBase
      (G := G) (r := r) game B
      leftConsistencyValue rightConsistencyValue projectionValue
      hr hs hB0 hτC1 hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcomplete hvalue houterSound hrobustDecoded
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) (by
    have hCr0 : 0 ≤ GrassmannAgreement.robustGrassmannConstantF2WithBase B r :=
      GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg hB0 r
    have hden0 : 0 ≤ 1 - τC := by
      linarith
    exact div_nonneg hCr0 hden0) hδ out

end

end UniqueGames.ConstantRegime
