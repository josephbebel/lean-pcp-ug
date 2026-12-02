import UniqueGames.ConstantRegime.MixedGrassmann.QuotientPatchKernelF2
import UniqueGames.ConstantRegime.MixedGrassmann.GlobalMissF2
import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.RepetitionFrontier

/-!
# Final-route bookkeeping for the binary mixed-Grassmann endpoint

This file packages the concrete chosen weights used by the singleton binary
mixed-Grassmann route and connects the resulting constant-gap output to the existing abstract Unique-Games
parallel-repetition interface.  The theorem still assumes the sampler-specific decoded singleton
data, but it no longer carries quotient-collision or weight-equality plumbing.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v

/-- Projection weight used by the coefficient-absorption mixed-Grassmann sampler. -/
def mixedGrassmannChosenProjectionWeight (K : ℝ) : ℝ :=
  1 / (4 * (1 + K))

/-- Left and right consistency weights used by the chosen mixed-Grassmann sampler. -/
def mixedGrassmannChosenSideWeight (K : ℝ) : ℝ :=
  (1 - mixedGrassmannChosenProjectionWeight K) / 2

/-- A `MixedGrassmannUG` with the balanced weights from the binary singleton route. -/
def mixedGrassmannUGChosenWeights
    {Labeling : Type*} (K : ℝ)
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ) :
    MixedGrassmannUG Labeling where
  wL := mixedGrassmannChosenSideWeight K
  wR := mixedGrassmannChosenSideWeight K
  wP := mixedGrassmannChosenProjectionWeight K
  leftConsistencyValue := leftConsistencyValue
  rightConsistencyValue := rightConsistencyValue
  projectionValue := projectionValue

theorem mixedGrassmannChosenWeights_absorb
    {K τ : ℝ}
    (hK0 : 0 ≤ K)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    let wP := mixedGrassmannChosenProjectionWeight K
    let wL := mixedGrassmannChosenSideWeight K
    let wR := mixedGrassmannChosenSideWeight K
    wL + wR + wP = 1 ∧
      0 < wP ∧
      0 ≤ wL ∧
      0 ≤ wR ∧
      wP * (1 - τ) * K ≤ wL ∧
      wP * (1 - τ) * K ≤ wR := by
  simpa [mixedGrassmannChosenProjectionWeight, mixedGrassmannChosenSideWeight]
    using mixedWeights_absorb (K := K) (τ := τ) hK0 hτ0 hτ1

theorem mixedGrassmannChosenProjectionWeight_pos
    {K : ℝ} (hK0 : 0 ≤ K) :
    0 < mixedGrassmannChosenProjectionWeight K := by
  have hweights :=
    mixedGrassmannChosenWeights_absorb (K := K) (τ := 0)
      hK0 (by norm_num) (by norm_num)
  simpa using hweights.2.1

theorem mixedGrassmannChosenSoundness_lt_one
    {K : ℝ} (hK0 : 0 ≤ K) :
    1 - 3 * mixedGrassmannChosenProjectionWeight K / 16 < 1 := by
  have hwP_pos := mixedGrassmannChosenProjectionWeight_pos (K := K) hK0
  nlinarith

theorem mixedGrassmannUGChosenWeights_value_completeness_outerLocalLoss
    {Labeling : Type*}
    {K εout εloc : ℝ}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (ℓ : Labeling)
    (hleft : 1 - εloc ≤ leftConsistencyValue ℓ)
    (hright : 1 - εloc ≤ rightConsistencyValue ℓ)
    (hprojection : 1 - (εout + εloc) ≤ projectionValue ℓ) :
    1 - (εout + εloc) ≤
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).value ℓ := by
  let M :=
    mixedGrassmannUGChosenWeights K
      leftConsistencyValue rightConsistencyValue projectionValue
  have hweights :=
    mixedGrassmannChosenWeights_absorb (K := K) (τ := 0)
      hK0 (by norm_num) (by norm_num)
  rcases hweights with ⟨hsum, hwP_pos, hwL0, hwR0, _habsL, _habsR⟩
  exact M.value_completeness_outerLocalLoss ℓ
    hwL0 hwR0 (le_of_lt hwP_pos) hsum hεout0 hleft hright hprojection

/--
Strict YES-side completeness in the shape required by `LongCodeCompressedUGGapOutput`.

The mixed-sampler component theorem gives `1 - (εout + εloc) ≤ value`; a strict budget split
`εout + εloc < ε` converts this into the output API's `1 - ε < value`.
-/
theorem mixedGrassmannUGChosenWeights_value_completeness_strict_of_outerLocalLoss
    {Labeling : Type*}
    {K ε εout εloc : ℝ}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (ℓ : Labeling)
    (hleft : 1 - εloc ≤ leftConsistencyValue ℓ)
    (hright : 1 - εloc ≤ rightConsistencyValue ℓ)
    (hprojection : 1 - (εout + εloc) ≤ projectionValue ℓ) :
    1 - ε <
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).value ℓ := by
  have hvalue :=
    mixedGrassmannUGChosenWeights_value_completeness_outerLocalLoss
      (K := K) (εout := εout) (εloc := εloc)
      hK0 hεout0 leftConsistencyValue rightConsistencyValue projectionValue
      ℓ hleft hright hprojection
  linarith

theorem mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch
    {Labeling : Type*}
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {K s τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, rightConsistencyValue ℓ ≤ 1)
    (houterSound : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ∀ ℓ : Labeling,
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
    ∀ ℓ : Labeling,
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).value ℓ
        ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 16 := by
  let M :=
    mixedGrassmannUGChosenWeights K
      leftConsistencyValue rightConsistencyValue projectionValue
  have hM :=
    M.value_le_constantGap_of_singletonProjection_binaryQuotientPatch
      (G := G) (r := r)
      hr hs rfl rfl rfl hK0 hτP0 hτP1 hτgap hγ
      hleftOne hrightOne houterSound hdecoded
  simpa [M, mixedGrassmannUGChosenWeights] using hM

/--
Chosen binary quotient-patch soundness from robust vertexwise hit data.

This removes the abstract singleton-label hypothesis from
`mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch`: for each labeling, it is
enough to provide decoded quotient values, the left/right local-to-decoded consistency inequalities,
and the robust Grassmann hit-mass hypotheses.  The left global miss conversion uses the left-regular
sampler; the right conversion uses the induced right-vertex marginal.
-/
theorem mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch_of_robustVertexHits
    {Labeling : Type*}
    {D r : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V,
      Nonempty (AffineProjectionQuotientEdge.rightVertexEdgeFiber (G := G) (r := r) v)]
    {s τC τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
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
              1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
              1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
        (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC))
        leftConsistencyValue rightConsistencyValue projectionValue).value ℓ
        ≤
      1 - 3 * mixedGrassmannChosenProjectionWeight
        (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC)) / 16 := by
  let K := GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC)
  have hK0 : 0 ≤ K := by
    have hCr0 : 0 ≤ GrassmannAgreement.robustGrassmannConstantF2 r := by
      unfold GrassmannAgreement.robustGrassmannConstantF2
      positivity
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
        (AffineProjectionQuotientEdge.exists_vertexLabels_globalSingletonMisses_le_valueDeficit_of_robustGrassmannHitMass
            (G := G) (r := r)
            leftDecoded rightDecoded leftVertexConsistency rightVertexConsistency
            hτC1 hleftLocal hrightLocal hleftHit hrightHit) with
        ⟨labU, labV, hmissL, hmissR⟩
      exact ⟨leftDecoded, rightDecoded, labU, labV, hprojection, hmissL, hmissR⟩)

/--
Native compressed-UG constant-gap output from the robust binary mixed-Grassmann route.

The concrete game-specific work is isolated in `hvalue`, which identifies the native `Games.Unique.UG`
value with the three mixed Grassmann component values, and in `hrobustDecoded`, which supplies the
sampler-specific decoded quotient observations and robust vertex-hit hypotheses.  The rest of the
NO-case proof is the completed singleton projection, F2 quotient-collision, and coefficient
absorption route.
-/
def mixedGrassmannChosenGapOutput_of_robustVertexHits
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
    {ε s τC τP γ : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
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
            (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC))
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
              1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
              1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
        (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC)) / 16) where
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
            (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC))
            leftConsistencyValue rightConsistencyValue projectionValue).value ℓ := hvalue ℓ
      _ ≤
          1 - 3 * mixedGrassmannChosenProjectionWeight
            (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC)) / 16 := by
            exact
              mixedGrassmannUGChosenWeights_value_le_constantGap_binaryQuotientPatch_of_robustVertexHits
                (G := G) (r := r)
                leftConsistencyValue rightConsistencyValue projectionValue
                hr hs hτC1 hτP0 hτP1 hτgap hγ
                hleftOne hrightOne (houterSound hno) (hrobustDecoded hno) ℓ

/-- Max-cardinality size budget for an arbitrary native compressed UG output. -/
def longCodeCompressedUGGapOutputCardinalityBound
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeCompressedUGGapOutput p ε δ) : ℕ := by
  letI : Fintype out.V := out.fintypeV
  letI : Fintype out.Label := out.fintypeLabel
  letI : Fintype out.E := out.fintypeE
  exact max (Fintype.card out.V) (max (Fintype.card out.Label) (Fintype.card out.E))

/-- Every native compressed UG output satisfies its own max-cardinality size budget. -/
theorem longCodeCompressedUGGapOutput_sizeBounds_cardinalityBound
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeCompressedUGGapOutput p ε δ) :
    LongCodeCompressedUGGapOutputSizeBounds out
      (longCodeCompressedUGGapOutputCardinalityBound out) := by
  constructor
  · dsimp [longCodeCompressedUGGapOutputCardinalityBound]
    exact le_max_left _ _
  · dsimp [longCodeCompressedUGGapOutputCardinalityBound]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · dsimp [longCodeCompressedUGGapOutputCardinalityBound]
    exact le_trans (le_max_right _ _) (le_max_right _ _)

/--
Parallel-repetition bridge for a native compressed UG output whose base soundness is the chosen
binary mixed-Grassmann constant gap.
-/
def mixedGrassmannChosenGapOutput_amplify
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop} {ε δ K : ℝ}
    (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (out :
      LongCodeCompressedUGGapOutput p ε
        (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16)) :
    LongCodeCompressedUGGapOutput p ε δ :=
  hPR.amplify hδ (mixedGrassmannChosenSoundness_lt_one (K := K) hK0) out

theorem mixedGrassmannChosenGapOutput_amplify_size
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop} {ε δ K : ℝ}
    (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (out :
      LongCodeCompressedUGGapOutput p ε
        (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16))
    {B : ℕ}
    (hsize : LongCodeCompressedUGGapOutputSizeBounds out B) :
    LongCodeCompressedUGGapOutputSizeBounds
      (mixedGrassmannChosenGapOutput_amplify hPR hK0 hδ out)
      (hPR.repeatedSize
        (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) δ B) :=
  hPR.amplify_size hδ (mixedGrassmannChosenSoundness_lt_one (K := K) hK0) out hsize

def mixedGrassmannChosenGapOutputFamily_amplify
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ} {ε δ K : ℝ}
    (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (family :
      LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε
        (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16)) :
    LongCodeCompressedUGGapOutputFamily IsYes
      (fun φ =>
        hPR.repeatedSize
          (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) δ
          (ordinarySize φ))
      ε δ where
  output φ := mixedGrassmannChosenGapOutput_amplify hPR hK0 hδ (family.output φ)
  sizeBounds φ :=
    mixedGrassmannChosenGapOutput_amplify_size hPR hK0 hδ
      (family.output φ) (family.sizeBounds φ)

/--
Arbitrary-small-soundness native output from robust binary mixed-Grassmann data.

This is the single-instance final endpoint for the singleton route: robust
vertex-hit hypotheses give the concrete constant-gap mixed-Grassmann UG, and
the abstract native Unique-Games parallel
repetition interface amplifies that fixed gap to any target `δ > 0`.
-/
def mixedGrassmannChosenGapOutput_amplified_of_robustVertexHits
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
    {ε δ s τC τP γ : ℝ}
    (hδ : 0 < δ)
    (leftConsistencyValue rightConsistencyValue projectionValue : (V → Label) → ℝ)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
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
            (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC))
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
              1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
              1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
  let K := GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τC)
  let out :=
    mixedGrassmannChosenGapOutput_of_robustVertexHits
      (G := G) (r := r) game
      leftConsistencyValue rightConsistencyValue projectionValue
      hr hs hτC1 hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcomplete hvalue houterSound hrobustDecoded
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) (by
    have hCr0 : 0 ≤ GrassmannAgreement.robustGrassmannConstantF2 r := by
      unfold GrassmannAgreement.robustGrassmannConstantF2
      positivity
    have hden0 : 0 ≤ 1 - τC := by
      linarith
    exact div_nonneg hCr0 hden0) hδ out

end

end UniqueGames.ConstantRegime
