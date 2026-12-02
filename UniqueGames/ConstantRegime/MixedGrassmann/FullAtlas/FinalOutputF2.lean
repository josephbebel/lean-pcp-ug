import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.DecodedSplitF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FinalOutputF2

/-!
# Auxiliary full-atlas final output

This file packages the auxiliary full-atlas decoded-split route into the concrete mixed-Grassmann
gap-output endpoint. It takes full-atlas endpoint inputs and inequalities bounding component
consistency values by averaged canonical inter/coherence agreements.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasFinalOutput :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasFinalOutput : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
Sampler-side data needed to run the auxiliary full-atlas canonical decoded-split theorem at one
native labeling.

The fields include full-atlas endpoint inputs and four inequalities bounding left/right inter
and fiber consistency values by averaged inter agreement and representative coherence.
-/
structure AuxiliaryFullAtlasCanonicalDecodedSplitInput
    {Labeling : Type*} {K τP : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit)
    (ℓ : Labeling) where
  decoded : AuxiliaryPatchDecoded G r
  hprojection :
    projectionValue ℓ ≤
        τP + (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (singletonProjectionCompatible
              (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded)
              (auxiliaryProjectionRightDecoded (G := G) (r := r) decoded))
  leftRep : G.U → QuotientObservationDualRepresentative G.a r
  leftInput : ∀ u : G.U,
    FullAtlasRobustEndpointInput G.a r
      (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
      (leftRep u)
  rightRep : G.V → QuotientObservationDualRepresentative G.b r
  rightInput : ∀ v : G.V,
    FullAtlasRobustEndpointInput G.b r
      (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
      (rightRep v)
  leftInterValue :
    Split.leftInterConsistencyValue ℓ ≤
      CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          fullAtlasInterPairAgreement
            (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u))
  leftFiberValue :
    Split.leftFiberConsistencyValue ℓ ≤
      CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          fullAtlasCanonicalFiberAgreement
            (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
            (leftRep u))
  rightInterValue :
    Split.rightInterConsistencyValue ℓ ≤
      CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          fullAtlasInterPairAgreement
            (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v))
  rightFiberValue :
    Split.rightFiberConsistencyValue ℓ ≤
      CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          fullAtlasCanonicalFiberAgreement
            (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
            (rightRep v))
  KLeft : ℝ
  KRight : ℝ
  hαLi0 : 0 < Split.αLi
  hαLf0 : 0 < Split.αLf
  hαRi0 : 0 < Split.αRi
  hαRf0 : 0 < Split.αRf
  hleftK :
    max
      (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) / Split.αLi)
      ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) + 1) / Split.αLf) ≤
        KLeft
  hrightK :
    max
      (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) / Split.αRi)
      ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) + 1) / Split.αRf) ≤
        KRight
  hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1
  hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1
  hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1
  hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1
  hKLeft :
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K
  hKRight : KRight ≤ K

/-- Convert a bundled auxiliary full-atlas canonical input into the decoded-split conclusion. -/
theorem exists_concreteDecodedSplit_of_auxiliaryFullAtlasCanonicalInput
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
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
    (input : AuxiliaryFullAtlasCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ)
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
  exact exists_concreteDecodedSplit_of_auxiliaryFullAtlasCanonicalEndpoint
    (G := G) (r := r) (K := K) (τP := τP)
    leftConsistencyValue rightConsistencyValue projectionValue Split ℓ
    input.decoded input.hprojection
    input.leftRep input.leftInput
    input.rightRep input.rightInput
    input.leftInterValue input.leftFiberValue
    input.rightInterValue input.rightFiberValue
    input.hαLi0 input.hαLf0 input.hαRi0 input.hαRf0
    input.hleftK input.hrightK
    input.hleftInter1 input.hleftFiber1 input.hrightInter1 input.hrightFiber1
    input.hKLeft input.hKRight hleftValue1 hrightValue1

/--
Concrete fixed-gap output from component completeness plus auxiliary full-atlas canonical
decoded-split inputs.
-/
def concreteMixedGrassmannChosenGapOutput_withBase_of_auxiliaryFullAtlasCanonical
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {K ε εout εloc s τP γ ρ : ℝ}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : LeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase : (∑ e : RightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne :
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ≤ 1)
    (hrightOne :
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ≤ 1)
    (hcompleteComponents :
      p →
        ∃ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
          1 - εloc ≤
              (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ∧
          1 - εloc ≤
              (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ∧
          1 - (εout + εloc) ≤
              (projectionGame (G := G) (r := r) ιA hρ).val ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (Split :
      (mixedGrassmannUGChosenWeights K
        (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
        (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
        (projectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit)
    (hauxiliary :
      ¬ p →
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        AuxiliaryFullAtlasCanonicalDecodedSplitInput (G := G) (r := r)
          (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
          (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
          (projectionGame (G := G) (r := r) ιA hρ).val
          (K := K) (τP := τP) Split ℓ) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) :=
  concreteMixedGrassmannChosenGapOutput_withBase_of_componentCompleteness
    (G := G) (r := r) hK0 hεout0 hbudget ιA hρ
    leftBaseWeight rightBaseWeight hleftBase hrightBase
    hr hs hτP0 hτP1 hτgap hγ hleftOne hrightOne
    hcompleteComponents houterSound
    (fun hnp ℓ =>
      exists_concreteDecodedSplit_of_auxiliaryFullAtlasCanonicalInput
        (G := G) (r := r) (input := hauxiliary hnp ℓ)
        (hleftOne ℓ) (hrightOne ℓ))

/-- Amplified output from auxiliary full-atlas canonical decoded-split inputs. -/
def concreteMixedGrassmannChosenGapOutput_amplified_withBase_of_auxiliaryFullAtlasCanonical
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {K ε εout εloc δ s τP γ ρ : ℝ}
    (hδ : 0 < δ)
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : LeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase : (∑ e : RightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne :
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ≤ 1)
    (hrightOne :
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ≤ 1)
    (hcompleteComponents :
      p →
        ∃ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
          1 - εloc ≤
              (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ∧
          1 - εloc ≤
              (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ∧
          1 - (εout + εloc) ≤
              (projectionGame (G := G) (r := r) ιA hρ).val ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (Split :
      (mixedGrassmannUGChosenWeights K
        (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
        (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
        (projectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit)
    (hauxiliary :
      ¬ p →
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        AuxiliaryFullAtlasCanonicalDecodedSplitInput (G := G) (r := r)
          (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
          (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
          (projectionGame (G := G) (r := r) ιA hρ).val
          (K := K) (τP := τP) Split ℓ) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let out :=
    concreteMixedGrassmannChosenGapOutput_withBase_of_auxiliaryFullAtlasCanonical
      (G := G) (r := r) hK0 hεout0 hbudget ιA hρ
      leftBaseWeight rightBaseWeight hleftBase hrightBase
      hr hs hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcompleteComponents houterSound Split hauxiliary
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
