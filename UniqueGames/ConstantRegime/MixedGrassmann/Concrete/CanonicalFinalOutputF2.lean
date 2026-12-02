import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.CanonicalDecodedSplitF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FinalOutputF2

/-!
# Concrete canonical decoded-split final output

This file connects the canonical decoded-split contract to the final concrete
gap-output facade.  The final route now consumes a canonical decoded-split input directly,
rather than asking callers to unpack it into the older existential decoded-miss hypothesis.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteCanonicalFinalOutput :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteCanonicalFinalOutput : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
Unpack the compact canonical decoded-split conclusion into the expanded existential shape
expected by the concrete final gap-output route.
-/
theorem exists_concreteDecodedSplit_of_canonicalInput
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (input : ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ) :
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
  rcases
      (concreteDecodedSplitConclusion_of_canonicalInput
        (G := G) (r := r) input).exists_form with
    ⟨leftDecoded, rightDecoded, labU, labV, hprojection, hleftMiss, hrightMiss⟩
  refine ⟨leftDecoded, rightDecoded, labU, labV, ?_, ?_, ?_⟩
  · simpa [decodedProjectionMass] using hprojection
  · simpa [leftSingletonMissMass] using hleftMiss
  · simpa [rightSingletonMissMass] using hrightMiss

/--
Concrete fixed-gap output from component completeness plus canonical decoded-split inputs.

This is the canonical version of
`concreteMixedGrassmannChosenGapOutput_withBase_of_componentCompleteness`: callers provide the
canonical decoded-split input, and this theorem performs the final unpacking internally.
-/
def concreteMixedGrassmannChosenGapOutput_withBase_of_canonicalDecodedSplit
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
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
    (hcanonical :
      ¬ p →
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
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
      exists_concreteDecodedSplit_of_canonicalInput
        (G := G) (r := r) (hcanonical hnp ℓ))

/-- Amplified concrete output from component completeness plus canonical decoded-split inputs. -/
def concreteMixedGrassmannChosenGapOutput_amplified_withBase_of_canonicalDecodedSplit
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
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
    (hcanonical :
      ¬ p →
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        ConcreteCanonicalDecodedSplitInput (G := G) (r := r)
          (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
          (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
          (projectionGame (G := G) (r := r) ιA hρ).val
          (K := K) (τP := τP) Split ℓ) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let out :=
    concreteMixedGrassmannChosenGapOutput_withBase_of_canonicalDecodedSplit
      (G := G) (r := r) hK0 hεout0 hbudget ιA hρ
      leftBaseWeight rightBaseWeight hleftBase hrightBase
      hr hs hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcompleteComponents houterSound Split hcanonical
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
