import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.NativeGamesF2
import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.FinalOutputF2

/-!
# Auxiliary full-atlas native final output

This file connects the auxiliary full-atlas native component games to the generic final
mixed-Grassmann route.  Unlike the concrete final-output bridge, this endpoint uses the auxiliary
vertex type itself, so the decoded-split input lives on the same full-atlas surface as the
component games.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasNativeFinalOutput :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasNativeFinalOutput : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
Fixed-gap output for the auxiliary full-atlas native game.

The hypothesis `hauxiliary` supplies, for every labeling in the NO case, the
full-atlas endpoint inputs and the four averaged component lower bounds packaged as
`AuxiliaryFullAtlasCanonicalDecodedSplitInput`.
-/
def auxiliaryFullAtlasChosenGapOutput_withBase_of_componentCompleteness
    {p : Prop}
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {K ε εout εloc s τP γ ρ : ℝ}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne :
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ≤ 1)
    (hrightOne :
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ≤ 1)
    (hcompleteComponents :
      p →
        ∃ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
          1 - εloc ≤
              (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ∧
          1 - εloc ≤
              (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ∧
          1 - (εout + εloc) ≤
              (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (Split :
      (mixedGrassmannUGChosenWeights K
        (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
        (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
        (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit)
    (hauxiliary :
      ¬ p →
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        AuxiliaryFullAtlasCanonicalDecodedSplitInput (G := G) (r := r)
          (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
          (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
          (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val
          (K := K) (τP := τP) Split ℓ) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) :=
  mixedGrassmannChosenGapOutput_of_representativeSplitHitsWithBase
    (G := G) (r := r)
    (auxiliaryNativeMixedGrassmannChosenUG
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight)
    (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
    (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val
    hr hs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne
    (by
      intro hp
      rcases hcompleteComponents hp with ⟨ℓ, hleft, hright, hprojection⟩
      refine ⟨ℓ, ?_⟩
      exact nativeMixedGrassmannChosenUG_completeness
        (hK0 := hK0) (hεout0 := hεout0) (hbudget := hbudget)
        (hleftTot := auxiliaryLeftConsistencyGame_tot_eq_one
          (G := G) (r := r) ιA hρ leftBaseWeight hleftBase)
        (hrightTot := auxiliaryRightConsistencyGame_tot_eq_one
          (G := G) (r := r) ιA hρ rightBaseWeight hrightBase)
        (hprojectionTot := auxiliaryProjectionGame_tot_eq_one
          (G := G) (r := r) ιA hρ)
        ℓ hleft hright hprojection)
    (fun ℓ =>
      auxiliaryNativeMixedGrassmannChosenUG_value_eq_chosenWeights
        (G := G) (r := r) hK0 ιA hρ
        leftBaseWeight rightBaseWeight hleftBase hrightBase ℓ)
    houterSound
    (fun hnp ℓ =>
      exists_concreteDecodedSplit_of_auxiliaryFullAtlasCanonicalInput
        (G := G) (r := r) (input := hauxiliary hnp ℓ)
        (hleftOne ℓ) (hrightOne ℓ))

/-- Amplified output for the auxiliary full-atlas native game. -/
def auxiliaryFullAtlasChosenGapOutput_amplified_withBase_of_componentCompleteness
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {K ε εout εloc δ s τP γ ρ : ℝ}
    (hδ : 0 < δ)
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne :
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ≤ 1)
    (hrightOne :
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ≤ 1)
    (hcompleteComponents :
      p →
        ∃ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
          1 - εloc ≤
              (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ ∧
          1 - εloc ≤
              (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ ∧
          1 - (εout + εloc) ≤
              (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (Split :
      (mixedGrassmannUGChosenWeights K
        (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
        (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
        (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit)
    (hauxiliary :
      ¬ p →
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        AuxiliaryFullAtlasCanonicalDecodedSplitInput (G := G) (r := r)
          (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
          (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
          (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val
          (K := K) (τP := τP) Split ℓ) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let out :=
    auxiliaryFullAtlasChosenGapOutput_withBase_of_componentCompleteness
      (G := G) (r := r) hK0 hεout0 hbudget ιA hρ
      leftBaseWeight rightBaseWeight hleftBase hrightBase
      hr hs hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcompleteComponents houterSound Split hauxiliary
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
