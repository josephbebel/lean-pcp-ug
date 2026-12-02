import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.NativeFinalF2
import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.SplitF2

/-!
# Concrete native mixed-Grassmann gap output

This file specializes the final split-derived route to the concrete native mixed-Grassmann game.
The only remaining sampler-specific input is the decoded split theorem: decoded quotient values
and singleton labels whose left/right miss masses are controlled by the concrete consistency
deficits.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteGapOutput :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteGapOutput : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
Concrete fixed-gap output from split-derived singleton miss bounds.

The hypotheses are exactly the concrete native game data plus the final decoded split.  This is
the endpoint to call after the staged inter sampler and representative aggregation have produced
the left/right singleton miss inequalities.
-/
def concreteMixedGrassmannChosenGapOutput_of_representativeSplitHitsWithBase
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    {K ε s τP γ ρ : ℝ}
    (hK0 : 0 ≤ K)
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
    (hcomplete :
      p →
        ∃ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
          1 - ε <
            (concreteNativeMixedGrassmannChosenUG
              (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ¬ p →
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ labU : G.LeftLabeling,
        ∃ labV : G.RightLabeling,
          (projectionGame (G := G) (r := r) ιA hρ).val ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (uniformEdgeWeight (G := G) (r := r))
                  (singletonProjectionCompatible leftDecoded rightDecoded)
            ∧
          CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonLeftMiss leftDecoded labU)
            ≤ K * (1 -
              (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonRightMiss rightDecoded labV)
            ≤ K * (1 -
              (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ)) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) :=
  mixedGrassmannChosenGapOutput_of_representativeSplitHitsWithBase
    (G := G) (r := r)
    (concreteNativeMixedGrassmannChosenUG
      (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight)
    (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
    (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
    (projectionGame (G := G) (r := r) ιA hρ).val
    hr hs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne hcomplete
    (fun ℓ =>
      nativeMixedGrassmannUG_value_eq_chosenWeights_concrete
        (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight
        hleftBase hrightBase ℓ)
    houterSound hdecoded

/-- Concrete amplified output from split-derived singleton miss bounds. -/
def concreteMixedGrassmannChosenGapOutput_amplified_of_representativeSplitHitsWithBase
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    {K ε δ s τP γ ρ : ℝ}
    (hδ : 0 < δ)
    (hK0 : 0 ≤ K)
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
    (hcomplete :
      p →
        ∃ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
          1 - ε <
            (concreteNativeMixedGrassmannChosenUG
              (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ)
    (houterSound :
      ¬ p → ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ¬ p →
      ∀ ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ labU : G.LeftLabeling,
        ∃ labV : G.RightLabeling,
          (projectionGame (G := G) (r := r) ιA hρ).val ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (uniformEdgeWeight (G := G) (r := r))
                  (singletonProjectionCompatible leftDecoded rightDecoded)
            ∧
          CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonLeftMiss leftDecoded labU)
            ≤ K * (1 -
              (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonRightMiss rightDecoded labV)
            ≤ K * (1 -
              (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ)) :
    LongCodeCompressedUGGapOutput p ε δ :=
  mixedGrassmannChosenGapOutput_amplified_of_representativeSplitHitsWithBase
    hPR
    (G := G) (r := r)
    (concreteNativeMixedGrassmannChosenUG
      (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight)
    hδ
    (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
    (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
    (projectionGame (G := G) (r := r) ιA hρ).val
    hr hs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne hcomplete
    (fun ℓ =>
      nativeMixedGrassmannUG_value_eq_chosenWeights_concrete
        (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight
        hleftBase hrightBase ℓ)
    houterSound hdecoded

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
