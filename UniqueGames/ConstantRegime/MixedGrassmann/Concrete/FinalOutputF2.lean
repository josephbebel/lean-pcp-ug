import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.GapOutputF2

/-!
# Concrete native mixed-Grassmann final output

This file closes the final composition layer that is independent of the remaining
sampler construction: component completeness for one native labeling is converted into the
strict completeness hypothesis consumed by the concrete gap-output endpoint.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteFinalOutput :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteFinalOutput : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
Concrete fixed-gap output from component completeness plus split-derived singleton miss bounds.

The YES-side hypothesis is stated at the three component games: left and right
consistency lose at most `εloc`, and projection loses at most
`εout + εloc`.  The theorem packages this into the strict native mixed-game completeness needed
by the final constant-gap soundness endpoint.
-/
def concreteMixedGrassmannChosenGapOutput_withBase_of_componentCompleteness
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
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
  concreteMixedGrassmannChosenGapOutput_of_representativeSplitHitsWithBase
    (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight hleftBase hrightBase
    hr hs hτP0 hτP1 hτgap hγ hleftOne hrightOne
    (by
      intro hp
      rcases hcompleteComponents hp with ⟨ℓ, hleft, hright, hprojection⟩
      refine ⟨ℓ, ?_⟩
      exact nativeMixedGrassmannUG_completeness_concrete
        (G := G) (r := r) hK0 hεout0 hbudget ιA hρ
        leftBaseWeight rightBaseWeight hleftBase hrightBase ℓ
        hleft hright hprojection)
    houterSound hdecoded

/--
Concrete amplified output from component completeness plus split-derived singleton miss bounds.

This is the same construction as
`concreteMixedGrassmannChosenGapOutput_withBase_of_componentCompleteness`, followed by the native
Unique-Games parallel-repetition interface.
-/
def concreteMixedGrassmannChosenGapOutput_amplified_withBase_of_componentCompleteness
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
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
  let out :=
    concreteMixedGrassmannChosenGapOutput_withBase_of_componentCompleteness
      (G := G) (r := r) hK0 hεout0 hbudget ιA hρ
      leftBaseWeight rightBaseWeight hleftBase hrightBase
      hr hs hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcompleteComponents houterSound hdecoded
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
