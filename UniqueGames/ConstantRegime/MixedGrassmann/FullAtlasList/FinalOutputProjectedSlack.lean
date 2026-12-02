import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.NativeGamesF2
import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.ListSlackF2

/-!
# Auxiliary full-atlas list-valued final output with projected cover slack

This is the asymmetric-budget endpoint for the cover-style full-atlas list theorem.  The left and
right endpoint cover errors are supplied after projection transfer as `σL` and `σR`, and the final
budget is

`σL + σR + binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasListFinalOutputProjectedSlack :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasListFinalOutputProjectedSlack :
    NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
Fixed-gap output for the auxiliary full-atlas native game using list-valued projection decoding
with projected endpoint cover slack.
-/
def auxiliaryFullAtlasChosenGapOutput_withBase_of_listProjectionProjectedSlack
    {p : Prop}
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {NU NV : ℕ} {K ε εout εloc σL σR sList τP γ ρ : ℝ}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hχs : σL + σR + binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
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
    (houterListSound :
      ¬ p → G.ListSound NU NV sList)
    (hdecoded :
      ¬ p →
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        MixedGrassmannUG.ListProjectionDecodedOutputWithSlack
          (D := D) (r := r)
          G
          (mixedGrassmannUGChosenWeights K
            (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
            (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
            (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val)
          NU NV τP K σL σR ℓ) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) :=
  mixedGrassmannChosenGapOutput_of_listProjectionWithSlackWithBase
    (G := G) (r := r)
    (auxiliaryNativeMixedGrassmannChosenUG
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight)
    (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
    (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val
    hχs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne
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
    houterListSound hdecoded

/-- Amplified auxiliary output from list-valued decoding with projected endpoint cover slack. -/
def auxiliaryFullAtlasChosenGapOutput_amplified_withBase_of_listProjectionProjectedSlack
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {p : Prop}
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {NU NV : ℕ} {K ε εout εloc δ σL σR sList τP γ ρ : ℝ}
    (hδ : 0 < δ)
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hχs : σL + σR + binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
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
    (houterListSound :
      ¬ p → G.ListSound NU NV sList)
    (hdecoded :
      ¬ p →
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        MixedGrassmannUG.ListProjectionDecodedOutputWithSlack
          (D := D) (r := r)
          G
          (mixedGrassmannUGChosenWeights K
            (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
            (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
            (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val)
          NU NV τP K σL σR ℓ) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let out :=
    auxiliaryFullAtlasChosenGapOutput_withBase_of_listProjectionProjectedSlack
      (G := G) (r := r) hK0 hεout0 hbudget ιA hρ
      leftBaseWeight rightBaseWeight hleftBase hrightBase
      hχs hτP0 hτP1 hτgap hγ hleftOne hrightOne
      hcompleteComponents houterListSound hdecoded
  mixedGrassmannChosenGapOutput_amplify hPR (K := K) hK0 hδ out

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
