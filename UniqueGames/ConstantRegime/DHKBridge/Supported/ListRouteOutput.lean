import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.ListF2
import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.HonestCompleteness

/-!
# Supported route via the list-projection sampled game (repaired route, note §VIII.5)

This replaces the false no-subsampling additive route (`SupportedNoCaseNoSubGame`, guarded against in
`ProjectionNoSubNoGo.lean`).  It uses the **sampled** projection game `projectionGame` and the honest
normalized list-projection bound `V_P ≤ τP + (1 − τP)·listProjectionCompatibleMass` via the existing
list-route builder `mixedGrassmannChosenGapOutput_of_listProjectionWithBase`.

`supportedListRouteGapOutput` assembles the repaired auxiliary common-restriction
mixed-Grassmann game into a `LongCodeCompressedUGGapOutput p ε (1 − 3wP/16)` from the three genuine
seams:

* `hcomplete` — YES completeness;
* `houterListSound` — NO-case **binary** outer list soundness `G.ListSound NU NV sList` (the lists are
  binary because the DHK `F`-candidates are retracted via `τ`, note V′);
* `hdecoded` — the per-labeling list-projection decoded output (the τP local-decoder bound +
  endpoint noncover bounds), supplied by the DHK list-decoder on the retracted binary candidates.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedListRouteOutput

open ConstantRegime.AffineProjectionQuotientEdge

noncomputable section

local instance instFactNatPrimeTwo_supportedListRoute : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedListRoute : NeZero 2 :=
  ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
**Repaired single-instance output (note §VIII.5).** The actual common-restriction auxiliary
mixed-Grassmann game gives a constant-gap `LongCodeCompressedUGGapOutput` at base soundness
`1 − 3wP/16` from YES completeness, NO-case binary outer list soundness, and the per-labeling
list-projection decoded output. -/
def supportedListRouteGapOutput
    {p : Prop}
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    {K ε sList τP γ : ℝ} {NU NV : ℕ}
    (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hχs : binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ) (hγ : γ ≤ 1 / 4)
    (hleftOne :
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        (auxiliaryLeftCommonRestrictionGame
          (G := G) (r := r) hρ leftBaseWeight).val ℓ ≤ 1)
    (hrightOne :
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        (auxiliaryRightCommonRestrictionGame
          (G := G) (r := r) hρ rightBaseWeight).val ℓ ≤ 1)
    (hcomplete :
      p →
        ∃ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
          1 - ε <
            (auxiliaryCommonRestrictionMixedGrassmannChosenUG
              (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ)
    (houterListSound : ¬ p → G.ListSound NU NV sList)
    (hdecoded :
      ¬ p →
      ∀ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
        MixedGrassmannUG.ListProjectionDecodedOutput
          (D := D) (r := r) G
          (mixedGrassmannUGChosenWeights K
            (auxiliaryLeftCommonRestrictionGame
              (G := G) (r := r) hρ leftBaseWeight).val
            (auxiliaryRightCommonRestrictionGame
              (G := G) (r := r) hρ rightBaseWeight).val
            (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val)
          NU NV τP K ℓ) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight K / 16) :=
  mixedGrassmannChosenGapOutput_of_listProjectionWithBase
    (G := G) (r := r)
    (auxiliaryCommonRestrictionMixedGrassmannChosenUG
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight)
    (auxiliaryLeftCommonRestrictionGame
      (G := G) (r := r) hρ leftBaseWeight).val
    (auxiliaryRightCommonRestrictionGame
      (G := G) (r := r) hρ rightBaseWeight).val
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val
    hχs hK0 hτP0 hτP1 hτgap hγ hleftOne hrightOne hcomplete
    (fun ℓ =>
      auxiliaryCommonRestrictionMixedGrassmannChosenUG_value_eq_chosenWeights
        (G := G) (r := r) hK0 ιA hρ
        leftBaseWeight rightBaseWeight hleftBase hrightBase ℓ)
    houterListSound hdecoded

end

end SupportedListRouteOutput
end UniqueGames.ConstantRegime
