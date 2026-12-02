import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.ComponentGamesF2

/-!
# Concrete native mixed-Grassmann game facade

This file connects the concrete component games from
`LongCodeVerifierCompressedQaryMixedGrassmannConcreteComponentGamesF2` to the existing native
chosen-weight mixed Unique Games packaging.  The component base distributions remain parameters;
their normalization hypotheses are exactly what the later staged inter/fiber sampler
instantiations must prove.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteNativeFinal :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteNativeFinal : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Chosen-weight native mixed game assembled from the concrete component games. -/
def concreteNativeMixedGrassmannChosenUG
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    (K : ℝ) (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (MixedGrassmannEdge
        (LeftConsistencySampledEdge G r)
        (RightConsistencySampledEdge G r)
        (ProjectionSampledEdge G r)) :=
  nativeMixedGrassmannChosenUG K hK0
    (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight)
    (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight)
    (projectionGame (G := G) (r := r) ιA hρ)

/--
Concrete native value bridge.  Once the left/right base distributions are normalized, the native
`Games.Unique.UG` value is exactly the chosen-weight mixed value of the three concrete components.
-/
theorem nativeMixedGrassmannUG_value_eq_chosenWeights_concrete
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    {K : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : LeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase : (∑ e : RightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    (concreteNativeMixedGrassmannChosenUG
        (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ =
      (mixedGrassmannUGChosenWeights K
        (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
        (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
        (projectionGame (G := G) (r := r) ιA hρ).val).value ℓ := by
  exact nativeMixedGrassmannChosenUG_value_eq_chosenWeights
    (K := K)
    (leftGame := leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight)
    (rightGame := rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight)
    (projectionGame := projectionGame (G := G) (r := r) ιA hρ)
    hK0
    (leftConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ leftBaseWeight hleftBase)
    (rightConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ rightBaseWeight hrightBase)
    (projectionGame_tot_eq_one (G := G) (r := r) ιA hρ)
    ℓ

/--
Concrete native completeness bridge.  Component completeness for one labeling implies the strict
chosen-weight native mixed-game completeness required by the final output route.
-/
theorem nativeMixedGrassmannUG_completeness_concrete
    [Fintype (LeftConsistencyBaseEdge G r)]
    [Fintype (RightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    {K ε εout εloc : ℝ}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : RightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : LeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase : (∑ e : RightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel)
    (hleft :
      1 - εloc ≤
        (leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val ℓ)
    (hright :
      1 - εloc ≤
        (rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val ℓ)
    (hprojection :
      1 - (εout + εloc) ≤
        (projectionGame (G := G) (r := r) ιA hρ).val ℓ) :
    1 - ε <
      (concreteNativeMixedGrassmannChosenUG
        (G := G) (r := r) K hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ := by
  exact nativeMixedGrassmannChosenUG_completeness
    (K := K)
    (leftGame := leftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight)
    (rightGame := rightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight)
    (projectionGame := projectionGame (G := G) (r := r) ιA hρ)
    hK0 hεout0 hbudget
    (leftConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ leftBaseWeight hleftBase)
    (rightConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ rightBaseWeight hrightBase)
    (projectionGame_tot_eq_one (G := G) (r := r) ιA hρ)
    ℓ hleft hright hprojection

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
