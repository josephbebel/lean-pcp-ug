import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.WeightsF2

/-!
# Balanced auxiliary full-atlas components

This file names the uniform half/half auxiliary full-atlas component distributions and games, then
proves their normalization and value bounds.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasBalancedInput :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasBalancedInput : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Balanced half/half auxiliary left base weight with uniform full-atlas inter/fiber samplers. -/
def auxiliaryLeftFullAtlasHalfBaseWeight
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)] :
    AuxiliaryLeftConsistencyBaseEdge G r → NNReal :=
  auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
    auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
    (auxiliaryLeftFullAtlasInterWeight (G := G) (r := r))
    (auxiliaryLeftFullAtlasFiberWeight (G := G) (r := r))

/-- Balanced half/half auxiliary right base weight with uniform full-atlas inter/fiber samplers. -/
def auxiliaryRightFullAtlasHalfBaseWeight
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)] :
    AuxiliaryRightConsistencyBaseEdge G r → NNReal :=
  auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
    auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
    (auxiliaryRightFullAtlasInterWeight (G := G) (r := r))
    (auxiliaryRightFullAtlasFiberWeight (G := G) (r := r))

/-- Auxiliary left consistency game for the balanced full-atlas sampler. -/
def auxiliaryLeftFullAtlasHalfConsistencyGame
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (LeftConsistencyEdge
        (ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r)) :=
  auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
    (auxiliaryLeftFullAtlasHalfBaseWeight (G := G) (r := r))

/-- Auxiliary right consistency game for the balanced full-atlas sampler. -/
def auxiliaryRightFullAtlasHalfConsistencyGame
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (RightConsistencyEdge
        (ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r)) :=
  auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
    (auxiliaryRightFullAtlasHalfBaseWeight (G := G) (r := r))

theorem auxiliaryLeftFullAtlasHalfBaseWeight_sum_eq_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)] :
    (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
        (auxiliaryLeftFullAtlasHalfBaseWeight (G := G) (r := r) e : ℝ)) = 1 := by
  simpa [auxiliaryLeftFullAtlasHalfBaseWeight] using
    auxiliaryLeftFullAtlasUniformBaseWeight_sum_eq_one
    (G := G) (r := r)
    auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
    auxiliaryFullAtlasHalfWeight_sum

theorem auxiliaryRightFullAtlasHalfBaseWeight_sum_eq_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)] :
    (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
        (auxiliaryRightFullAtlasHalfBaseWeight (G := G) (r := r) e : ℝ)) = 1 := by
  simpa [auxiliaryRightFullAtlasHalfBaseWeight] using
    auxiliaryRightFullAtlasUniformBaseWeight_sum_eq_one
    (G := G) (r := r)
    auxiliaryFullAtlasHalfWeight auxiliaryFullAtlasHalfWeight
    auxiliaryFullAtlasHalfWeight_sum

theorem auxiliaryLeftFullAtlasHalfConsistencyGame_tot_eq_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((auxiliaryLeftFullAtlasHalfConsistencyGame (G := G) (r := r) ιA hρ).tot : ℝ) = 1 := by
  exact auxiliaryLeftConsistencyGame_tot_eq_one
    (G := G) (r := r) ιA hρ
    (auxiliaryLeftFullAtlasHalfBaseWeight (G := G) (r := r))
    (auxiliaryLeftFullAtlasHalfBaseWeight_sum_eq_one (G := G) (r := r))

theorem auxiliaryRightFullAtlasHalfConsistencyGame_tot_eq_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((auxiliaryRightFullAtlasHalfConsistencyGame (G := G) (r := r) ιA hρ).tot : ℝ) = 1 := by
  exact auxiliaryRightConsistencyGame_tot_eq_one
    (G := G) (r := r) ιA hρ
    (auxiliaryRightFullAtlasHalfBaseWeight (G := G) (r := r))
    (auxiliaryRightFullAtlasHalfBaseWeight_sum_eq_one (G := G) (r := r))

theorem auxiliaryLeftFullAtlasHalfConsistencyGame_val_le_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Nonempty (G.U × FullAtlasInterPair G.a r)]
    [Nonempty (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryLeftFullAtlasHalfConsistencyGame (G := G) (r := r) ιA hρ).val ℓ ≤ 1 := by
  exact ug_val_le_one_of_tot_eq_one
    (auxiliaryLeftFullAtlasHalfConsistencyGame (G := G) (r := r) ιA hρ)
    (auxiliaryLeftFullAtlasHalfConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ)
    ℓ

theorem auxiliaryRightFullAtlasHalfConsistencyGame_val_le_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    [Nonempty (G.V × FullAtlasInterPair G.b r)]
    [Nonempty (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryRightFullAtlasHalfConsistencyGame (G := G) (r := r) ιA hρ).val ℓ ≤ 1 := by
  exact ug_val_le_one_of_tot_eq_one
    (auxiliaryRightFullAtlasHalfConsistencyGame (G := G) (r := r) ιA hρ)
    (auxiliaryRightFullAtlasHalfConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ)
    ℓ

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
