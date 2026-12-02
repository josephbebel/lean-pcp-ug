import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.ConsistencyValueGuarded
import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Selection

/-!
# Threshold mass bounds for the guarded folded decoder

The five component value bounds give a `FixedThresholdMassBound` for projection and a
`ThresholdMassBound` for each consistency surface. In each case the mass is the corresponding
list-compatible mass and the threshold is the guarded decoder's `τ < 1`. These bounds supply
the projection and consistency fields of `AuxiliaryFullAtlasListDecodedInput`.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_thrGuarded : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_thrGuarded : NeZero 2 := ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Projection `FixedThresholdMassBound` field from the guarded no-`hpoint` value bound. -/
def auxiliaryProjectionFixedThresholdMassBound_guarded
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    FixedThresholdMassBound
      ((auxiliaryProjectionGame (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ)
      (Dcross.toGuardedSmallLocalPairListDecoder
        (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r))
        hρ0 hρ1).tau where
  tau_lt_one := (Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r))
    hρ0 hρ1).tau_lt_one
  mass := auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
    (Dcross.toGuardedSmallLocalPairListDecoder
      (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r))
      hρ0 hρ1) ℓ
  value_le :=
    auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass_guarded
      (G := G) (r := r) ιA hρ0 hρ1 Dcross ℓ

/-- Left-inter `ThresholdMassBound` field from the guarded no-`hpoint` value bound. -/
def auxiliaryLeftInterThresholdMassBound_guarded
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (hinter : (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ThresholdMassBound
      (auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight ℓ) where
  tau := (Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryLeftInterConsistencySubedge G r => Equiv.refl (SmallLabelSpace 2 r))
    hρ0 hρ1).tau
  fixed :=
    { tau_lt_one := (Dcross.toGuardedSmallLocalPairListDecoder
        (theta := fun _ : AuxiliaryLeftInterConsistencySubedge G r =>
          Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau_lt_one
      mass := auxiliaryLeftInterListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight
        (Dcross.toGuardedSmallLocalPairListDecoder
          (theta := fun _ : AuxiliaryLeftInterConsistencySubedge G r =>
            Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ
      value_le :=
        auxiliaryLeftInterConsistencyValue_le_tau_add_listCompatibleMass_guarded
          (G := G) (r := r) ιA hρ0 hρ1 interWeight hinter Dcross ℓ }

/-- Left-fiber `ThresholdMassBound` field from the guarded no-`hpoint` value bound. -/
def auxiliaryLeftFiberThresholdMassBound_guarded
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hfiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ThresholdMassBound
      (auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight ℓ) where
  tau := (Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryLeftFiberConsistencySubedge G r => Equiv.refl (SmallLabelSpace 2 r))
    hρ0 hρ1).tau
  fixed :=
    { tau_lt_one := (Dcross.toGuardedSmallLocalPairListDecoder
        (theta := fun _ : AuxiliaryLeftFiberConsistencySubedge G r =>
          Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau_lt_one
      mass := auxiliaryLeftFiberListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight
        (Dcross.toGuardedSmallLocalPairListDecoder
          (theta := fun _ : AuxiliaryLeftFiberConsistencySubedge G r =>
            Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ
      value_le :=
        auxiliaryLeftFiberConsistencyValue_le_tau_add_listCompatibleMass_guarded
          (G := G) (r := r) ιA hρ0 hρ1 fiberWeight hfiber Dcross ℓ }

/-- Right-inter `ThresholdMassBound` field from the guarded no-`hpoint` value bound. -/
def auxiliaryRightInterThresholdMassBound_guarded
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (hinter : (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ThresholdMassBound
      (auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight ℓ) where
  tau := (Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryRightInterConsistencySubedge G r => Equiv.refl (SmallLabelSpace 2 r))
    hρ0 hρ1).tau
  fixed :=
    { tau_lt_one := (Dcross.toGuardedSmallLocalPairListDecoder
        (theta := fun _ : AuxiliaryRightInterConsistencySubedge G r =>
          Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau_lt_one
      mass := auxiliaryRightInterListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight
        (Dcross.toGuardedSmallLocalPairListDecoder
          (theta := fun _ : AuxiliaryRightInterConsistencySubedge G r =>
            Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ
      value_le :=
        auxiliaryRightInterConsistencyValue_le_tau_add_listCompatibleMass_guarded
          (G := G) (r := r) ιA hρ0 hρ1 interWeight hinter Dcross ℓ }

/-- Right-fiber `ThresholdMassBound` field from the guarded no-`hpoint` value bound. -/
def auxiliaryRightFiberThresholdMassBound_guarded
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hfiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ThresholdMassBound
      (auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight ℓ) where
  tau := (Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryRightFiberConsistencySubedge G r => Equiv.refl (SmallLabelSpace 2 r))
    hρ0 hρ1).tau
  fixed :=
    { tau_lt_one := (Dcross.toGuardedSmallLocalPairListDecoder
        (theta := fun _ : AuxiliaryRightFiberConsistencySubedge G r =>
          Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau_lt_one
      mass := auxiliaryRightFiberListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight
        (Dcross.toGuardedSmallLocalPairListDecoder
          (theta := fun _ : AuxiliaryRightFiberConsistencySubedge G r =>
            Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ
      value_le :=
        auxiliaryRightFiberConsistencyValue_le_tau_add_listCompatibleMass_guarded
          (G := G) (r := r) ιA hρ0 hρ1 fiberWeight hfiber Dcross ℓ }

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
