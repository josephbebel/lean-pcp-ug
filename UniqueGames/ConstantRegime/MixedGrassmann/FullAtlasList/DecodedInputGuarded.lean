import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.ThresholdBoundsGuarded

/-!
# `AuxiliaryFullAtlasListDecodedInput` from the guarded folded decoder

The constructor combines guarded candidate lists with the five projection and consistency
threshold bounds from `ThresholdBoundsGuarded`, using the canonical auxiliary consistency split.
Adding a default label makes every candidate list nonempty and increases the size bound from
`M` to `M + 1`. Full-atlas cover selection is a separate input to `ListProjectionDecodedOutput`.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_listInputGuarded : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_listInputGuarded : NeZero 2 := ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- The guarded folded decoder over the projection edges, used for the shared candidate lists. -/
private def guardedProjDecoder
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ) :
    SmallLocalPairListDecoder (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r) :=
  Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1

/--
**The per-`ℓ` list-decoded input from the guarded folded decoder.**  Uses the default-augmented
guarded lists (nonempty) and the proven no-`hpoint` threshold bounds, over the canonical auxiliary
consistency split. -/
def auxiliaryFullAtlasListDecodedInput_ofGuarded
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (K : ℝ)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (default : SmallLabelSpace 2 r)
    (αLi αLf αRi αRf : NNReal)
    (leftInterWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (leftFiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (rightInterWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (rightFiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hleftα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hrightα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (hleftInter : (∑ e : G.U × FullAtlasInterPair G.a r, (leftInterWeight e : ℝ)) = 1)
    (hleftFiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (leftFiberWeight e : ℝ)) = 1)
    (hrightInter : (∑ e : G.V × FullAtlasInterPair G.b r, (rightInterWeight e : ℝ)) = 1)
    (hrightFiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (rightFiberWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    AuxiliaryFullAtlasListDecodedInput (G := G) (r := r)
      (K := K)
      (τP := (guardedProjDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross).tau)
      (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf leftInterWeight leftFiberWeight)).val
      (auxiliaryRightConsistencyGame (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf rightInterWeight rightFiberWeight)).val
      (auxiliaryProjectionGame (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val
      (auxiliaryFullAtlasMixedGrassmannConsistencySplit (G := G) (r := r) K ιA ⟨hρ0, hρ1⟩
        αLi αLf αRi αRf leftInterWeight leftFiberWeight rightInterWeight rightFiberWeight
        hleftα hrightα hleftInter hleftFiber hrightInter hrightFiber)
      ℓ where
  lists := auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault (G := G) (r := r) ιA
    (guardedProjDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross) default ℓ
  M := (guardedProjDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross).M + 1
  M_pos := Nat.succ_pos _
  list_nonempty := fun patch =>
    auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault_nonempty (G := G) (r := r) ιA
      (guardedProjDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross) default ℓ patch
  card_le := fun patch =>
    auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault_card_le (G := G) (r := r) ιA
      (guardedProjDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross) default ℓ patch
  projection :=
    auxiliaryProjectionFixedThresholdMassBound_guarded (G := G) (r := r) ιA hρ0 hρ1 Dcross ℓ
  leftInter :=
    auxiliaryLeftInterThresholdMassBound_guarded (G := G) (r := r) ιA hρ0 hρ1
      leftInterWeight hleftInter Dcross ℓ
  leftFiber :=
    auxiliaryLeftFiberThresholdMassBound_guarded (G := G) (r := r) ιA hρ0 hρ1
      leftFiberWeight hleftFiber Dcross ℓ
  rightInter :=
    auxiliaryRightInterThresholdMassBound_guarded (G := G) (r := r) ιA hρ0 hρ1
      rightInterWeight hrightInter Dcross ℓ
  rightFiber :=
    auxiliaryRightFiberThresholdMassBound_guarded (G := G) (r := r) ιA hρ0 hρ1
      rightFiberWeight hrightFiber Dcross ℓ

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
