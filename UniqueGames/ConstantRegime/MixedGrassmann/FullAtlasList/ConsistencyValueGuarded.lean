import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.ProjectionValueGuarded

/-!
# Consistency value bounds for the guarded folded decoder

For each of the four consistency surfaces (`leftInter`, `leftFiber`, `rightInter`, `rightFiber`),
normalized nonnegative base weights and a useful folded cross decoder give
`V ≤ τ + (1 − τ)·listCompatibleMass` when `0 ≤ ρ ≤ 1`.
The consistency equation and the base-dependent patch maps identify averaged satisfaction with
the guarded decoder's cross-acceptance, using the aggregate identities in `ProjectionBridge`.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_consGuarded : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_consGuarded : NeZero 2 := ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Left-inter consistency value bound for the guarded folded decoder. -/
theorem auxiliaryLeftInterConsistencyValue_le_tau_add_listCompatibleMass_guarded
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (hinter : (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight ℓ
      ≤ (Dcross.toGuardedSmallLocalPairListDecoder
            (theta := fun _ : AuxiliaryLeftInterConsistencySubedge G r =>
              Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau
        + (1 - (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryLeftInterConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau) *
          auxiliaryLeftInterListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight
            (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryLeftInterConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ := by
  set Dloc := Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryLeftInterConsistencySubedge G r =>
      Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1 with hDloc
  rw [show auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight ℓ
        = CompatibleEdgeMass.weightedMass
            (consistencySubsampledWeight (r := r) ιA ⟨hρ0, hρ1⟩ interWeight)
            (auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ) from rfl,
    consistencySubsampled_weightedMass_eq_compressedValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
      interWeight
      (fun base => auxiliaryLeftInterSampledSrcPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (fun base => auxiliaryLeftInterSampledTgtPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
      (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r))
      Dloc ℓ (auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ)
      (fun _ => Iff.rfl)
      (fun base srcRaw noise => by
        rw [hDloc, UsefulLocalCrossPairDecoder.toGuarded_localValue_of_folded Dcross _ hρ0 hρ1
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)]
        rfl)]
  exact auxiliaryLeftInterFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight hinter Dloc ℓ

/-- Left-fiber consistency value bound for the guarded folded decoder. -/
theorem auxiliaryLeftFiberConsistencyValue_le_tau_add_listCompatibleMass_guarded
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hfiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight ℓ
      ≤ (Dcross.toGuardedSmallLocalPairListDecoder
            (theta := fun _ : AuxiliaryLeftFiberConsistencySubedge G r =>
              Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau
        + (1 - (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryLeftFiberConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau) *
          auxiliaryLeftFiberListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight
            (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryLeftFiberConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ := by
  set Dloc := Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryLeftFiberConsistencySubedge G r =>
      Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1 with hDloc
  rw [show auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight ℓ
        = CompatibleEdgeMass.weightedMass
            (consistencySubsampledWeight (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight)
            (auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ) from rfl,
    consistencySubsampled_weightedMass_eq_compressedValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
      fiberWeight
      (fun base => auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (fun base => auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
      (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r))
      Dloc ℓ (auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ)
      (fun _ => Iff.rfl)
      (fun base srcRaw noise => by
        rw [hDloc, UsefulLocalCrossPairDecoder.toGuarded_localValue_of_folded Dcross _ hρ0 hρ1
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)]
        rfl)]
  exact auxiliaryLeftFiberFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight hfiber Dloc ℓ

/-- Right-inter consistency value bound for the guarded folded decoder. -/
theorem auxiliaryRightInterConsistencyValue_le_tau_add_listCompatibleMass_guarded
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (hinter : (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight ℓ
      ≤ (Dcross.toGuardedSmallLocalPairListDecoder
            (theta := fun _ : AuxiliaryRightInterConsistencySubedge G r =>
              Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau
        + (1 - (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryRightInterConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau) *
          auxiliaryRightInterListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight
            (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryRightInterConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ := by
  set Dloc := Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryRightInterConsistencySubedge G r =>
      Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1 with hDloc
  rw [show auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight ℓ
        = CompatibleEdgeMass.weightedMass
            (consistencySubsampledWeight (r := r) ιA ⟨hρ0, hρ1⟩ interWeight)
            (auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ) from rfl,
    consistencySubsampled_weightedMass_eq_compressedValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
      interWeight
      (fun base => auxiliaryRightInterSampledSrcPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (fun base => auxiliaryRightInterSampledTgtPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
      (auxiliaryRightInterSampledTgtPatch (G := G) (r := r))
      Dloc ℓ (auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ)
      (fun _ => Iff.rfl)
      (fun base srcRaw noise => by
        rw [hDloc, UsefulLocalCrossPairDecoder.toGuarded_localValue_of_folded Dcross _ hρ0 hρ1
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)]
        rfl)]
  exact auxiliaryRightInterFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ interWeight hinter Dloc ℓ

/-- Right-fiber consistency value bound for the guarded folded decoder. -/
theorem auxiliaryRightFiberConsistencyValue_le_tau_add_listCompatibleMass_guarded
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hfiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight ℓ
      ≤ (Dcross.toGuardedSmallLocalPairListDecoder
            (theta := fun _ : AuxiliaryRightFiberConsistencySubedge G r =>
              Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau
        + (1 - (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryRightFiberConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).tau) *
          auxiliaryRightFiberListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight
            (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : AuxiliaryRightFiberConsistencySubedge G r =>
                Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1) ℓ := by
  set Dloc := Dcross.toGuardedSmallLocalPairListDecoder
    (theta := fun _ : AuxiliaryRightFiberConsistencySubedge G r =>
      Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1 with hDloc
  rw [show auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight ℓ
        = CompatibleEdgeMass.weightedMass
            (consistencySubsampledWeight (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight)
            (auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ) from rfl,
    consistencySubsampled_weightedMass_eq_compressedValue (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
      fiberWeight
      (fun base => auxiliaryRightFiberSampledSrcPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (fun base => auxiliaryRightFiberSampledTgtPatch (G := G) (r := r)
        { base := base, srcRaw := 0, noise := 0 })
      (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
      (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r))
      Dloc ℓ (auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ)
      (fun _ => Iff.rfl)
      (fun base srcRaw noise => by
        rw [hDloc, UsefulLocalCrossPairDecoder.toGuarded_localValue_of_folded Dcross _ hρ0 hρ1
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)
          (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)]
        rfl)]
  exact auxiliaryRightFiberFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ fiberWeight hfiber Dloc ℓ

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
