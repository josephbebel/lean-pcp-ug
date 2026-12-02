import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.ProjectionBridge
import UniqueGames.ConstantRegime.CompressedQary.Local.FoldedGuardedPairDecoder

/-!
# Discharging `hconst` for the guarded folded decoder (projection surface)

`auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass` (no `hpoint`) takes a single hypothesis
`hconst`: the decoder's folded local value on the projection patch tables is the identity-transport
cross-acceptance.  For the **guarded folded decoder**
`UsefulLocalCrossPairDecoder.toGuardedSmallLocalPairListDecoder D (fun _ => Equiv.refl) …` this is
immediate: `toGuarded_localValue_of_folded` rewrites the local value to
`localQuotientCrossAcceptance ιA (theta e) ρ` on folded tables, `theta e = Equiv.refl`, the projection
patch tables are folded, and the patch maps depend only on the base (so the base-representative tables
coincide definitionally).

This file discharges `hconst` and packages the no-`hpoint` projection value bound for the guarded
decoder with **no** extra hypotheses.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_projGuarded : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_projGuarded : NeZero 2 := ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- The guarded folded decoder with identity transport satisfies the projection `hconst` property. -/
theorem auxiliaryProjectionGuarded_hconst
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (base : AffineProjectionQuotientEdge G r) (srcRaw noise : SmallQuery 2 r) :
    (Dcross.toGuardedSmallLocalPairListDecoder
        (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r)) hρ0 hρ1).localValue
        { base := base, srcRaw := srcRaw, noise := noise }
        (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
          (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
            { base := base, srcRaw := srcRaw, noise := noise }))
        (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
          (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
            { base := base, srcRaw := srcRaw, noise := noise }))
      = localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
          (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
              (baseRepEdge (G := G) (r := r) base)))
          (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
              (baseRepEdge (G := G) (r := r) base))) := by
  rw [UsefulLocalCrossPairDecoder.toGuarded_localValue_of_folded Dcross _ hρ0 hρ1
    (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)
    (auxiliaryPatchFoldedLongCodeTable_folded (G := G) (r := r) ιA ℓ _)]
  rfl

/-- **No-`hpoint` projection value bound for the guarded folded decoder** (no extra hypotheses).
`V_P ≤ τ + (1 − τ)·listCompatibleMass`, with `τ = Dcross.τ`. -/
theorem auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass_guarded
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryProjectionGame (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
      ≤ (Dcross.toGuardedSmallLocalPairListDecoder
            (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r))
            hρ0 hρ1).tau
        + (1 - (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r))
              hρ0 hρ1).tau) *
          auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
            (Dcross.toGuardedSmallLocalPairListDecoder
              (theta := fun _ : ProjectionSampledEdge G r => Equiv.refl (SmallLabelSpace 2 r))
              hρ0 hρ1) ℓ :=
  auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ _ ℓ
    (fun base srcRaw noise =>
      auxiliaryProjectionGuarded_hconst (G := G) (r := r) ιA hρ0 hρ1 Dcross ℓ base srcRaw noise)

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
