import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.RestrictionComponentSplitF2

/-!
# Local soundness on dependent common-restriction cubes

The repaired consistency games test each patch pair on its actual common functional label space.
This module proves that the induced endpoint tables remain folded and applies the generic
cross-acceptance pair-list theorem at the edge-dependent common-label cardinality.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_auxiliaryCommonRestrictionLocalSoundness :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_auxiliaryCommonRestrictionLocalSoundness : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Pulling a long-code cube back along a local-label restriction preserves foldedness of the
native raw patch table. -/
theorem auxiliaryPatchFoldedRawTable_pullback_folded
    {A : Type*} [Fintype A]
    (ιA : A ≃ Fin R)
    (restrict : SmallLabelSpace 2 r → A)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    LongCodeFolded
      (fun x : LongCodePoint 2 R =>
        auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ patch
          (fun a => x (ιA (restrict a)))) := by
  intro x c
  change
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ patch
        (fun a => (x + longCodeConstPoint (q := 2) (R := R) c) (ιA (restrict a))) =
      auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ patch
        (fun a => x (ιA (restrict a))) + c
  have hquery :
      (fun a : SmallLabelSpace 2 r =>
        (x + longCodeConstPoint (q := 2) (R := R) c) (ιA (restrict a))) =
      SmallQuery.addConstRawQuery c (fun a => x (ιA (restrict a))) := by
    funext a
    simp [longCodeConstPoint, SmallQuery.addConstRawQuery]
  rw [hquery]
  exact auxiliaryPatchFoldedRawTable_folded ℓ patch _ c

/-- The repaired left source table is folded on its dependent common cube. -/
theorem auxiliaryLeftCommonSrcTable_folded
    (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFolded (auxiliaryLeftCommonSrcTable e ℓ) := by
  unfold LongCodeFolded
  intro x c
  change
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryLeftPatchVertex (G := G) (r := r) e.srcPatch.2)
        (fun a => (x + longCodeConstPoint (q := 2)
          (R := Fintype.card (AuxiliaryLeftCommonLabel e)) c)
          (auxiliaryLeftCommonLabelEquiv e (auxiliaryLeftCommonSrcLabel e a))) =
      auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryLeftPatchVertex (G := G) (r := r) e.srcPatch.2)
        (fun a => x
          (auxiliaryLeftCommonLabelEquiv e (auxiliaryLeftCommonSrcLabel e a))) + c
  exact auxiliaryPatchFoldedRawTable_pullback_folded
    (G := G) (r := r) (auxiliaryLeftCommonLabelEquiv e)
    (auxiliaryLeftCommonSrcLabel e) ℓ
    (auxiliaryLeftPatchVertex (G := G) (r := r) e.srcPatch.2) x c

/-- The repaired left target table is folded on its dependent common cube. -/
theorem auxiliaryLeftCommonTgtTable_folded
    (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFolded (auxiliaryLeftCommonTgtTable e ℓ) := by
  unfold LongCodeFolded
  intro x c
  change
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryLeftPatchVertex (G := G) (r := r) e.tgtPatch.2)
        (fun a => (x + longCodeConstPoint (q := 2)
          (R := Fintype.card (AuxiliaryLeftCommonLabel e)) c)
          (auxiliaryLeftCommonLabelEquiv e (auxiliaryLeftCommonTgtLabel e a))) =
      auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryLeftPatchVertex (G := G) (r := r) e.tgtPatch.2)
        (fun a => x
          (auxiliaryLeftCommonLabelEquiv e (auxiliaryLeftCommonTgtLabel e a))) + c
  exact auxiliaryPatchFoldedRawTable_pullback_folded
    (G := G) (r := r) (auxiliaryLeftCommonLabelEquiv e)
    (auxiliaryLeftCommonTgtLabel e) ℓ
    (auxiliaryLeftPatchVertex (G := G) (r := r) e.tgtPatch.2) x c

/-- The repaired right source table is folded on its dependent common cube. -/
theorem auxiliaryRightCommonSrcTable_folded
    (e : AuxiliaryRightConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFolded (auxiliaryRightCommonSrcTable e ℓ) := by
  unfold LongCodeFolded
  intro x c
  change
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryRightPatchVertex (G := G) (r := r) e.srcPatch.2)
        (fun a => (x + longCodeConstPoint (q := 2)
          (R := Fintype.card (AuxiliaryRightCommonLabel e)) c)
          (auxiliaryRightCommonLabelEquiv e (auxiliaryRightCommonSrcLabel e a))) =
      auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryRightPatchVertex (G := G) (r := r) e.srcPatch.2)
        (fun a => x
          (auxiliaryRightCommonLabelEquiv e (auxiliaryRightCommonSrcLabel e a))) + c
  exact auxiliaryPatchFoldedRawTable_pullback_folded
    (G := G) (r := r) (auxiliaryRightCommonLabelEquiv e)
    (auxiliaryRightCommonSrcLabel e) ℓ
    (auxiliaryRightPatchVertex (G := G) (r := r) e.srcPatch.2) x c

/-- The repaired right target table is folded on its dependent common cube. -/
theorem auxiliaryRightCommonTgtTable_folded
    (e : AuxiliaryRightConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFolded (auxiliaryRightCommonTgtTable e ℓ) := by
  unfold LongCodeFolded
  intro x c
  change
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryRightPatchVertex (G := G) (r := r) e.tgtPatch.2)
        (fun a => (x + longCodeConstPoint (q := 2)
          (R := Fintype.card (AuxiliaryRightCommonLabel e)) c)
          (auxiliaryRightCommonLabelEquiv e (auxiliaryRightCommonTgtLabel e a))) =
      auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
        (auxiliaryRightPatchVertex (G := G) (r := r) e.tgtPatch.2)
        (fun a => x
          (auxiliaryRightCommonLabelEquiv e (auxiliaryRightCommonTgtLabel e a))) + c
  exact auxiliaryPatchFoldedRawTable_pullback_folded
    (G := G) (r := r) (auxiliaryRightCommonLabelEquiv e)
    (auxiliaryRightCommonTgtLabel e) ℓ
    (auxiliaryRightPatchVertex (G := G) (r := r) e.tgtPatch.2) x c

/-- Fourier/list-decoding threshold for a binary common-label cube of size `commonR`. -/
def auxiliaryCommonRestrictionLocalThreshold
    (commonR : ℕ) (ρ : ℝ) (L : ℕ) (κ : ℝ) : ℝ :=
  (1 / (2 : ℝ)) + ρ ^ (L + 1) * (1 - 1 / (2 : ℝ)) +
    2 * Real.sqrt ((commonR : ℝ) * (L : ℝ) * (1 - 1 / (2 : ℝ))) * κ

/-- **Local repaired left soundness.**  High common-restriction acceptance produces compatible
score-decoded functionals on the actual common label space of this edge. -/
theorem auxiliaryLeftCommonRestrictionLocalValue_le_tau_add_scoreDecodeCompatible
    (e : AuxiliaryLeftConsistencyBaseEdge G r)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftCommonRestrictionLocalValue e ρ ℓ ≤
      auxiliaryCommonRestrictionLocalThreshold
        (Fintype.card (AuxiliaryLeftCommonLabel e)) ρ L κ +
      (1 - auxiliaryCommonRestrictionLocalThreshold
        (Fintype.card (AuxiliaryLeftCommonLabel e)) ρ L κ) *
        (if ∃ a : AuxiliaryLeftCommonLabel e,
            a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryLeftCommonLabelEquiv e) L κ
              (auxiliaryLeftCommonSrcTable e ℓ) ∧
            a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryLeftCommonLabelEquiv e) L κ
              (auxiliaryLeftCommonTgtTable e ℓ)
          then 1 else 0) := by
  unfold auxiliaryLeftCommonRestrictionLocalValue
    auxiliaryCommonRestrictionLocalThreshold
  exact localQuotientCrossAcceptance_pairListDecoder
    (q := 2) (R := Fintype.card (AuxiliaryLeftCommonLabel e))
    (auxiliaryLeftCommonLabelEquiv e)
    (Equiv.refl (AuxiliaryLeftCommonLabel e))
    hρ.1 hρ.2 L hκ
    (auxiliaryLeftCommonSrcTable e ℓ)
    (auxiliaryLeftCommonTgtTable e ℓ)
    (auxiliaryLeftCommonSrcTable_folded e ℓ)
    (auxiliaryLeftCommonTgtTable_folded e ℓ)

/-- **Local repaired right soundness.**  High common-restriction acceptance produces compatible
score-decoded functionals on the actual right common label space of this edge. -/
theorem auxiliaryRightCommonRestrictionLocalValue_le_tau_add_scoreDecodeCompatible
    (e : AuxiliaryRightConsistencyBaseEdge G r)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightCommonRestrictionLocalValue e ρ ℓ ≤
      auxiliaryCommonRestrictionLocalThreshold
        (Fintype.card (AuxiliaryRightCommonLabel e)) ρ L κ +
      (1 - auxiliaryCommonRestrictionLocalThreshold
        (Fintype.card (AuxiliaryRightCommonLabel e)) ρ L κ) *
        (if ∃ a : AuxiliaryRightCommonLabel e,
            a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryRightCommonLabelEquiv e) L κ
              (auxiliaryRightCommonSrcTable e ℓ) ∧
            a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryRightCommonLabelEquiv e) L κ
              (auxiliaryRightCommonTgtTable e ℓ)
          then 1 else 0) := by
  unfold auxiliaryRightCommonRestrictionLocalValue
    auxiliaryCommonRestrictionLocalThreshold
  exact localQuotientCrossAcceptance_pairListDecoder
    (q := 2) (R := Fintype.card (AuxiliaryRightCommonLabel e))
    (auxiliaryRightCommonLabelEquiv e)
    (Equiv.refl (AuxiliaryRightCommonLabel e))
    hρ.1 hρ.2 L hκ
    (auxiliaryRightCommonSrcTable e ℓ)
    (auxiliaryRightCommonTgtTable e ℓ)
    (auxiliaryRightCommonSrcTable_folded e ℓ)
    (auxiliaryRightCommonTgtTable_folded e ℓ)

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
