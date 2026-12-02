import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.BalancedInputF2
import UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoder
import UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoderDefault

/-!
# List-decoded auxiliary full-atlas surface

The local cross decoder used by the binary auxiliary full-atlas route is list-valued.  This file
records that honest interface: a native labeling gives one folded long-code table at each
auxiliary patch, a pair-list decoder gives finite candidate lists, and every projection/inter/fiber
edge surface inherits the standard `tau + (1 - tau) * compatible-list-mass` bound.

The singleton decoded map used by the older robust route is intentionally not
constructed here.  It would require a separate global selection theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasListDecoded :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasListDecoded : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Candidate decoded labels attached to each auxiliary full-atlas patch vertex. -/
abbrev AuxiliaryPatchListDecoded (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  AuxiliaryMixedGrassmannPatchVertex G r → Finset (SmallLabelSpace 2 r)

/-- Raw folded table determined by one auxiliary patch's canonical-query labels. -/
def auxiliaryPatchFoldedRawTable
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    SmallQuery 2 r → LongCodeValue 2 :=
  SmallQuery.foldExtend (fun q : SmallQuery.CanonQuery 2 r => ℓ (patch, q))

@[simp]
theorem auxiliaryPatchFoldedRawTable_canon
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r)
    (q : SmallQuery.CanonQuery 2 r) :
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ patch q.val = ℓ (patch, q) := by
  simp [auxiliaryPatchFoldedRawTable]

/-- Raw folded tables are equivariant under global output shifts. -/
theorem auxiliaryPatchFoldedRawTable_folded
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r)
    (x : SmallQuery 2 r) (c : LongCodeValue 2) :
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ patch
        (SmallQuery.addConstRawQuery c x) =
      auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ patch x + c := by
  exact SmallQuery.foldExtend_folded
    (q := 2) (r := r)
    (fun q : SmallQuery.CanonQuery 2 r => ℓ (patch, q)) x c

/-- Folded long-code table at one auxiliary patch, after choosing coordinates on small labels. -/
def auxiliaryPatchFoldedLongCodeTable
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    LongCodeFunc 2 R :=
  fun x : LongCodePoint 2 R =>
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ patch
      ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
        (q := 2) (r := r) ιA).symm x)

/-- The patch table defined by `foldExtend` is folded as a long-code table. -/
theorem auxiliaryPatchFoldedLongCodeTable_folded
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    LongCodeFolded (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch) := by
  change
    LongCodeFolded
      (fun x : LongCodePoint 2 R =>
        SmallQuery.foldExtend (fun q : SmallQuery.CanonQuery 2 r => ℓ (patch, q))
          ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
            (q := 2) (r := r) ιA).symm x))
  exact
    SmallQuery.foldExtend_toLongCode_folded
      (q := 2) (r := r) (R := R) ιA
      (fun q : SmallQuery.CanonQuery 2 r => ℓ (patch, q))

/-- Candidate lists produced by a local pair-list decoder from the folded patch tables. -/
def auxiliaryPatchListDecodedOfLongCodeDecoder
    {Edge : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    AuxiliaryPatchListDecoded G r :=
  fun patch => Dloc.decode (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)

/-- The local decoder's list-size bound transfers to every auxiliary patch. -/
theorem auxiliaryPatchListDecodedOfLongCodeDecoder_card_le
    {Edge : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ patch).card ≤
      Dloc.M := by
  exact Dloc.decode_card
    (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)

/-- Candidate lists produced after adjoining a fixed default label to the local decoder. -/
def auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault
    {Edge : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (default : SmallLabelSpace 2 r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    AuxiliaryPatchListDecoded G r :=
  auxiliaryPatchListDecodedOfLongCodeDecoder
    (G := G) (r := r) ιA (Dloc.addDefault default) ℓ

/-- Default-augmented local decoder lists are nonempty at every auxiliary patch. -/
theorem auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault_nonempty
    {Edge : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (default : SmallLabelSpace 2 r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    (auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault
      (G := G) (r := r) ιA Dloc default ℓ patch).Nonempty := by
  exact SmallLocalPairListDecoder.addDefault_decode_nonempty Dloc default
    (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)

/-- Default-augmented local decoder lists inherit the `M + 1` size bound. -/
theorem auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault_card_le
    {Edge : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (default : SmallLabelSpace 2 r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    (auxiliaryPatchListDecodedOfLongCodeDecoderWithDefault
      (G := G) (r := r) ιA Dloc default ℓ patch).card ≤ Dloc.M + 1 := by
  exact SmallLocalPairListDecoder.addDefault_decode_card_le Dloc default
    (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)

/-- List compatibility for an arbitrary auxiliary edge surface. -/
def auxiliaryPatchListEdgeCompatible
    {Edge : Type*}
    (lists : AuxiliaryPatchListDecoded G r)
    (src tgt : Edge → AuxiliaryMixedGrassmannPatchVertex G r)
    (theta : Edge → Equiv.Perm (SmallLabelSpace 2 r))
    (e : Edge) : Prop :=
  ∃ a ∈ lists (src e), theta e a ∈ lists (tgt e)

instance instDecidablePred_auxiliaryPatchListEdgeCompatible
    {Edge : Type*}
    (lists : AuxiliaryPatchListDecoded G r)
    (src tgt : Edge → AuxiliaryMixedGrassmannPatchVertex G r)
    (theta : Edge → Equiv.Perm (SmallLabelSpace 2 r)) :
    DecidablePred (auxiliaryPatchListEdgeCompatible
      (G := G) (r := r) lists src tgt theta) := by
  classical
  infer_instance

/-- Weighted mass of auxiliary edges whose endpoint candidate lists contain a transported pair. -/
def auxiliaryPatchListEdgeCompatibleMass
    {Edge : Type*} [Fintype Edge]
    (lists : AuxiliaryPatchListDecoded G r)
    (w : Edge → NNReal)
    (src tgt : Edge → AuxiliaryMixedGrassmannPatchVertex G r)
    (theta : Edge → Equiv.Perm (SmallLabelSpace 2 r)) : ℝ :=
  CompatibleEdgeMass.weightedMass w
    (auxiliaryPatchListEdgeCompatible (G := G) (r := r) lists src tgt theta)

/--
Generic folded-patch list-decoder bound.  This is the theorem used by each projection/inter/fiber
edge surface after identifying its local value with the decoder's `localValue`.
-/
theorem auxiliaryPatchFoldedPairListValue_le_tau_add_listCompatibleMass
    {Edge : Type*} [Fintype Edge]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (w : Edge → NNReal)
    (hw : (∑ e : Edge, (w e : ℝ)) = 1)
    (src tgt : Edge → AuxiliaryMixedGrassmannPatchVertex G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    Dloc.compressedValue w src tgt
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
        (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
        w src tgt Dloc.theta := by
  have hmass :
      auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
          (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
          w src tgt Dloc.theta =
        Dloc.compatibleMass w src tgt
          (fun patch =>
            auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch) := by
    classical
    unfold auxiliaryPatchListEdgeCompatibleMass
    unfold auxiliaryPatchListEdgeCompatible
    unfold auxiliaryPatchListDecodedOfLongCodeDecoder
    unfold SmallLocalPairListDecoder.compatibleMass
    unfold SmallLocalPairListDecoder.Compatible
    unfold CompatibleEdgeMass.weightedMass
    unfold CompatibleEdgeMass.weightedValue
    apply Finset.sum_congr rfl
    intro e _he
    by_cases h :
        ∃ a ∈ Dloc.decode
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (src e)),
          Dloc.theta e a ∈
            Dloc.decode
              (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgt e)) <;>
      simp [h]
  rw [hmass]
  exact
    Dloc.compressedValue_le_tau_add_compatibleDecodedMass
      w hw src tgt
      (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)

/-- Source patch vertex of a sampled auxiliary projection edge. -/
def auxiliaryProjectionSampledSrcPatch (e : ProjectionSampledEdge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryProjectionSrc (G := G) (r := r) e).1

/-- Target patch vertex of a sampled auxiliary projection edge. -/
def auxiliaryProjectionSampledTgtPatch (e : ProjectionSampledEdge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryProjectionTgt (G := G) (r := r) e).1

/-- List-compatible projection mass for the sampled auxiliary projection surface. -/
def auxiliaryProjectionListCompatibleMass
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
    (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
    (projectionSampledWeight (G := G) (r := r) ιA hρ)
    (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
    (auxiliaryProjectionSampledTgtPatch (G := G) (r := r))
    Dloc.theta

/-- Projection sampled local value is bounded by the list-compatible projection mass. -/
theorem auxiliaryProjectionFoldedPairListValue_le_tau_add_listCompatibleMass
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    Dloc.compressedValue
        (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
        (auxiliaryProjectionSampledTgtPatch (G := G) (r := r))
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA hρ Dloc ℓ := by
  exact auxiliaryPatchFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA Dloc
    (projectionSampledWeight (G := G) (r := r) ιA hρ)
    (projectionSampledWeight_sum_eq_one (G := G) (r := r) ιA hρ)
    (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
    (auxiliaryProjectionSampledTgtPatch (G := G) (r := r))
    ℓ

/-- Source patch vertex of a sampled auxiliary left-inter edge. -/
def auxiliaryLeftInterSampledSrcPatch (e : AuxiliaryLeftInterConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryLeftConsistencySrc (G := G) (r := r)
    (auxiliaryLeftInterToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Target patch vertex of a sampled auxiliary left-inter edge. -/
def auxiliaryLeftInterSampledTgtPatch (e : AuxiliaryLeftInterConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryLeftConsistencyTgt (G := G) (r := r)
    (auxiliaryLeftInterToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Source patch vertex of a sampled auxiliary left-fiber edge. -/
def auxiliaryLeftFiberSampledSrcPatch (e : AuxiliaryLeftFiberConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryLeftConsistencySrc (G := G) (r := r)
    (auxiliaryLeftFiberToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Target patch vertex of a sampled auxiliary left-fiber edge. -/
def auxiliaryLeftFiberSampledTgtPatch (e : AuxiliaryLeftFiberConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryLeftConsistencyTgt (G := G) (r := r)
    (auxiliaryLeftFiberToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Source patch vertex of a sampled auxiliary right-inter edge. -/
def auxiliaryRightInterSampledSrcPatch (e : AuxiliaryRightInterConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryRightConsistencySrc (G := G) (r := r)
    (auxiliaryRightInterToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Target patch vertex of a sampled auxiliary right-inter edge. -/
def auxiliaryRightInterSampledTgtPatch (e : AuxiliaryRightInterConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryRightConsistencyTgt (G := G) (r := r)
    (auxiliaryRightInterToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Source patch vertex of a sampled auxiliary right-fiber edge. -/
def auxiliaryRightFiberSampledSrcPatch (e : AuxiliaryRightFiberConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryRightConsistencySrc (G := G) (r := r)
    (auxiliaryRightFiberToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Target patch vertex of a sampled auxiliary right-fiber edge. -/
def auxiliaryRightFiberSampledTgtPatch (e : AuxiliaryRightFiberConsistencySubedge G r) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  (auxiliaryRightConsistencyTgt (G := G) (r := r)
    (auxiliaryRightFiberToConsistencySubsampledEdge (G := G) (r := r) e)).1

/-- Left-inter sampled local value is bounded by left-inter list-compatible mass. -/
theorem auxiliaryLeftInterFoldedPairListValue_le_tau_add_listCompatibleMass
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (hinter : (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    Dloc.compressedValue
        (consistencySubsampledWeight (r := r) ιA hρ interWeight)
        (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
        (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r))
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
        (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
        (consistencySubsampledWeight (r := r) ιA hρ interWeight)
        (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
        (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r))
        Dloc.theta := by
  exact auxiliaryPatchFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA Dloc
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact hinter)
    (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
    (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r))
    ℓ

/-- Left-fiber sampled local value is bounded by left-fiber list-compatible mass. -/
theorem auxiliaryLeftFiberFoldedPairListValue_le_tau_add_listCompatibleMass
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hfiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    Dloc.compressedValue
        (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
        (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
        (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r))
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
        (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
        (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
        (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
        (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r))
        Dloc.theta := by
  exact auxiliaryPatchFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA Dloc
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact hfiber)
    (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
    (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r))
    ℓ

/-- Right-inter sampled local value is bounded by right-inter list-compatible mass. -/
theorem auxiliaryRightInterFoldedPairListValue_le_tau_add_listCompatibleMass
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (hinter : (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    Dloc.compressedValue
        (consistencySubsampledWeight (r := r) ιA hρ interWeight)
        (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
        (auxiliaryRightInterSampledTgtPatch (G := G) (r := r))
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
        (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
        (consistencySubsampledWeight (r := r) ιA hρ interWeight)
        (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
        (auxiliaryRightInterSampledTgtPatch (G := G) (r := r))
        Dloc.theta := by
  exact auxiliaryPatchFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA Dloc
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact hinter)
    (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
    (auxiliaryRightInterSampledTgtPatch (G := G) (r := r))
    ℓ

/-- Right-fiber sampled local value is bounded by right-fiber list-compatible mass. -/
theorem auxiliaryRightFiberFoldedPairListValue_le_tau_add_listCompatibleMass
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hfiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    Dloc.compressedValue
        (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
        (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
        (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r))
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
        (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
        (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
        (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
        (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r))
        Dloc.theta := by
  exact auxiliaryPatchFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA Dloc
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact hfiber)
    (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
    (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r))
    ℓ

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
