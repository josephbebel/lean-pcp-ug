import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Decoded

/-!
# Auxiliary full-atlas list-decoded value bridge

This file gives conditional bounds on auxiliary component values assuming each satisfied-edge
indicator is pointwise bounded by the local pair decoder value on the folded patch tables. Averaging
combines this with the list-compatible mass bounds from
`UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Decoded`.
For the projection surface, `ProjectionBridge.lean` instead uses an aggregate identity to obtain
the value bound without this pointwise hypothesis.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasListValue :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasListValue : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Local pair-decoder value on the folded long-code tables attached to two auxiliary patches. -/
def auxiliaryFoldedPairLocalValue
    {Edge : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (src tgt : Edge → AuxiliaryMixedGrassmannPatchVertex G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : Edge) : ℝ :=
  Dloc.localValue e
    (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (src e))
    (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgt e))

/--
If a component's satisfied-edge indicator is pointwise bounded by the folded local decoder value,
then its weighted satisfied mass is bounded by the corresponding compressed pair value.
-/
theorem auxiliaryWeightedMass_le_foldedPairCompressedValue_of_pointwise
    {Edge : Type*} [Fintype Edge]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) Edge)
    (w : Edge → NNReal)
    (src tgt : Edge → AuxiliaryMixedGrassmannPatchVertex G r)
    (Pred : Edge → Prop) [DecidablePred Pred]
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if Pred e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc src tgt ℓ e) :
    CompatibleEdgeMass.weightedMass w Pred ≤
      Dloc.compressedValue w src tgt
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch) := by
  simpa [CompatibleEdgeMass.weightedMass, SmallLocalPairListDecoder.compressedValue,
    auxiliaryFoldedPairLocalValue] using
    CompatibleEdgeMass.weightedValue_le_of_pointwise w
      (A := fun e => if Pred e then (1 : ℝ) else 0)
      (B := fun e =>
        auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc src tgt ℓ e)
      hpoint

/--
Scalar inversion of a local list-decoder upper bound: high component value forces high compatible-list mass,
up to the unavoidable local threshold loss.
-/
theorem normalizedValueMinusTau_div_le_mass_of_le_tau_add
    {value tau mass : ℝ}
    (htau : tau < 1)
    (hbound : value ≤ tau + (1 - tau) * mass) :
    (value - tau) / (1 - tau) ≤ mass := by
  have hden : 0 < 1 - tau := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

/-- Sampled satisfaction predicate for the auxiliary projection component. -/
def auxiliaryProjectionSampledSat
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : ProjectionSampledEdge G r) : Prop :=
  (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).sat ℓ
    ({ edge := e } : ProjectionEdge (ProjectionSampledEdge G r))

/-- The auxiliary projection satisfied weight is the sampled weighted satisfied mass. -/
theorem auxiliaryProjectionGame_satWeight_eq_sampledMass
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ((auxiliaryProjectionGame (G := G) (r := r) ιA hρ).satWeight ℓ : ℝ) =
      CompatibleEdgeMass.weightedMass
        (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ) := by
  classical
  let game := auxiliaryProjectionGame (G := G) (r := r) ιA hρ
  dsimp [Games.Unique.UG.satWeight]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : ProjectionEdge (ProjectionSampledEdge G r),
          ((if game.sat ℓ e then game.w e else 0 : NNReal) : ℝ)) =
        ∑ e : ProjectionSampledEdge G r,
          ((if game.sat ℓ ({ edge := e } : ProjectionEdge (ProjectionSampledEdge G r))
            then game.w ({ edge := e } : ProjectionEdge (ProjectionSampledEdge G r))
            else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (ProjectionEdge.equiv (ProjectionSampledEdge G r))
      (fun e : ProjectionEdge (ProjectionSampledEdge G r) =>
        ((if game.sat ℓ e then game.w e else 0 : NNReal) : ℝ))
      (fun e : ProjectionSampledEdge G r =>
        ((if game.sat ℓ ({ edge := e } : ProjectionEdge (ProjectionSampledEdge G r))
          then game.w ({ edge := e } : ProjectionEdge (ProjectionSampledEdge G r))
          else 0 : NNReal) : ℝ))
      (by intro e; rfl)
  -- The goal's `ite` carries the `Classical.propDecidable` instance baked into
  -- `Games.Unique.UG.satWeight`, while `hwrap` is elaborated with the real `Games.Unique.UG.satDecidable`;
  -- `congr!` bridges the (subsingleton) `Decidable` argument.
  refine Eq.trans (by congr!) (hwrap.trans ?_)
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_congr rfl
  intro e _
  by_cases hgame :
      game.sat ℓ ({ edge := e } : ProjectionEdge (ProjectionSampledEdge G r))
  · have hsample :
        auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ e := by
      simpa [auxiliaryProjectionSampledSat, game] using hgame
    rw [ite_eq_left hgame]
    simp [hsample, game, auxiliaryProjectionGame]
  · have hsample :
        ¬ auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ e := by
      intro hs
      apply hgame
      simpa [auxiliaryProjectionSampledSat, game] using hs
    rw [ite_eq_right hgame]
    simp [hsample]

/-- Projection component value rewritten as the sampled weighted satisfied mass. -/
theorem auxiliaryProjectionGame_value_eq_sampledMass
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ =
      CompatibleEdgeMass.weightedMass
        (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ) := by
  let game := auxiliaryProjectionGame (G := G) (r := r) ιA hρ
  have htot : (game.tot : ℝ) = 1 :=
    auxiliaryProjectionGame_tot_eq_one (G := G) (r := r) ιA hρ
  have hpos : (0 : ℝ) < (game.tot : ℝ) := by
    rw [htot]
    norm_num
  rw [Games.Unique.UG.val_eq_div_of_tot_pos game ℓ hpos, htot, div_one]
  exact auxiliaryProjectionGame_satWeight_eq_sampledMass (G := G) (r := r) ιA hρ ℓ

/--
Projection component value is bounded by the local decoder threshold plus the list-compatible
projection mass, under the pointwise local-value domination hypothesis.
-/
theorem auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass_of_sat_le_local
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
            (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)) ℓ e) :
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ
      ≤ Dloc.tau + (1 - Dloc.tau) *
        auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA hρ Dloc ℓ := by
  rw [auxiliaryProjectionGame_value_eq_sampledMass (G := G) (r := r) ιA hρ ℓ]
  exact le_trans
    (auxiliaryWeightedMass_le_foldedPairCompressedValue_of_pointwise
      (G := G) (r := r) ιA Dloc
      (projectionSampledWeight (G := G) (r := r) ιA hρ)
      (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
      (auxiliaryProjectionSampledTgtPatch (G := G) (r := r))
      (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ) ℓ hpoint)
    (auxiliaryProjectionFoldedPairListValue_le_tau_add_listCompatibleMass
      (G := G) (r := r) ιA hρ Dloc ℓ)

/--
Normalized projection value lower-bounds the projection list-compatible mass, under the same
pointwise local-value domination hypothesis.
-/
theorem normalizedAuxiliaryProjectionValue_le_listCompatibleMass_of_sat_le_local
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
            (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)) ℓ e) :
    ((auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ - Dloc.tau) /
        (1 - Dloc.tau)
      ≤ auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA hρ Dloc ℓ := by
  exact normalizedValueMinusTau_div_le_mass_of_le_tau_add
    Dloc.tau_lt_one
    (auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass_of_sat_le_local
      (G := G) (r := r) ιA hρ Dloc ℓ hpoint)

/-- List-compatible mass for auxiliary left inter-dual-image consistency edges. -/
def auxiliaryLeftInterListCompatibleMass
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
    (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
    (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r))
    Dloc.theta

/-- List-compatible mass for auxiliary left same-dual-fiber consistency edges. -/
def auxiliaryLeftFiberListCompatibleMass
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
    (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
    (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r))
    Dloc.theta

/-- List-compatible mass for auxiliary right inter-dual-image consistency edges. -/
def auxiliaryRightInterListCompatibleMass
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
    (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
    (auxiliaryRightInterSampledTgtPatch (G := G) (r := r))
    Dloc.theta

/-- List-compatible mass for auxiliary right same-dual-fiber consistency edges. -/
def auxiliaryRightFiberListCompatibleMass
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  auxiliaryPatchListEdgeCompatibleMass (G := G) (r := r)
    (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ)
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
    (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r))
    Dloc.theta

/--
Left inter-dual-image consistency value is bounded by the local decoder threshold plus
list-compatible mass, under pointwise local-value domination.
-/
theorem auxiliaryLeftInterConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (hinter : (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
            (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r)) ℓ e) :
    auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ
      ≤ Dloc.tau + (1 - Dloc.tau) *
        auxiliaryLeftInterListCompatibleMass (G := G) (r := r) ιA hρ interWeight Dloc ℓ := by
  exact le_trans
    (auxiliaryWeightedMass_le_foldedPairCompressedValue_of_pointwise
      (G := G) (r := r) ιA Dloc
      (consistencySubsampledWeight (r := r) ιA hρ interWeight)
      (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
      (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r))
      (auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ) ℓ hpoint)
    (auxiliaryLeftInterFoldedPairListValue_le_tau_add_listCompatibleMass
      (G := G) (r := r) ιA hρ interWeight hinter Dloc ℓ)

/--
Normalized left-inter consistency value lower-bounds the left-inter list-compatible mass.
-/
theorem normalizedAuxiliaryLeftInterConsistencyValue_le_listCompatibleMass_of_sat_le_local
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (hinter : (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryLeftInterSampledSrcPatch (G := G) (r := r))
            (auxiliaryLeftInterSampledTgtPatch (G := G) (r := r)) ℓ e) :
    (auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ -
          Dloc.tau) /
        (1 - Dloc.tau)
      ≤ auxiliaryLeftInterListCompatibleMass (G := G) (r := r) ιA hρ interWeight Dloc ℓ := by
  exact normalizedValueMinusTau_div_le_mass_of_le_tau_add
    Dloc.tau_lt_one
    (auxiliaryLeftInterConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
      (G := G) (r := r) ιA hρ interWeight hinter Dloc ℓ hpoint)

/--
Left same-dual-fiber consistency value is bounded by the local decoder threshold plus
list-compatible mass, under pointwise local-value domination.
-/
theorem auxiliaryLeftFiberConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hfiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
            (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r)) ℓ e) :
    auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ
      ≤ Dloc.tau + (1 - Dloc.tau) *
        auxiliaryLeftFiberListCompatibleMass (G := G) (r := r) ιA hρ fiberWeight Dloc ℓ := by
  exact le_trans
    (auxiliaryWeightedMass_le_foldedPairCompressedValue_of_pointwise
      (G := G) (r := r) ιA Dloc
      (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
      (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
      (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r))
      (auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ) ℓ hpoint)
    (auxiliaryLeftFiberFoldedPairListValue_le_tau_add_listCompatibleMass
      (G := G) (r := r) ιA hρ fiberWeight hfiber Dloc ℓ)

/--
Normalized left-fiber consistency value lower-bounds the left-fiber list-compatible mass.
-/
theorem normalizedAuxiliaryLeftFiberConsistencyValue_le_listCompatibleMass_of_sat_le_local
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hfiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryLeftFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryLeftFiberSampledSrcPatch (G := G) (r := r))
            (auxiliaryLeftFiberSampledTgtPatch (G := G) (r := r)) ℓ e) :
    (auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ -
          Dloc.tau) /
        (1 - Dloc.tau)
      ≤ auxiliaryLeftFiberListCompatibleMass (G := G) (r := r) ιA hρ fiberWeight Dloc ℓ := by
  exact normalizedValueMinusTau_div_le_mass_of_le_tau_add
    Dloc.tau_lt_one
    (auxiliaryLeftFiberConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
      (G := G) (r := r) ιA hρ fiberWeight hfiber Dloc ℓ hpoint)

/--
Right inter-dual-image consistency value is bounded by the local decoder threshold plus
list-compatible mass, under pointwise local-value domination.
-/
theorem auxiliaryRightInterConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (hinter : (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
            (auxiliaryRightInterSampledTgtPatch (G := G) (r := r)) ℓ e) :
    auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ
      ≤ Dloc.tau + (1 - Dloc.tau) *
        auxiliaryRightInterListCompatibleMass (G := G) (r := r) ιA hρ interWeight Dloc ℓ := by
  exact le_trans
    (auxiliaryWeightedMass_le_foldedPairCompressedValue_of_pointwise
      (G := G) (r := r) ιA Dloc
      (consistencySubsampledWeight (r := r) ιA hρ interWeight)
      (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
      (auxiliaryRightInterSampledTgtPatch (G := G) (r := r))
      (auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ) ℓ hpoint)
    (auxiliaryRightInterFoldedPairListValue_le_tau_add_listCompatibleMass
      (G := G) (r := r) ιA hρ interWeight hinter Dloc ℓ)

/--
Normalized right-inter consistency value lower-bounds the right-inter list-compatible mass.
-/
theorem normalizedAuxiliaryRightInterConsistencyValue_le_listCompatibleMass_of_sat_le_local
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (hinter : (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightInterConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryRightInterSampledSrcPatch (G := G) (r := r))
            (auxiliaryRightInterSampledTgtPatch (G := G) (r := r)) ℓ e) :
    (auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ -
          Dloc.tau) /
        (1 - Dloc.tau)
      ≤ auxiliaryRightInterListCompatibleMass (G := G) (r := r) ιA hρ interWeight Dloc ℓ := by
  exact normalizedValueMinusTau_div_le_mass_of_le_tau_add
    Dloc.tau_lt_one
    (auxiliaryRightInterConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
      (G := G) (r := r) ιA hρ interWeight hinter Dloc ℓ hpoint)

/--
Right same-dual-fiber consistency value is bounded by the local decoder threshold plus
list-compatible mass, under pointwise local-value domination.
-/
theorem auxiliaryRightFiberConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hfiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
            (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r)) ℓ e) :
    auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ
      ≤ Dloc.tau + (1 - Dloc.tau) *
        auxiliaryRightFiberListCompatibleMass (G := G) (r := r) ιA hρ fiberWeight Dloc ℓ := by
  exact le_trans
    (auxiliaryWeightedMass_le_foldedPairCompressedValue_of_pointwise
      (G := G) (r := r) ιA Dloc
      (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
      (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
      (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r))
      (auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ) ℓ hpoint)
    (auxiliaryRightFiberFoldedPairListValue_le_tau_add_listCompatibleMass
      (G := G) (r := r) ιA hρ fiberWeight hfiber Dloc ℓ)

/--
Normalized right-fiber consistency value lower-bounds the right-fiber list-compatible mass.
-/
theorem normalizedAuxiliaryRightFiberConsistencyValue_le_listCompatibleMass_of_sat_le_local
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hfiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (AuxiliaryRightFiberConsistencySubedge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hpoint :
      ∀ e,
        (if auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ e then (1 : ℝ) else 0) ≤
          auxiliaryFoldedPairLocalValue (G := G) (r := r) ιA Dloc
            (auxiliaryRightFiberSampledSrcPatch (G := G) (r := r))
            (auxiliaryRightFiberSampledTgtPatch (G := G) (r := r)) ℓ e) :
    (auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ -
          Dloc.tau) /
        (1 - Dloc.tau)
      ≤ auxiliaryRightFiberListCompatibleMass (G := G) (r := r) ιA hρ fiberWeight Dloc ℓ := by
  exact normalizedValueMinusTau_div_le_mass_of_le_tau_add
    Dloc.tau_lt_one
    (auxiliaryRightFiberConsistencyValue_le_tau_add_listCompatibleMass_of_sat_le_local
      (G := G) (r := r) ιA hρ fiberWeight hfiber Dloc ℓ hpoint)

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
