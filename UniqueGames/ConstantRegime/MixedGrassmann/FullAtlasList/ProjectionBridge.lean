import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Value
import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.Cross

/-!
# Projection-surface aggregate bridge: `sampledSat`-average = folded cross-acceptance

The identity `auxiliaryProjectionSatAvg_eq_crossAcceptance` proves that, for a fixed base quotient
edge, the local-randomness average (over the source raw query `srcRaw` and the noise `noise`, weighted
by `uniformObservationWeight · noiseWeight`) of the projection game's satisfaction indicator equals the
identity-transport folded cross-acceptance between the two endpoint folded patch tables.

The projection edge's `outputShift = queryShift srcRaw − queryShift
tgtRaw` exactly cancels the `foldExtend` query shifts, so the satisfaction predicate
`ℓ(tgt) = ℓ(src) + outputShift` reduces to the *raw-table* equality
`T_tgt(srcRaw + noise) = T_src(srcRaw)`, i.e. `T_src(x) = T_tgt(x + η)` with `x = srcRaw`, `η = noise`.
Averaging over `srcRaw` (→ the uniform `Probability.avg` over long-code points) and `noise` (→ the noise
kernel) is exactly the noise-shift form of `localQuotientCrossAcceptance` for identity transport,
proven generically over tables as `localQuotientCrossAcceptance_refl_eq_sum_noise_shift`.

Summing over base edges gives `auxiliaryProjectionWeightedMass_eq_compressedValue` for the guarded
folded decoder. The resulting `auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass` bounds
the projection-game value using the aggregate identity, without a pointwise comparison between
one sampled edge and cross-acceptance.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_projectionBridge : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_projectionBridge : NeZero 2 := ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- The fixed base-only representative projection edge (patch maps ignore `srcRaw`/`noise`). -/
def baseRepEdge (base : AffineProjectionQuotientEdge G r) : ProjectionSampledEdge G r :=
  { base := base, srcRaw := 0, noise := 0 }

/-- Evaluation of a folded patch table at an embedded raw query: the canonical label plus the shift.
This is the `foldExtend` defining relation transported through `smallQueryLongCodePointEquiv`. -/
theorem auxiliaryPatchFoldedLongCodeTable_apply_equiv
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r)
    (x : SmallQuery 2 r) :
    auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch
        (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
          (q := 2) (r := r) ιA x)
      = ℓ (patch, SmallQuery.canonQuery x) + SmallQuery.queryShift x := by
  simp only [auxiliaryPatchFoldedLongCodeTable, auxiliaryPatchFoldedRawTable,
    Equiv.symm_apply_apply, SmallQuery.foldExtend]

/-- **Fubini over base.**  A `consistencySubsampledWeight`-weighted edge statistic factors into the
base-weighted average of its local-randomness average. -/
theorem consistencySubsampled_weightedValue_eq_baseSum
    {Base : Type*} [Fintype Base]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : Base → NNReal)
    (A : ConsistencySubsampledEdge Base r → ℝ) :
    CompatibleEdgeMass.weightedValue (consistencySubsampledWeight (r := r) ιA hρ baseWeight) A
      = ∑ base : Base, (baseWeight base : ℝ) *
          (∑ srcRaw : SmallQuery 2 r, ∑ noise : SmallQuery 2 r,
            (uniformObservationWeight srcRaw : ℝ) * (SmallQuery.noiseWeight ιA hρ noise : ℝ) *
              A { base := base, srcRaw := srcRaw, noise := noise }) := by
  classical
  unfold CompatibleEdgeMass.weightedValue
  rw [← Equiv.sum_comp (ConsistencySubsampledEdge.equivProd (Base := Base) (r := r)).symm
        (fun e => (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ) * A e),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun base _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun srcRaw _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun noise _ => ?_)
  show (consistencySubsampledWeight (r := r) ιA hρ baseWeight
        { base := base, srcRaw := srcRaw, noise := noise } : ℝ) *
      A { base := base, srcRaw := srcRaw, noise := noise }
    = (baseWeight base : ℝ) *
      ((uniformObservationWeight srcRaw : ℝ) * (SmallQuery.noiseWeight ιA hρ noise : ℝ) *
        A { base := base, srcRaw := srcRaw, noise := noise })
  rw [consistencySubsampledWeight_coe]
  ring

/-- **Generic surface identity (no `hpoint`).**  For any base type and any source/target patch maps,
the local-randomness weighted average of the *explicit* consistency satisfaction equation
(`ℓ(tgtPatch, canon (srcRaw+noise)) = ℓ(srcPatch, canon srcRaw) + (queryShift srcRaw − queryShift
(srcRaw+noise))`) equals the identity-transport folded cross-acceptance of the two patch tables.
Every component surface (projection + four consistency) instantiates this by unfolding its `UG.sat`
to this explicit equation. -/
theorem consistencySubsampledSatAvg_eq_crossAcceptance
    {Base : Type*}
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (srcPatch tgtPatch : Base → AuxiliaryMixedGrassmannPatchVertex G r)
    (base : Base) :
    (∑ srcRaw : SmallQuery 2 r, ∑ noise : SmallQuery 2 r,
        (uniformObservationWeight srcRaw : ℝ) * (SmallQuery.noiseWeight ιA hρ noise : ℝ) *
          (if ℓ (tgtPatch base, SmallQuery.canonQuery (srcRaw + noise))
                = ℓ (srcPatch base, SmallQuery.canonQuery srcRaw)
                  + (SmallQuery.queryShift srcRaw - SmallQuery.queryShift (srcRaw + noise))
            then (1 : ℝ) else 0))
      =
    localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
      (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (srcPatch base))
      (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgtPatch base)) := by
  classical
  rw [AffineProjectionIncidenceCompressedEdge.localQuotientCrossAcceptance_refl_eq_sum_noise_shift,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun noise _ => ?_)
  have hinner :
      (∑ srcRaw : SmallQuery 2 r, (uniformObservationWeight srcRaw : ℝ) *
          (if ℓ (tgtPatch base, SmallQuery.canonQuery (srcRaw + noise))
                = ℓ (srcPatch base, SmallQuery.canonQuery srcRaw)
                  + (SmallQuery.queryShift srcRaw - SmallQuery.queryShift (srcRaw + noise))
            then (1 : ℝ) else 0))
        =
      Probability.avg (fun x : LongCodePoint 2 R =>
        if auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (srcPatch base) x
            = auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgtPatch base)
              (x + AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                    (q := 2) (r := r) ιA noise)
          then (1 : ℝ) else 0) := by
    have hiff : ∀ srcRaw : SmallQuery 2 r,
        (ℓ (tgtPatch base, SmallQuery.canonQuery (srcRaw + noise))
            = ℓ (srcPatch base, SmallQuery.canonQuery srcRaw)
              + (SmallQuery.queryShift srcRaw - SmallQuery.queryShift (srcRaw + noise)))
        ↔
        (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (srcPatch base)
            (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
              (q := 2) (r := r) ιA srcRaw)
          = auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgtPatch base)
            (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                (q := 2) (r := r) ιA srcRaw +
             AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                (q := 2) (r := r) ιA noise)) := by
      intro srcRaw
      rw [auxiliaryPatchFoldedLongCodeTable_apply_equiv,
        ← SmallQuery.smallQueryLongCodePointEquiv_add,
        auxiliaryPatchFoldedLongCodeTable_apply_equiv]
      constructor
      · intro h; rw [h]; abel
      · intro h; linear_combination -h
    simp only [hiff]
    rw [Fintype.sum_equiv
        (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv (q := 2) (r := r) ιA)
        (fun srcRaw : SmallQuery 2 r => (uniformObservationWeight srcRaw : ℝ) *
          (if auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (srcPatch base)
                (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                  (q := 2) (r := r) ιA srcRaw)
              = auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgtPatch base)
                (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                    (q := 2) (r := r) ιA srcRaw +
                 AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                    (q := 2) (r := r) ιA noise)
            then (1 : ℝ) else 0))
        (fun x : LongCodePoint 2 R => ((Fintype.card (SmallQuery 2 r) : ℝ)⁻¹) *
          (if auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (srcPatch base) x
              = auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgtPatch base)
                (x + AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                      (q := 2) (r := r) ιA noise)
            then (1 : ℝ) else 0))
        (fun srcRaw => by simp only [uniformObservationWeight]; rfl)]
    rw [← Finset.mul_sum, Probability.avg, div_eq_inv_mul,
      Fintype.card_congr
        (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv (q := 2) (r := r) ιA)]
  rw [← hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun srcRaw _ => ?_)
  rw [SmallQuery.noiseWeight_coe]
  ring

/-- The projection satisfaction predicate equals the raw long-code table equality (the `queryShift`s
in `outputShift` cancel the `foldExtend` shifts). -/
theorem auxiliaryProjectionSampledSat_iff_table_eq
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (base : AffineProjectionQuotientEdge G r) (srcRaw noise : SmallQuery 2 r) :
    auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ
        { base := base, srcRaw := srcRaw, noise := noise }
    ↔
    auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
        (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
          (baseRepEdge (G := G) (r := r) base))
        (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
          (q := 2) (r := r) ιA srcRaw)
      =
    auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
        (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
          (baseRepEdge (G := G) (r := r) base))
        (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
          (q := 2) (r := r) ιA srcRaw +
         AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
          (q := 2) (r := r) ιA noise) := by
  rw [auxiliaryPatchFoldedLongCodeTable_apply_equiv,
    ← SmallQuery.smallQueryLongCodePointEquiv_add,
    auxiliaryPatchFoldedLongCodeTable_apply_equiv]
  show (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).sat ℓ
      ({ edge := { base := base, srcRaw := srcRaw, noise := noise } }) ↔ _
  simp only [Games.Unique.UG.sat, auxiliaryProjectionGame, auxiliaryProjectionSrc, auxiliaryProjectionTgt,
    nativeAddValueEquiv, auxiliaryProjectionSampledSrcPatch, auxiliaryProjectionSampledTgtPatch,
    baseRepEdge, ConsistencySubsampledEdge.srcQuery, ConsistencySubsampledEdge.tgtQuery,
    ConsistencySubsampledEdge.outputShift, ConsistencySubsampledEdge.tgtRaw, Equiv.coe_fn_mk]
  constructor
  · intro h; rw [h]; abel
  · intro h; linear_combination -h

/-- The source-query average of the projection indicator is the uniform long-code-point average of
the raw-table equality (reindex `srcRaw ↔ x` through `smallQueryLongCodePointEquiv`). -/
theorem auxiliaryProjectionInnerAvg
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (base : AffineProjectionQuotientEdge G r) (noise : SmallQuery 2 r) :
    (∑ srcRaw : SmallQuery 2 r, (uniformObservationWeight srcRaw : ℝ) *
        (if auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ
              { base := base, srcRaw := srcRaw, noise := noise }
          then (1 : ℝ) else 0))
      =
    Probability.avg (fun x : LongCodePoint 2 R =>
      if auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
              (baseRepEdge (G := G) (r := r) base)) x
          = auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
              (baseRepEdge (G := G) (r := r) base))
            (x + AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                  (q := 2) (r := r) ιA noise)
        then (1 : ℝ) else 0) := by
  classical
  simp only [auxiliaryProjectionSampledSat_iff_table_eq (G := G) (r := r) ιA hρ ℓ base]
  rw [Fintype.sum_equiv
      (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv (q := 2) (r := r) ιA)
      (fun srcRaw : SmallQuery 2 r => (uniformObservationWeight srcRaw : ℝ) *
        (if auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base))
              (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                (q := 2) (r := r) ιA srcRaw)
            = auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base))
              (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                  (q := 2) (r := r) ιA srcRaw +
               AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                  (q := 2) (r := r) ιA noise)
          then (1 : ℝ) else 0))
      (fun x : LongCodePoint 2 R => ((Fintype.card (SmallQuery 2 r) : ℝ)⁻¹) *
        (if auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base)) x
            = auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base))
              (x + AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
                    (q := 2) (r := r) ιA noise)
          then (1 : ℝ) else 0))
      (fun srcRaw => by simp only [uniformObservationWeight]; rfl)]
  rw [← Finset.mul_sum, Probability.avg, div_eq_inv_mul,
    Fintype.card_congr
      (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv (q := 2) (r := r) ιA)]

/--
**Projection-surface identity (no `hpoint`).**  For a fixed base quotient edge, the local-randomness
weighted average of the projection satisfaction indicator equals the identity-transport folded
cross-acceptance of the two endpoint folded patch tables. -/
theorem auxiliaryProjectionSatAvg_eq_crossAcceptance
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (base : AffineProjectionQuotientEdge G r) :
    (∑ srcRaw : SmallQuery 2 r, ∑ noise : SmallQuery 2 r,
        (uniformObservationWeight srcRaw : ℝ) * (SmallQuery.noiseWeight ιA hρ noise : ℝ) *
          (if auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ
                { base := base, srcRaw := srcRaw, noise := noise }
            then (1 : ℝ) else 0))
      =
    localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
      (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
        (auxiliaryProjectionSampledSrcPatch (G := G) (r := r) (baseRepEdge (G := G) (r := r) base)))
      (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
        (auxiliaryProjectionSampledTgtPatch (G := G) (r := r) (baseRepEdge (G := G) (r := r) base))) := by
  rw [AffineProjectionIncidenceCompressedEdge.localQuotientCrossAcceptance_refl_eq_sum_noise_shift,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun noise _ => ?_)
  rw [← auxiliaryProjectionInnerAvg (G := G) (r := r) ιA hρ ℓ base noise, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun srcRaw _ => ?_)
  rw [SmallQuery.noiseWeight_coe]
  ring

/-- **Projection weighted satisfied mass = base-weighted folded cross-acceptance** (no `hpoint`).
Combines the base-Fubini reduction with the proven projection-surface identity. -/
theorem auxiliaryProjectionWeightedMass_eq_baseSumCrossAcc
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    CompatibleEdgeMass.weightedMass (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ)
      = ∑ base : AffineProjectionQuotientEdge G r, (uniformEdgeWeight base : ℝ) *
          localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base)))
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base))) := by
  classical
  have heq : projectionSampledWeight (G := G) (r := r) ιA hρ
      = consistencySubsampledWeight (r := r) ιA hρ
          (fun e : AffineProjectionQuotientEdge G r => uniformEdgeWeight e) := rfl
  rw [CompatibleEdgeMass.weightedMass, heq, consistencySubsampled_weightedValue_eq_baseSum]
  refine Finset.sum_congr rfl (fun base _ => ?_)
  rw [auxiliaryProjectionSatAvg_eq_crossAcceptance (G := G) (r := r) ιA hρ ℓ base]

/-- The local-randomness weights sum to one (`∑ uobsW · noiseW = 1`). -/
theorem uniformObs_noiseWeight_sum_eq_one
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (∑ srcRaw : SmallQuery 2 r, ∑ noise : SmallQuery 2 r,
        (uniformObservationWeight srcRaw : ℝ) * (SmallQuery.noiseWeight ιA hρ noise : ℝ)) = 1 := by
  rw [← Finset.sum_mul_sum, uniformObservationWeight_sum_eq_one,
    SmallQuery.sum_noiseWeight_eq_one, mul_one]

/-- **Projection compressed value = base-weighted folded cross-acceptance** (no `hpoint`), for any
decoder whose folded local value on the patch tables is the cross-acceptance (the guarded folded
decoder with identity transport).  The `srcRaw`/`noise` average is trivial because the local value
depends only on the base patches. -/
theorem auxiliaryProjectionCompressedValue_eq_baseSumCrossAcc
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc : SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hconst : ∀ (base : AffineProjectionQuotientEdge G r) (srcRaw noise : SmallQuery 2 r),
      Dloc.localValue { base := base, srcRaw := srcRaw, noise := noise }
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
                (baseRepEdge (G := G) (r := r) base)))) :
    Dloc.compressedValue (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
        (auxiliaryProjectionSampledTgtPatch (G := G) (r := r))
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      = ∑ base : AffineProjectionQuotientEdge G r, (uniformEdgeWeight base : ℝ) *
          localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base)))
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
              (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
                (baseRepEdge (G := G) (r := r) base))) := by
  classical
  have heq : projectionSampledWeight (G := G) (r := r) ιA hρ
      = consistencySubsampledWeight (r := r) ιA hρ
          (fun e : AffineProjectionQuotientEdge G r => uniformEdgeWeight e) := rfl
  rw [SmallLocalPairListDecoder.compressedValue, heq,
    consistencySubsampled_weightedValue_eq_baseSum]
  refine Finset.sum_congr rfl (fun base _ => ?_)
  congr 1
  rw [Finset.sum_congr rfl (fun srcRaw _ => Finset.sum_congr rfl (fun noise _ => by
        rw [hconst base srcRaw noise]))]
  simp only [← Finset.sum_mul]
  rw [uniformObs_noiseWeight_sum_eq_one, one_mul]

/-- **The no-`hpoint` value equality.**  The projection game's weighted satisfied mass equals the
folded compressed value (both equal the base-weighted cross-acceptance).  This replaces the pointwise
`auxiliaryWeightedMass_le_foldedPairCompressedValue_of_pointwise` (which needed `hpoint`). -/
theorem auxiliaryProjectionWeightedMass_eq_compressedValue
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc : SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hconst : ∀ (base : AffineProjectionQuotientEdge G r) (srcRaw noise : SmallQuery 2 r),
      Dloc.localValue { base := base, srcRaw := srcRaw, noise := noise }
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
                (baseRepEdge (G := G) (r := r) base)))) :
    CompatibleEdgeMass.weightedMass (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (auxiliaryProjectionSampledSat (G := G) (r := r) ιA hρ ℓ)
      = Dloc.compressedValue (projectionSampledWeight (G := G) (r := r) ιA hρ)
          (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
          (auxiliaryProjectionSampledTgtPatch (G := G) (r := r))
          (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch) := by
  rw [auxiliaryProjectionWeightedMass_eq_baseSumCrossAcc (G := G) (r := r) ιA hρ ℓ,
    auxiliaryProjectionCompressedValue_eq_baseSumCrossAcc (G := G) (r := r) ιA hρ Dloc ℓ hconst]

/-- **No-`hpoint` projection value bound.**  From the value equality and the existing folded
list-decoder bound: `V_P ≤ τ + (1 − τ)·listCompatibleMass`, with NO pointwise hypothesis (only the
guarded-decoder folded-value property `hconst`). -/
theorem auxiliaryProjectionGame_value_le_tau_add_listCompatibleMass
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc : SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hconst : ∀ (base : AffineProjectionQuotientEdge G r) (srcRaw noise : SmallQuery 2 r),
      Dloc.localValue { base := base, srcRaw := srcRaw, noise := noise }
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
                (baseRepEdge (G := G) (r := r) base)))) :
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ
      ≤ Dloc.tau + (1 - Dloc.tau) *
          auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA hρ Dloc ℓ := by
  rw [auxiliaryProjectionGame_value_eq_sampledMass (G := G) (r := r) ιA hρ ℓ,
    auxiliaryProjectionWeightedMass_eq_compressedValue (G := G) (r := r) ιA hρ Dloc ℓ hconst]
  exact auxiliaryProjectionFoldedPairListValue_le_tau_add_listCompatibleMass
    (G := G) (r := r) ιA hρ Dloc ℓ

/-! ### Generic value-bridge framework (shared by all five component surfaces)

Each component surface is `weightedMass (consistencySubsampledWeight baseWeight) satFn` over
`ConsistencySubsampledEdge Base r`, with `satFn` unfolding (via `hsat`) to the explicit consistency
equation.  The two bridges below — `weightedMass = base-weighted crossAcc` and
`compressedValue = base-weighted crossAcc` — give `weightedMass = compressedValue` (no `hpoint`) for
*any* such surface. -/

/-- **Generic weightedMass = base-weighted crossAcceptance** (given the surface's `sat` unfolds to the
explicit consistency equation `hsat`). -/
theorem consistencySubsampled_weightedMass_eq_baseSumCrossAcc
    {Base : Type*} [Fintype Base]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : Base → NNReal)
    (srcPatch tgtPatch : Base → AuxiliaryMixedGrassmannPatchVertex G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (satFn : ConsistencySubsampledEdge Base r → Prop) [DecidablePred satFn]
    (hsat : ∀ e : ConsistencySubsampledEdge Base r, satFn e ↔
        (ℓ (tgtPatch e.base, SmallQuery.canonQuery (e.srcRaw + e.noise))
          = ℓ (srcPatch e.base, SmallQuery.canonQuery e.srcRaw)
            + (SmallQuery.queryShift e.srcRaw - SmallQuery.queryShift (e.srcRaw + e.noise)))) :
    CompatibleEdgeMass.weightedMass (consistencySubsampledWeight (r := r) ιA hρ baseWeight) satFn
      = ∑ base : Base, (baseWeight base : ℝ) *
          localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (srcPatch base))
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (tgtPatch base)) := by
  classical
  rw [CompatibleEdgeMass.weightedMass, consistencySubsampled_weightedValue_eq_baseSum]
  refine Finset.sum_congr rfl (fun base _ => ?_)
  rw [Finset.sum_congr rfl (fun srcRaw _ => Finset.sum_congr rfl (fun noise _ => by
        rw [if_congr (hsat { base := base, srcRaw := srcRaw, noise := noise }) rfl rfl])),
    consistencySubsampledSatAvg_eq_crossAcceptance (G := G) (r := r) ιA hρ ℓ srcPatch tgtPatch base]

/-- **Generic compressedValue = base-weighted crossAcceptance** (given the decoder's folded local
value on the patch tables is the cross-acceptance, `hconst`). -/
theorem consistencySubsampled_compressedValue_eq_baseSumCrossAcc
    {Base : Type*} [Fintype Base]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : Base → NNReal)
    (srcPatch tgtPatch : ConsistencySubsampledEdge Base r → AuxiliaryMixedGrassmannPatchVertex G r)
    (basePatchSrc basePatchTgt : Base → AuxiliaryMixedGrassmannPatchVertex G r)
    (Dloc : SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ConsistencySubsampledEdge Base r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hconst : ∀ (base : Base) (srcRaw noise : SmallQuery 2 r),
      Dloc.localValue { base := base, srcRaw := srcRaw, noise := noise }
          (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (srcPatch { base := base, srcRaw := srcRaw, noise := noise }))
          (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (tgtPatch { base := base, srcRaw := srcRaw, noise := noise }))
        = localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (basePatchSrc base))
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (basePatchTgt base))) :
    Dloc.compressedValue (consistencySubsampledWeight (r := r) ιA hρ baseWeight) srcPatch tgtPatch
        (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch)
      = ∑ base : Base, (baseWeight base : ℝ) *
          localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (basePatchSrc base))
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (basePatchTgt base)) := by
  classical
  rw [SmallLocalPairListDecoder.compressedValue, consistencySubsampled_weightedValue_eq_baseSum]
  refine Finset.sum_congr rfl (fun base _ => ?_)
  congr 1
  rw [Finset.sum_congr rfl (fun srcRaw _ => Finset.sum_congr rfl (fun noise _ => by
        rw [hconst base srcRaw noise]))]
  simp only [← Finset.sum_mul]
  rw [uniformObs_noiseWeight_sum_eq_one, one_mul]

/-- **Generic no-`hpoint` value equality** `weightedMass = compressedValue` for any component surface
(combines the two base-sum bridges). -/
theorem consistencySubsampled_weightedMass_eq_compressedValue
    {Base : Type*} [Fintype Base]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : Base → NNReal)
    (basePatchSrc basePatchTgt : Base → AuxiliaryMixedGrassmannPatchVertex G r)
    (srcPatchE tgtPatchE : ConsistencySubsampledEdge Base r → AuxiliaryMixedGrassmannPatchVertex G r)
    (Dloc : SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ConsistencySubsampledEdge Base r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (satFn : ConsistencySubsampledEdge Base r → Prop) [DecidablePred satFn]
    (hsat : ∀ e : ConsistencySubsampledEdge Base r, satFn e ↔
        (ℓ (basePatchTgt e.base, SmallQuery.canonQuery (e.srcRaw + e.noise))
          = ℓ (basePatchSrc e.base, SmallQuery.canonQuery e.srcRaw)
            + (SmallQuery.queryShift e.srcRaw - SmallQuery.queryShift (e.srcRaw + e.noise))))
    (hconst : ∀ (base : Base) (srcRaw noise : SmallQuery 2 r),
      Dloc.localValue { base := base, srcRaw := srcRaw, noise := noise }
          (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (srcPatchE { base := base, srcRaw := srcRaw, noise := noise }))
          (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
            (tgtPatchE { base := base, srcRaw := srcRaw, noise := noise }))
        = localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (basePatchSrc base))
            (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ (basePatchTgt base))) :
    CompatibleEdgeMass.weightedMass (consistencySubsampledWeight (r := r) ιA hρ baseWeight) satFn
      = Dloc.compressedValue (consistencySubsampledWeight (r := r) ιA hρ baseWeight)
          srcPatchE tgtPatchE
          (fun patch => auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ patch) := by
  rw [consistencySubsampled_weightedMass_eq_baseSumCrossAcc (G := G) (r := r) ιA hρ baseWeight
      basePatchSrc basePatchTgt ℓ satFn hsat,
    consistencySubsampled_compressedValue_eq_baseSumCrossAcc (G := G) (r := r) ιA hρ baseWeight
      srcPatchE tgtPatchE basePatchSrc basePatchTgt Dloc ℓ hconst]

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
