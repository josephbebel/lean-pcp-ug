import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Domination

/-!
# Projection-compatible mass for auxiliary full-atlas lists

For projection edges, the local quotient transport is intended to be the identity after canonical
normalization.  This file proves the mass identification used by the list-cover route under that
explicit identity-transport hypothesis.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasListProjectionMass :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasListProjectionMass : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
Sampled projection weights marginalize to the uniform base quotient-edge weights for every
base-edge event.
-/
theorem projectionSampledWeight_weightedMass_basePredicate
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (pred : AffineProjectionQuotientEdge G r → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (fun e : ProjectionSampledEdge G r => pred e.base)
      =
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        pred := by
  classical
  let indicator : AffineProjectionQuotientEdge G r → ℝ :=
    fun e => if pred e then (1 : ℝ) else 0
  have hraw :
      (∑ x : SmallQuery 2 r, (uniformObservationWeight x : ℝ)) = 1 :=
    uniformObservationWeight_sum_eq_one
  have hnoise :
      (∑ η : SmallQuery 2 r, (SmallQuery.noiseWeight ιA hρ η : ℝ)) = 1 :=
    SmallQuery.sum_noiseWeight_eq_one (q := 2) (r := r) (R := R) ιA hρ
  have hsum_equiv :
      (∑ e : ProjectionSampledEdge G r,
          (projectionSampledWeight (G := G) (r := r) ιA hρ e : ℝ) *
            (if pred e.base then (1 : ℝ) else 0)) =
        ∑ p : (AffineProjectionQuotientEdge G r × SmallQuery 2 r) × SmallQuery 2 r,
          ((uniformEdgeWeight p.1.1 : ℝ) *
              (uniformObservationWeight p.1.2 : ℝ) *
              (SmallQuery.noiseWeight ιA hρ p.2 : ℝ)) *
            indicator p.1.1 := by
    exact Fintype.sum_equiv
      (ProjectionSampledEdge.equivProd (G := G) (r := r))
      (fun e : ProjectionSampledEdge G r =>
        (projectionSampledWeight (G := G) (r := r) ιA hρ e : ℝ) *
          (if pred e.base then (1 : ℝ) else 0))
      (fun p : (AffineProjectionQuotientEdge G r × SmallQuery 2 r) × SmallQuery 2 r =>
        ((uniformEdgeWeight p.1.1 : ℝ) *
            (uniformObservationWeight p.1.2 : ℝ) *
            (SmallQuery.noiseWeight ιA hρ p.2 : ℝ)) *
          indicator p.1.1)
      (by
        intro e
        cases e
        rfl)
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  rw [hsum_equiv, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro base _
  calc
    ∑ srcRaw : SmallQuery 2 r, ∑ noise : SmallQuery 2 r,
        ((uniformEdgeWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) *
            (SmallQuery.noiseWeight ιA hρ noise : ℝ)) *
          indicator base
      =
        ∑ srcRaw : SmallQuery 2 r,
          (uniformEdgeWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) *
            indicator base := by
          apply Finset.sum_congr rfl
          intro srcRaw _
          calc
            ∑ noise : SmallQuery 2 r,
                ((uniformEdgeWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) *
                    (SmallQuery.noiseWeight ιA hρ noise : ℝ)) *
                  indicator base
                =
              ((uniformEdgeWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) *
                  indicator base) *
                ∑ noise : SmallQuery 2 r,
                  (SmallQuery.noiseWeight ιA hρ noise : ℝ) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro noise _
                ring
            _ =
              (uniformEdgeWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) *
                indicator base := by
                rw [hnoise]
                ring
    _ =
        (uniformEdgeWeight base : ℝ) * indicator base := by
          calc
            ∑ srcRaw : SmallQuery 2 r,
                (uniformEdgeWeight base : ℝ) * (uniformObservationWeight srcRaw : ℝ) *
                  indicator base
                =
              ((uniformEdgeWeight base : ℝ) * indicator base) *
                ∑ srcRaw : SmallQuery 2 r, (uniformObservationWeight srcRaw : ℝ) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro srcRaw _
                ring
            _ = (uniformEdgeWeight base : ℝ) * indicator base := by
                rw [hraw]
                ring

/--
For identity transported projection edges, auxiliary sampled list compatibility is exactly ordinary
base quotient-edge list compatibility.
-/
theorem auxiliaryProjectionListCompatible_iff_base_of_theta_id
    {EdgeDecoder :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r)}
    (lists : AuxiliaryPatchListDecoded G r)
    (hθ : ∀ e a, EdgeDecoder.theta e a = a)
    (e : ProjectionSampledEdge G r) :
    auxiliaryPatchListEdgeCompatible (G := G) (r := r) lists
        (auxiliaryProjectionSampledSrcPatch (G := G) (r := r))
        (auxiliaryProjectionSampledTgtPatch (G := G) (r := r))
        EdgeDecoder.theta e
      ↔
    listProjectionCompatible
      (auxiliaryProjectionLeftList (G := G) (r := r) lists)
      (auxiliaryProjectionRightList (G := G) (r := r) lists)
      e.base := by
  constructor
  · rintro ⟨a, ha, hright⟩
    refine ⟨a, ?_, ?_⟩
    · simpa [auxiliaryProjectionSampledSrcPatch, auxiliaryProjectionSrc,
        auxiliaryProjectionLeftList] using ha
    · simpa [hθ e a, auxiliaryProjectionSampledTgtPatch, auxiliaryProjectionTgt,
        auxiliaryProjectionRightList] using hright
  · rintro ⟨a, haLeft, haRight⟩
    refine ⟨a, ?_, ?_⟩
    · simpa [auxiliaryProjectionSampledSrcPatch, auxiliaryProjectionSrc,
        auxiliaryProjectionLeftList] using haLeft
    · simpa [hθ e a, auxiliaryProjectionSampledTgtPatch, auxiliaryProjectionTgt,
        auxiliaryProjectionRightList] using haRight

/--
Projection list-compatible mass from an identity-transport local decoder is the base-edge
list-compatible mass used by projection stitching.
-/
theorem auxiliaryProjectionListCompatibleMass_eq_base_of_theta_id
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace 2 r) (LongCodeFunc 2 R) (ProjectionSampledEdge G r))
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (hθ : ∀ e a, Dloc.theta e a = a) :
    auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA hρ Dloc ℓ =
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible
          (auxiliaryProjectionLeftList (G := G) (r := r)
            (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ))
          (auxiliaryProjectionRightList (G := G) (r := r)
            (auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ))) := by
  classical
  let lists :=
    auxiliaryPatchListDecodedOfLongCodeDecoder (G := G) (r := r) ιA Dloc ℓ
  calc
    auxiliaryProjectionListCompatibleMass (G := G) (r := r) ιA hρ Dloc ℓ
        =
      CompatibleEdgeMass.weightedMass
        (projectionSampledWeight (G := G) (r := r) ιA hρ)
        (fun e : ProjectionSampledEdge G r =>
          listProjectionCompatible
            (auxiliaryProjectionLeftList (G := G) (r := r) lists)
            (auxiliaryProjectionRightList (G := G) (r := r) lists)
            e.base) := by
          unfold auxiliaryProjectionListCompatibleMass auxiliaryPatchListEdgeCompatibleMass
          exact CompatibleEdgeMass.weightedMass_congr
            (projectionSampledWeight (G := G) (r := r) ιA hρ)
            (fun e => by
              exact auxiliaryProjectionListCompatible_iff_base_of_theta_id
                (G := G) (r := r) (EdgeDecoder := Dloc) lists hθ e)
    _ =
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible
          (auxiliaryProjectionLeftList (G := G) (r := r) lists)
          (auxiliaryProjectionRightList (G := G) (r := r) lists)) := by
          exact projectionSampledWeight_weightedMass_basePredicate
            (G := G) (r := r) ιA hρ
            (listProjectionCompatible
              (auxiliaryProjectionLeftList (G := G) (r := r) lists)
              (auxiliaryProjectionRightList (G := G) (r := r) lists))

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
