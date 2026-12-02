import UniqueGames.ConstantRegime.CompressedQary.Incidence.RawFoldedDecoder

/-!
# Folded incidence UG bridge

This file gives the deterministic-expansion step a precise target: a native `Games.Unique.UG` whose label
alphabet is the folded subtype of incidence table labels.  The value-alignment theorem is
conditional on the pointwise implication from deterministic satisfaction to the local decoder
value, which is the remaining construction-specific obligation.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Incidence compressed Unique Games skeleton over native folded raw table labels. -/
def affineProjectionIncidenceFoldedCompressedUG
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (tableMap :
      AffineProjectionIncidenceCompressedEdge G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    Games.Unique.UG
      (AffineProjectionIncidenceVertex G r)
      (FoldedIncidenceTableLabel (q := q) (r := r) ιA)
      (AffineProjectionIncidenceCompressedEdge G r) where
  src := leftVertex
  tgt := rightVertex
  π := tableMap
  w := w

/--
If every satisfied deterministic folded incidence-UG edge is pointwise accepted by a local folded
decoder value, then the deterministic UG value is bounded by the corresponding raw-folded
compressed local value.
-/
theorem affineProjectionIncidenceFoldedCompressedUG_value_le_rawFoldedCompressedValue_of_sat_le_local
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        (FoldedIncidenceTableLabel (q := q) (r := r) ιA)
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (tableMap :
      AffineProjectionIncidenceCompressedEdge G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hpoint :
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        route2UGSatIndicator
            (affineProjectionIncidenceFoldedCompressedUG (G := G) (r := r) ιA w tableMap)
            ℓ e
          ≤
        Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))) :
    (affineProjectionIncidenceFoldedCompressedUG (G := G) (r := r) ιA w tableMap).val ℓ ≤
      Dloc.compressedValue w leftVertex rightVertex ℓ := by
  classical
  let H :=
    affineProjectionIncidenceFoldedCompressedUG
      (G := G) (r := r) ιA w tableMap
  have htot : (H.tot : ℝ) = 1 := by
    dsimp [H, affineProjectionIncidenceFoldedCompressedUG, Games.Unique.UG.tot]
    rw [NNReal.coe_sum]
    exact hsum
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  have hsum_le :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e) ≤
        ∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) *
            Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e)) := by
    refine Finset.sum_le_sum ?_
    intro e _
    exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg (H.w e))
  calc
    (affineProjectionIncidenceFoldedCompressedUG (G := G) (r := r) ιA w tableMap).val ℓ
        =
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e) / (H.tot : ℝ) := by
        rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos]
        rw [route2UGSatWeight_coe_eq_sum_weight_mul_satIndicator]
    _ ≤
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) *
            Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))) / (H.tot : ℝ) := by
        exact div_le_div_of_nonneg_right hsum_le (le_of_lt hpos)
    _ =
      Dloc.compressedValue w leftVertex rightVertex ℓ := by
        unfold SmallLocalPairListDecoder.compressedValue CompatibleEdgeMass.weightedValue
        change
          (∑ e : AffineProjectionIncidenceCompressedEdge G r,
              (w e : ℝ) *
                Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))) /
              (H.tot : ℝ)
            =
          ∑ e : AffineProjectionIncidenceCompressedEdge G r,
              (w e : ℝ) *
                Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))
        rw [htot, div_one]

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
