import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.FoldedBridge

/-!
# Conditional folded incidence UG soundness

This file connects the folded `Games.Unique.UG` skeleton to the route-2 two-sided stitching soundness
theorem.  The only construction-specific assumption left explicit is the pointwise implication
from deterministic UG satisfaction to the local raw-folded cross value.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
Conditional route-2 soundness for any folded deterministic incidence UG expansion whose
satisfaction indicator is pointwise dominated by the raw-folded local cross value.
-/
theorem affineProjectionIncidenceFoldedCompressedUG_value_le_eleven_sixteen_of_sat_le_rawFoldedLocal
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (tableMap :
      AffineProjectionIncidenceCompressedEdge G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    (hpoint :
      ∀ ℓ :
        AffineProjectionIncidenceVertex G r →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        route2UGSatIndicator
            (affineProjectionIncidenceFoldedCompressedUG
              (G := G) (r := r) ιA (uniformWeight (G := G) (r := r)) tableMap)
            ℓ e
          ≤
        (incidenceRawFoldedCrossPairListDecoder
          (G := G) (r := r) ιA hρ0 hρ1 Dcross).localValue
            e (ℓ (leftVertex e)) (ℓ (rightVertex e)))
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (houterSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      (affineProjectionIncidenceFoldedCompressedUG
          (G := G) (r := r) ιA (uniformWeight (G := G) (r := r)) tableMap).val ℓ
        ≤ 11 / 16 := by
  intro ℓ
  let Dloc :=
    incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross
  have hUG_le :
      (affineProjectionIncidenceFoldedCompressedUG
          (G := G) (r := r) ιA (uniformWeight (G := G) (r := r)) tableMap).val ℓ
        ≤
      Dloc.compressedValue
        (uniformWeight (G := G) (r := r)) leftVertex rightVertex ℓ :=
    affineProjectionIncidenceFoldedCompressedUG_value_le_rawFoldedCompressedValue_of_sat_le_local
      (G := G) (r := r) ιA Dloc (uniformWeight (G := G) (r := r)) tableMap ℓ
      uniformWeight_sum_eq_one
      (by
        intro e
        exact hpoint ℓ e)
  have hτD : Dloc.tau ≤ 1 / 2 + γ := by
    simpa [Dloc, incidenceRawFoldedCrossPairListDecoder,
      SmallLocalPairListDecoder.pullbackTableEquiv, incidenceFoldedCrossPairListDecoder]
      using hτ
  have hlocal_sound :
      Dloc.compressedValue
          (uniformWeight (G := G) (r := r)) leftVertex rightVertex ℓ
        ≤ 11 / 16 :=
    incidencePairDecoder_value_le_eleven_sixteen_twoSided_of_half_baseline_budget
      (G := G) Dloc leftVertex rightVertex ℓ
      hη0 hγ hτD hη hs0 houterContribution houterSound
  exact le_trans hUG_le hlocal_sound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
