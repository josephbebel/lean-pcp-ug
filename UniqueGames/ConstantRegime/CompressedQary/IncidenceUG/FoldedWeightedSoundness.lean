import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.FoldedBridge
import UniqueGames.ConstantRegime.CompressedQary.Incidence.TwoSidedWeighted

/-!
# Weighted conditional folded incidence UG soundness

This is the weighted analogue of `...IncidenceFoldedUGSoundness`: it is the bridge needed for a
future deterministic expansion whose local-noise coordinate is sampled from the `ρ`-noise kernel
rather than uniformly.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
Conditional route-2 soundness for a weighted folded deterministic incidence UG expansion whose
satisfaction indicator is pointwise dominated by the raw-folded local cross value.
-/
theorem affineProjectionIncidenceFoldedCompressedUG_value_le_eleven_sixteen_weighted_of_sat_le_rawFoldedLocal
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (tableMap :
      AffineProjectionIncidenceCompressedEdge G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hpoint :
      ∀ ℓ :
        AffineProjectionIncidenceVertex G r →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        route2UGSatIndicator
            (affineProjectionIncidenceFoldedCompressedUG
              (G := G) (r := r) ιA w tableMap)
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
          (G := G) (r := r) ιA w tableMap).val ℓ
        ≤ 11 / 16 := by
  intro ℓ
  let Dloc :=
    incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross
  have hUG_le :
      (affineProjectionIncidenceFoldedCompressedUG
          (G := G) (r := r) ιA w tableMap).val ℓ
        ≤
      Dloc.compressedValue w leftVertex rightVertex ℓ :=
    affineProjectionIncidenceFoldedCompressedUG_value_le_rawFoldedCompressedValue_of_sat_le_local
      (G := G) (r := r) ιA Dloc w tableMap ℓ hsum
      (by
        intro e
        exact hpoint ℓ e)
  have hτD : Dloc.tau ≤ 1 / 2 + γ := by
    simpa [Dloc, incidenceRawFoldedCrossPairListDecoder,
      SmallLocalPairListDecoder.pullbackTableEquiv, incidenceFoldedCrossPairListDecoder]
      using hτ
  have hlocal_sound :
      Dloc.compressedValue w leftVertex rightVertex ℓ
        ≤ 11 / 16 :=
    incidencePairDecoder_value_le_eleven_sixteen_twoSided_weighted_of_half_baseline_budget
      (G := G) Dloc w leftVertex rightVertex ℓ
      hη0 hsum hmarg hγ hτD hη hs0 houterContribution houterSound
  exact le_trans hUG_le hlocal_sound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
