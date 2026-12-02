import UniqueGames.ConstantRegime.CompressedQary.Incidence.NoiseWeight
import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.FoldedWeightedSoundness

/-!
# Kernel-weighted folded incidence UG soundness

This specializes the weighted folded-UG soundness bridge to the kernel-weighted incidence sampler.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
Conditional route-2 soundness for a folded deterministic incidence UG expansion sampled with the
`ρ`-noise kernel on the local-noise coordinate.
-/
theorem affineProjectionIncidenceFoldedCompressedUG_value_le_eleven_sixteen_noiseWeighted_of_sat_le_rawFoldedLocal
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (tableMap :
      AffineProjectionIncidenceCompressedEdge G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hpoint :
      ∀ ℓ :
        AffineProjectionIncidenceVertex G r →
          FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        route2UGSatIndicator
            (affineProjectionIncidenceFoldedCompressedUG
              (G := G) (r := r) ιA
              (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
              tableMap)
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
          (G := G) (r := r) ιA
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          tableMap).val ℓ
        ≤ 11 / 16 := by
  exact
    affineProjectionIncidenceFoldedCompressedUG_value_le_eleven_sixteen_weighted_of_sat_le_rawFoldedLocal
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      tableMap
      (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      (incidenceNoiseWeight_incidenceMarginalDominated (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      hpoint hη0 hγ hτ hη hs0 houterContribution houterSound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
