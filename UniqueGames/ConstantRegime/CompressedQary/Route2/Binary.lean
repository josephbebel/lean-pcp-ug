import UniqueGames.ConstantRegime.CompressedQary.Route2.Gap

/-!
# Binary route-2 incidence endpoint

The current source outer construction is binary.  This file specializes the folded route-2 gap
endpoint to `q = 2`, where the honest local cross value is `(1 + ρ) / 2`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

/-- In the binary case, `ρ ≥ 1 - ε` gives the local `ε / 2` completeness bound. -/
theorem binary_cross_dictatorCompleteness_ge_one_sub_half
    {ρ ε : ℝ} (hρ : 1 - ε ≤ ρ) :
    1 - ε / 2 ≤ (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
  norm_num
  nlinarith

/--
Binary folded route-2 constant gap.  This is the current q=2 route endpoint before the final
deterministic UG expansion: choose `ρ ≥ 1 - ε` for completeness, and use the half-baseline
two-sided stitching budget for soundness.
-/
theorem incidenceFoldedCrossPairListDecoder_binary_route2_constantGap_ge_one_sub_epsilon
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρnear : 1 - ε ≤ ρ)
    (Dcross :
      UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    [Nonempty (QuotientPatch 2 G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (houterComplete : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - ε / 2 ≤ G.value labU labV)
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity 2 r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (houterSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (∃ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable 2 R,
      1 - ε ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable 2 R,
      SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  exact incidenceFoldedCrossPairListDecoder_route2_constantGap_ge_one_sub_epsilon
    (G := G) (r := r) ιA hρ0 hρ1 Dcross
    hε0 hε2 houterComplete
    (binary_cross_dictatorCompleteness_ge_one_sub_half hρnear)
    hη0 hγ hτ hη hs0 houterContribution houterSound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
