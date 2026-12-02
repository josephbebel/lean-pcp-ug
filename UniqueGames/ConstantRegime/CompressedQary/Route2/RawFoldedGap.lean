import UniqueGames.ConstantRegime.CompressedQary.Incidence.RawFoldedDecoder
import UniqueGames.ConstantRegime.CompressedQary.Route2.Binary

/-!
# Route-2 raw folded incidence gap

This transports the folded local route-2 gap theorem to the incidence sampler's native table-label
representation, restricted to folded raw tables.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Route-2 constant gap for native folded raw incidence table labels. -/
theorem incidenceRawFoldedCrossPairListDecoder_route2_constantGap
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (houterComplete : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - εout ≤ G.value labU labV)
    (hlocal : 1 - εloc ≤ (1 / q : ℝ) + ρ * (1 - 1 / q))
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (houterSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (∃ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      1 - εout - εloc ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  rcases incidenceFoldedCrossPairListDecoder_route2_constantGap
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hεout0 hεloc0 hεloc1 houterComplete hlocal
      hη0 hγ hτ hη hs0 houterContribution houterSound with
    ⟨hcomplete, hsound⟩
  constructor
  · rcases hcomplete with ⟨ℓ, hℓ⟩
    refine ⟨fun v => (foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA).symm (ℓ v), ?_⟩
    simpa [incidenceRawFoldedCrossPairListDecoder_compressedValue_eq] using hℓ
  · intro ℓ
    have hfolded :=
      hsound (fun v => foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA (ℓ v))
    simpa [incidenceRawFoldedCrossPairListDecoder_compressedValue_eq] using hfolded

/-- ε/2 completeness variant for native folded raw incidence table labels. -/
theorem incidenceRawFoldedCrossPairListDecoder_route2_constantGap_ge_one_sub_epsilon
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty (QuotientPatch q G.b r)]
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (houterComplete : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - ε / 2 ≤ G.value labU labV)
    (hlocal : 1 - ε / 2 ≤ (1 / q : ℝ) + ρ * (1 - 1 / q))
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (houterSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (∃ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      1 - ε ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  rcases incidenceFoldedCrossPairListDecoder_route2_constantGap_ge_one_sub_epsilon
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hε0 hε2 houterComplete hlocal
      hη0 hγ hτ hη hs0 houterContribution houterSound with
    ⟨hcomplete, hsound⟩
  constructor
  · rcases hcomplete with ⟨ℓ, hℓ⟩
    refine ⟨fun v => (foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA).symm (ℓ v), ?_⟩
    simpa [incidenceRawFoldedCrossPairListDecoder_compressedValue_eq] using hℓ
  · intro ℓ
    have hfolded :=
      hsound (fun v => foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA (ℓ v))
    simpa [incidenceRawFoldedCrossPairListDecoder_compressedValue_eq] using hfolded

/-- Binary q=2 route-2 endpoint for native folded raw incidence table labels. -/
theorem incidenceRawFoldedCrossPairListDecoder_binary_route2_constantGap_ge_one_sub_epsilon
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
    (∃ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := 2) (r := r) ιA,
      1 - ε ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := 2) (r := r) ιA,
      SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  exact incidenceRawFoldedCrossPairListDecoder_route2_constantGap_ge_one_sub_epsilon
    (G := G) (r := r) ιA hρ0 hρ1 Dcross
    hε0 hε2 houterComplete
    (binary_cross_dictatorCompleteness_ge_one_sub_half hρnear)
    hη0 hγ hτ hη hs0 houterContribution houterSound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
