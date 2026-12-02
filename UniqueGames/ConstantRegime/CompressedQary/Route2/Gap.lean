import UniqueGames.ConstantRegime.CompressedQary.Route2.Completeness

/-!
# Route-2 folded incidence constant gap

This file combines the folded honest-completeness theorem with the existing two-sided stitching
soundness theorem.  The result is still stated for the folded local compressed value; turning this
into the final deterministic `Games.Unique.UG` remains the separate expansion bridge.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
Route-2 folded local constant gap.  Under outer completeness, outer soundness, a near-one honest
local cross value, and the half-baseline soundness budget, the folded incidence local game has
YES value at least `1 - εout - εloc` and NO value at most `11 / 16`.
-/
theorem incidenceFoldedCrossPairListDecoder_route2_constantGap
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
    (∃ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R,
      1 - εout - εloc ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R,
      SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  let Dloc :=
    incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross
  constructor
  · exact exists_incidenceFoldedCrossPairListDecoder_honest_completeness
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hεout0 hεloc0 hεloc1 houterComplete hlocal
  · intro ℓ
    have hτD : Dloc.tau ≤ 1 / 2 + γ := by
      simpa [Dloc, incidenceFoldedCrossPairListDecoder] using hτ
    exact incidencePairDecoder_value_le_eleven_sixteen_twoSided_of_half_baseline_budget
      (G := G) Dloc leftVertex rightVertex ℓ
      hη0 hγ hτD hη hs0 houterContribution houterSound

/-- ε/2 completeness variant of the folded route-2 constant-gap theorem. -/
theorem incidenceFoldedCrossPairListDecoder_route2_constantGap_ge_one_sub_epsilon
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
    (∃ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R,
      1 - ε ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ : AffineProjectionIncidenceVertex G r → FoldedLongCodeTable q R,
      SmallLocalPairListDecoder.compressedValue
          (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (uniformWeight (G := G) (r := r))
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  let Dloc :=
    incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross
  constructor
  · exact exists_incidenceFoldedCrossPairListDecoder_honest_completeness_ge_one_sub_epsilon
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hε0 hε2 houterComplete hlocal
  · intro ℓ
    have hτD : Dloc.tau ≤ 1 / 2 + γ := by
      simpa [Dloc, incidenceFoldedCrossPairListDecoder] using hτ
    exact incidencePairDecoder_value_le_eleven_sixteen_twoSided_of_half_baseline_budget
      (G := G) Dloc leftVertex rightVertex ℓ
      hη0 hγ hτD hη hs0 houterContribution houterSound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
