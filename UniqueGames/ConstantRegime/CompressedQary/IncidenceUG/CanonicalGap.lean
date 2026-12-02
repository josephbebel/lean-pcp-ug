import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.CanonicalCompleteness
import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.CanonicalSoundness

/-!
# Conditional canonical incidence UG constant gap

This file assembles the canonical-slice deterministic UG route up to the exact remaining local
analytic obligation: a pair-list decoder for the fixed-noise shifted canonical value.  The
canonical deterministic edge samples the local-noise vector, so the soundness bridge lands in an
average of fixed-noise shifted acceptances, not in the already-proved noise-averaged shifted cross
value.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- The fixed-noise shifted local value induced by one canonical incidence edge. -/
def incidenceCanonicalShiftedFixedNoiseLocalValue
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (T U : CanonicalFoldedLongCodeTable q R) : ℝ :=
  canonicalFixedNoiseShiftedAcceptance (q := q)
    (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise) T U

/--
The weighted fixed-noise shifted value is exactly the compressed value of any local decoder whose
local value field is the fixed-noise shifted canonical acceptance.
-/
theorem incidenceCanonicalShiftedFixedNoiseValue_eq_compressedValue
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        (CanonicalFoldedLongCodeTable q R)
        (AffineProjectionIncidenceCompressedEdge G r))
    (hlocal :
      Dloc.localValue =
        incidenceCanonicalShiftedFixedNoiseLocalValue (G := G) (r := r) ιA)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R) :
    incidenceCanonicalShiftedFixedNoiseValue (G := G) (r := r) ιA w ℓ =
      Dloc.compressedValue w leftVertex rightVertex ℓ := by
  unfold incidenceCanonicalShiftedFixedNoiseValue
    SmallLocalPairListDecoder.compressedValue
    CompatibleEdgeMass.weightedValue
  rw [hlocal]
  rfl

/--
Canonical UG value is bounded by the compressed value of a decoder for the fixed-noise shifted
canonical local value.
-/
theorem affineProjectionIncidenceCanonicalUG_value_le_shiftedFixedNoisePairDecoderValue
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        (CanonicalFoldedLongCodeTable q R)
        (AffineProjectionIncidenceCompressedEdge G r))
    (hlocal :
      Dloc.localValue =
        incidenceCanonicalShiftedFixedNoiseLocalValue (G := G) (r := r) ιA)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R) :
    (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).val ℓ ≤
      Dloc.compressedValue w leftVertex rightVertex ℓ := by
  have hvalue :=
    affineProjectionIncidenceCanonicalUG_value_le_shiftedFixedNoiseValue
      (G := G) (r := r) ιA w hsum ℓ
  rw [incidenceCanonicalShiftedFixedNoiseValue_eq_compressedValue
    (G := G) (r := r) ιA w Dloc hlocal ℓ] at hvalue
  exact hvalue

/--
Canonical UG soundness after weighted two-sided stitching, assuming the fixed-noise shifted
canonical local value has a pair-list decoder.
-/
theorem affineProjectionIncidenceCanonicalUG_value_le_tau_eta_outerSound_of_shiftedFixedNoiseDecoder
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        (CanonicalFoldedLongCodeTable q R)
        (AffineProjectionIncidenceCompressedEdge G r))
    (hlocal :
      Dloc.localValue =
        incidenceCanonicalShiftedFixedNoiseLocalValue (G := G) (r := r) ιA)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R)
    {η s : ℝ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).val ℓ
      ≤
    Dloc.tau + (1 - Dloc.tau) *
      (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s) := by
  exact le_trans
    (affineProjectionIncidenceCanonicalUG_value_le_shiftedFixedNoisePairDecoderValue
      (G := G) (r := r) ιA w hsum Dloc hlocal ℓ)
    (incidencePairDecoder_value_le_tau_eta_outerSound_twoSided_weighted
      (G := G) Dloc w leftVertex rightVertex ℓ hη0 hsum hmarg hOuter)

/--
Half-baseline constant-gap soundness for the canonical incidence UG, conditional on a pair-list
decoder for the fixed-noise shifted canonical local value.
-/
theorem affineProjectionIncidenceCanonicalUG_value_le_eleven_sixteen_noiseWeighted_of_shiftedFixedNoiseDecoder
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        (CanonicalFoldedLongCodeTable q R)
        (AffineProjectionIncidenceCompressedEdge G r))
    (hlocal :
      Dloc.localValue =
        incidenceCanonicalShiftedFixedNoiseLocalValue (G := G) (r := r) ιA)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dloc.tau ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (houterSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R,
      (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA
        (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)).val ℓ
        ≤ 11 / 16 := by
  intro ℓ
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  exact le_trans
    (affineProjectionIncidenceCanonicalUG_value_le_shiftedFixedNoisePairDecoderValue
      (G := G) (r := r) ιA w
      (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      Dloc hlocal ℓ)
    (incidencePairDecoder_value_le_eleven_sixteen_twoSided_weighted_of_half_baseline_budget
      (G := G) Dloc w leftVertex rightVertex ℓ hη0
      (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      (incidenceNoiseWeight_incidenceMarginalDominated
        (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      hγ hτ hη hs0 houterContribution houterSound)

/--
YES/NO constant-gap package for the canonical deterministic incidence UG, conditional on the
fixed-noise shifted local decoder.
-/
theorem affineProjectionIncidenceCanonicalUG_route2_constantGap_ge_one_sub_epsilon_noiseWeighted_of_shiftedFixedNoiseDecoder
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dloc :
      SmallLocalPairListDecoder
        (SmallLabelSpace q r)
        (CanonicalFoldedLongCodeTable q R)
        (AffineProjectionIncidenceCompressedEdge G r))
    (hlocal :
      Dloc.localValue =
        incidenceCanonicalShiftedFixedNoiseLocalValue (G := G) (r := r) ιA)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (houterComplete : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - ε ≤ G.value labU labV)
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dloc.tau ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (houterSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (∃ ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R,
      1 - ε ≤
        (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)).val ℓ) ∧
    (∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R,
      (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA
        (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)).val ℓ
        ≤ 11 / 16) := by
  constructor
  · exact exists_affineProjectionIncidenceCanonicalUG_honest_completeness_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 houterComplete
  · exact affineProjectionIncidenceCanonicalUG_value_le_eleven_sixteen_noiseWeighted_of_shiftedFixedNoiseDecoder
      (G := G) (r := r) ιA hρ0 hρ1 Dloc hlocal
      hη0 hγ hτ hη hs0 houterContribution houterSound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
