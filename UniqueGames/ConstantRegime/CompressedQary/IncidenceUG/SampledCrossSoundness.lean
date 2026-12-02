import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.SampledCrossCompleteness
import UniqueGames.ConstantRegime.CompressedQary.Incidence.TwoSidedWeighted

/-!
# Sampled-cross UG soundness

The sampled canonical-query UG has exactly the raw-folded cross compressed value induced by a
canonical-query labeling.  Soundness therefore transfers from the existing weighted two-sided
stitching theorem without any whole-table max over output shifts.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Weighted two-sided soundness for the sampled canonical-query UG. -/
theorem sampledCrossUG_value_le_tau_eta_outerSound
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (hη0 : 0 < η)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (ℓ : SampledCrossVertex G r → LongCodeValue q) :
    (affineProjectionIncidenceSampledCrossUG
        (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
      ≤
    Dcross.τ + (1 - Dcross.τ) *
      (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s) := by
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  let Dloc :=
    incidenceRawFoldedCrossPairListDecoder
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
  calc
    (affineProjectionIncidenceSampledCrossUG
        (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
        =
      Dloc.compressedValue w leftVertex rightVertex
        (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ) := by
        exact sampledCrossUG_value_eq_rawFoldedCompressedValue
          (G := G) (r := r) ιA hρ0 hρ1 Dcross ℓ
    _ ≤
      Dcross.τ + (1 - Dcross.τ) *
        (η + ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s) := by
        have h :=
          incidencePairDecoder_value_le_tau_eta_outerSound_twoSided_weighted
            (G := G) (r := r) Dloc w leftVertex rightVertex
            (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ)
            hη0
            (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
            (incidenceNoiseWeight_incidenceMarginalDominated
              (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
            hOuter
        simpa [Dloc, incidenceRawFoldedCrossPairListDecoder,
          SmallLocalPairListDecoder.pullbackTableEquiv, incidenceFoldedCrossPairListDecoder]
          using h

/-- Half-baseline constant-gap soundness for the sampled canonical-query UG. -/
theorem sampledCrossUG_value_le_eleven_sixteen_noiseWeighted
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (ℓ : SampledCrossVertex G r → LongCodeValue q) :
    (affineProjectionIncidenceSampledCrossUG
        (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
      ≤ 11 / 16 := by
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  let Dloc :=
    incidenceRawFoldedCrossPairListDecoder
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
  have hτD : Dloc.tau ≤ 1 / 2 + γ := by
    simpa [Dloc, incidenceRawFoldedCrossPairListDecoder,
      SmallLocalPairListDecoder.pullbackTableEquiv, incidenceFoldedCrossPairListDecoder]
      using hτ
  calc
    (affineProjectionIncidenceSampledCrossUG
        (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
        =
      Dloc.compressedValue w leftVertex rightVertex
        (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ) := by
        exact sampledCrossUG_value_eq_rawFoldedCompressedValue
          (G := G) (r := r) ιA hρ0 hρ1 Dcross ℓ
    _ ≤ 11 / 16 := by
        exact
          incidencePairDecoder_value_le_eleven_sixteen_twoSided_weighted_of_half_baseline_budget
            (G := G) (r := r) Dloc w leftVertex rightVertex
            (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ)
            hη0
            (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
            (incidenceNoiseWeight_incidenceMarginalDominated
              (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
            hγ hτD hη hs0 houterContribution hOuter

/-- The sampled-cross constant-soundness endpoint, specialized to the binary route-2 branch. -/
theorem sampledCrossUG_constantSoundness_q2
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty ((G.U × Fin D) × QuotientPatch 2 G.b r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    {ρ η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity 2 r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∀ ℓ : SampledCrossVertex G r → LongCodeValue 2,
      (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
        ≤ 11 / 16 := by
  intro ℓ
  exact sampledCrossUG_value_le_eleven_sixteen_noiseWeighted
    (G := G) (r := r) ιA hρ0 hρ1 Dcross
    hη0 hγ hτ hη hs0 houterContribution hOuter ℓ

/-- Kernel-weighted route-2 constant gap for the sampled canonical-query UG. -/
theorem sampledCrossUG_route2_constantGap_ge_one_sub_epsilon_noiseWeighted
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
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
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (∃ ℓ : SampledCrossVertex G r → LongCodeValue q,
      1 - ε ≤
        (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ) ∧
    (∀ ℓ : SampledCrossVertex G r → LongCodeValue q,
      (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
        ≤ 11 / 16) := by
  constructor
  · exact exists_sampledCrossUG_honest_completeness_ge_one_sub_epsilon_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 Dcross hε0 hε2 houterComplete hlocal
  · intro ℓ
    exact sampledCrossUG_value_le_eleven_sixteen_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hη0 hγ hτ hη hs0 houterContribution hOuter ℓ

/-- Binary q=2 sampled-cross route-2 endpoint. -/
theorem sampledCrossUG_binary_route2_constantGap_ge_one_sub_epsilon_noiseWeighted
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty ((G.U × Fin D) × QuotientPatch 2 G.b r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρnear : 1 - ε ≤ ρ)
    (Dcross :
      UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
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
    (hOuter :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (∃ ℓ : SampledCrossVertex G r → LongCodeValue 2,
      1 - ε ≤
        (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ) ∧
    (∀ ℓ : SampledCrossVertex G r → LongCodeValue 2,
      (affineProjectionIncidenceSampledCrossUG
          (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ
        ≤ 11 / 16) := by
  exact sampledCrossUG_route2_constantGap_ge_one_sub_epsilon_noiseWeighted
    (G := G) (r := r) ιA hρ0 hρ1 Dcross
    hε0 hε2 houterComplete
    (binary_cross_dictatorCompleteness_ge_one_sub_half hρnear)
    hη0 hγ hτ hη hs0 houterContribution hOuter

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
