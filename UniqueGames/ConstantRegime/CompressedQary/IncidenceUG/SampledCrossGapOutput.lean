import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.SampledCrossSoundness
import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Frontier

/-!
# Sampled-cross incidence UG gap output

This file packages the sampled canonical-query incidence Unique Game as the generic compressed
UG output used by the source-level constant-regime route.  The only remaining non-local
assumption is the explicit incidence-budget inequality for the affine projection outer.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

/-- Exact cardinality bound for a sampled-cross compressed UG output. -/
def sampledCrossUGGapOutputCardinalityBound
    {D : ℕ} (G : AffineProjectionOuter 2 D) (r : ℕ) : ℕ :=
  max (Fintype.card (SampledCrossVertex G r))
    (max (Fintype.card (LongCodeValue 2)) (Fintype.card (SampledCrossEdge G r)))

/--
Sampled-cross constant-gap compressed UG output, conditional on the explicit incidence budget.

The output API asks for strict YES completeness.  The construction therefore invokes the
sampled-cross completeness theorem with pre-error `ε / 2`: the hypotheses require outer
completeness at `1 - ε / 4` and local noise correlation at `ρ ≥ 1 - ε / 2`, yielding
`1 - ε / 2 ≤ value`, hence `1 - ε < value` when `ε > 0`.
-/
def sampledCrossUG_gapOutput_of_affineOuter_budget
    {p : Prop}
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty ((G.U × Fin D) × QuotientPatch 2 G.b r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρnear : 1 - ε / 2 ≤ ρ)
    (Dcross :
      UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (hε0 : 0 < ε) (hε4 : ε ≤ 4)
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity 2 r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (hComplete :
      p →
        ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
          1 - ε / 4 ≤ G.value labU labV)
    (hSound :
      ¬ p →
        ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
          G.value labU labV ≤ s) :
    LongCodeCompressedUGGapOutput p ε (11 / 16) where
  V := SampledCrossVertex G r
  Label := LongCodeValue 2
  E := SampledCrossEdge G r
  fintypeV := by infer_instance
  fintypeLabel := by infer_instance
  fintypeE := by infer_instance
  game := affineProjectionIncidenceSampledCrossUG
    (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  completeness := by
    intro hp
    have hεhalf0 : 0 ≤ ε / 2 := by nlinarith
    have hεhalf2 : ε / 2 ≤ 2 := by nlinarith
    have houter :
        ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
          1 - (ε / 2) / 2 ≤ G.value labU labV := by
      rcases hComplete hp with ⟨labU, labV, hval⟩
      refine ⟨labU, labV, ?_⟩
      have hrewrite : 1 - (ε / 2) / 2 = 1 - ε / 4 := by ring
      rw [hrewrite]
      exact hval
    rcases exists_sampledCrossUG_honest_completeness_ge_one_sub_epsilon_noiseWeighted
        (G := G) (r := r) ιA hρ0 hρ1 Dcross
        (ε := ε / 2) hεhalf0 hεhalf2 houter
        (binary_cross_dictatorCompleteness_ge_one_sub_half hρnear) with
      ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    have hstrict : 1 - ε < 1 - ε / 2 := by nlinarith
    exact lt_of_lt_of_le hstrict hℓ
  soundness := by
    intro hno ℓ
    exact sampledCrossUG_constantSoundness_q2
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hη0 hγ hτ hη hs0 houterContribution (hSound hno) ℓ

/-- Exact max-cardinality bounds for the sampled-cross compressed UG output. -/
theorem sampledCrossUG_gapOutput_sizeBounds
    {p : Prop}
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty ((G.U × Fin D) × QuotientPatch 2 G.b r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρnear : 1 - ε / 2 ≤ ρ)
    (Dcross :
      UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    (hε0 : 0 < ε) (hε4 : ε ≤ 4)
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity 2 r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (hComplete :
      p →
        ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
          1 - ε / 4 ≤ G.value labU labV)
    (hSound :
      ¬ p →
        ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
          G.value labU labV ≤ s) :
    LongCodeCompressedUGGapOutputSizeBounds
      (sampledCrossUG_gapOutput_of_affineOuter_budget
        (G := G) (r := r) ιA hρ0 hρ1 hρnear Dcross hε0 hε4
        hη0 hγ hτ hη hs0 houterContribution hComplete hSound)
      (sampledCrossUGGapOutputCardinalityBound G r) := by
  constructor
  · dsimp [sampledCrossUG_gapOutput_of_affineOuter_budget,
      sampledCrossUGGapOutputCardinalityBound]
    exact le_max_left _ _
  · dsimp [sampledCrossUG_gapOutput_of_affineOuter_budget,
      sampledCrossUGGapOutputCardinalityBound]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · dsimp [sampledCrossUG_gapOutput_of_affineOuter_budget,
      sampledCrossUGGapOutputCardinalityBound]
    exact le_trans (le_max_right _ _) (le_max_right _ _)

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
