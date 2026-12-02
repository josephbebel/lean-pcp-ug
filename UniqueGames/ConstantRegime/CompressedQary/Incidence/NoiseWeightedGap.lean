import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.Cross
import UniqueGames.ConstantRegime.CompressedQary.Route2.Binary

/-!
# Kernel-weighted route-2 incidence gap

This file records the route-2 constant-gap theorem at the local raw-folded incidence value level
for the kernel-weighted sampler.  The soundness side is the weighted two-sided stitching theorem;
the completeness side uses that the kernel-weighted sampler has the same outer-incidence marginal
as the uniform incidence sampler.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- YES-side raw-folded incidence completeness for the kernel-weighted sampler. -/
theorem incidenceRawFoldedCrossPairListDecoder_honest_completeness_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (houter : 1 - εout ≤ G.value labU labV)
    (hlocal : 1 - εloc ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    1 - εout - εloc ≤
      SmallLocalPairListDecoder.compressedValue
        (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
        (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
        leftVertex
        rightVertex
        (incidenceRawFoldedHonestLabeling (G := G) (r := r) ιA labU labV) := by
  classical
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  let Dloc :=
    incidenceRawFoldedCrossPairListDecoder
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
  let ℓ := incidenceRawFoldedHonestLabeling (G := G) (r := r) ιA labU labV
  let Good : AffineProjectionIncidenceCompressedEdge G r → Prop :=
    fun e => (G.proj e.u e.k).eval (labU e.u) = labV (G.edgeVertex e.u e.k)
  let localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ :=
    fun e => Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e))
  have hgood : 1 - εout ≤ CompatibleEdgeMass.weightedMass w Good := by
    rw [incidenceNoiseWeight_incidenceMarginal_eq_outerUniform
      (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
      (fun u k => (G.proj u k).eval (labU u) = labV (G.edgeVertex u k))]
    exact houter
  have hlocalEdge : ∀ e, Good e → 1 - εloc ≤ localValue e := by
    intro e he
    dsimp [localValue, ℓ, Dloc, incidenceRawFoldedCrossPairListDecoder,
      SmallLocalPairListDecoder.pullbackTableEquiv, incidenceFoldedCrossPairListDecoder,
      incidenceFoldedCrossLocalValue, incidenceRawFoldedHonestLabeling]
    rw [incidenceRawHonestTableLabeling_toLongCode_eq
      (G := G) (r := r) ιA labU labV (leftVertex e)]
    rw [incidenceRawHonestTableLabeling_toLongCode_eq
      (G := G) (r := r) ιA labU labV (rightVertex e)]
    change 1 - εloc ≤
      incidenceFoldedCrossLocalValue (G := G) (r := r) ιA ρ e
        (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (leftVertex e))
        (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV (rightVertex e))
    rw [incidenceFoldedHonest_localValue_eq_of_outer_satisfied
      (G := G) (r := r) ιA ρ labU labV e he]
    exact hlocal
  have hnonneg : ∀ e, 0 ≤ localValue e := by
    intro e
    exact Dloc.localValue_nonneg e (ℓ (leftVertex e)) (ℓ (rightVertex e))
  have hcomplete :=
    compressedCompleteness_of_outerCompleteness_and_localCompleteness
      (w := w)
      (Good := Good)
      (localValue := localValue)
      hεout0 hεloc0 hεloc1 hgood hlocalEdge hnonneg
  simpa [SmallLocalPairListDecoder.compressedValue, localValue, Dloc, ℓ]
    using hcomplete

/-- Existential YES-side raw-folded completeness for the kernel-weighted sampler. -/
theorem exists_incidenceRawFoldedCrossPairListDecoder_honest_completeness_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (houter : ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      1 - εout ≤ G.value labU labV)
    (hlocal : 1 - εloc ≤ (1 / q : ℝ) + ρ * (1 - 1 / q)) :
    ∃ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      1 - εout - εloc ≤
        SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          leftVertex
          rightVertex
          ℓ := by
  rcases houter with ⟨labU, labV, houter⟩
  refine ⟨incidenceRawFoldedHonestLabeling (G := G) (r := r) ιA labU labV, ?_⟩
  exact incidenceRawFoldedCrossPairListDecoder_honest_completeness_noiseWeighted
    (G := G) (r := r) ιA hρ0 hρ1 Dcross labU labV
    hεout0 hεloc0 hεloc1 houter hlocal

/-- Kernel-weighted route-2 constant gap for native folded raw incidence table labels. -/
theorem incidenceRawFoldedCrossPairListDecoder_route2_constantGap_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ εout εloc η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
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
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  constructor
  · exact exists_incidenceRawFoldedCrossPairListDecoder_honest_completeness_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      hεout0 hεloc0 hεloc1 houterComplete hlocal
  · intro ℓ
    let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
    let Dloc :=
      incidenceRawFoldedCrossPairListDecoder
        (G := G) (r := r) ιA hρ0 hρ1 Dcross
    exact
      incidencePairDecoder_value_le_eleven_sixteen_twoSided_weighted_of_half_baseline_budget
        (G := G) (r := r) Dloc w leftVertex rightVertex ℓ hη0
        (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
        (incidenceNoiseWeight_incidenceMarginalDominated (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
        hγ hτ hη hs0 houterContribution houterSound

/-- ε/2 completeness variant of the kernel-weighted route-2 raw-folded gap theorem. -/
theorem incidenceRawFoldedCrossPairListDecoder_route2_constantGap_ge_one_sub_epsilon_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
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
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  rcases incidenceRawFoldedCrossPairListDecoder_route2_constantGap_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
      (hεout0 := by nlinarith [hε0])
      (hεloc0 := by nlinarith [hε0])
      (hεloc1 := by nlinarith [hε2])
      houterComplete hlocal hη0 hγ hτ hη hs0 houterContribution houterSound with
    ⟨hcomplete, hsound⟩
  constructor
  · rcases hcomplete with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    have hsplit : 1 - ε = 1 - ε / 2 - ε / 2 := by ring
    rw [hsplit]
    exact hℓ
  · exact hsound

/-- Binary q=2 kernel-weighted route-2 endpoint for native folded raw incidence table labels. -/
theorem incidenceRawFoldedCrossPairListDecoder_binary_route2_constantGap_ge_one_sub_epsilon_noiseWeighted
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    {ρ ε η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρnear : 1 - ε ≤ ρ)
    (Dcross :
      UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch 2 G.b r)]
    [Nonempty (QuotientPatch 2 G.b r)]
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
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          leftVertex
          rightVertex
          ℓ) ∧
    (∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := 2) (r := r) ιA,
      SmallLocalPairListDecoder.compressedValue
          (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          leftVertex
          rightVertex
          ℓ
        ≤ 11 / 16) := by
  exact incidenceRawFoldedCrossPairListDecoder_route2_constantGap_ge_one_sub_epsilon_noiseWeighted
    (G := G) (r := r) ιA hρ0 hρ1 Dcross
    hε0 hε2 houterComplete
    (binary_cross_dictatorCompleteness_ge_one_sub_half hρnear)
    hη0 hγ hτ hη hs0 houterContribution houterSound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
