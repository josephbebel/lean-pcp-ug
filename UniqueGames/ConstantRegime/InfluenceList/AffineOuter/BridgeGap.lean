import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.Bridge
import UniqueGames.ConstantRegime.InfluenceList.Projection.LabelCoverGap

/-!
# Projection-gap corollaries for affine projection outers

This file is the paper-facing bridge from the affine-projection outer produced
by the PCP/Rao spine to the bipartite projection Mossel compiler.  It combines
coordinate conversion, affine list soundness, affine completeness, and the
projection product-overlap local theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionOuter

variable {qOuter deg : ℕ} [NeZero qOuter] (G : AffineProjectionOuter qOuter deg)

/--
Affine projection outer list soundness and completeness imply the folded
bipartite projection long-code YES/NO gap after coordinatizing affine labels.
-/
theorem toProjectionOuter_gapBounds_of_productInfluence_affineListSound
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q]
    {ρ σ Λ θ τ ν epsOut : ℝ} {Ldeg N : ℕ}
    (hprod :
      LongCodeProjectionProductInfluenceLocalBoundLR
        q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ :
      longCodeProjectionProductThresholdBenchmarkLR
        q Ldeg G.leftCoordCard σ Λ θ ≤ τ)
    (hListSound : G.ListSound N N ν)
    (hOuterComplete :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - epsOut ≤ G.value labU labV)
    (hepsOut : 0 ≤ epsOut)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    (∃ F : (G.toProjectionOuter).FoldedProofFamily q,
        1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ (G.toProjectionOuter).foldedProjectionInnerValue (q := q) ρ F) ∧
      (∀ F : (G.toProjectionOuter).FoldedProofFamily q,
        (G.toProjectionOuter).foldedProjectionInnerValue (q := q) ρ F
          ≤ τ + (1 - τ) * ν) := by
  rcases hOuterComplete with ⟨labU, labV, houter⟩
  have hOuterCompleteProj :
      ∃ labU' : G.U → Fin G.leftCoordCard,
      ∃ labV' : G.V → Fin G.rightCoordCard,
        1 - epsOut ≤ (G.toProjectionOuter).value labU' labV' := by
    refine ⟨G.leftLabelingToFin labU, G.rightLabelingToFin labV, ?_⟩
    rw [G.toProjectionOuter_value_eq labU labV]
    exact houter
  have hListSoundProj :
      (G.toProjectionOuter).ListSound N N ν :=
    G.toProjectionOuter_listSound hListSound
  exact (G.toProjectionOuter).projectionGapBounds_of_productInfluence_listSound
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (τ := τ) (ν := ν) (epsOut := epsOut) (Ldeg := Ldeg) (N := N)
    hprod hρ hθ hΛ_nonneg hτ hListSoundProj hOuterCompleteProj
    hepsOut hN hτ_le_one

/--
The same affine-to-projection gap theorem when the NO input is ordinary affine
soundness.  The standard `N^2` selector loss is discharged by the existing
affine ordinary-to-list theorem before passing to `ProjectionOuter`.
-/
theorem toProjectionOuter_gapBounds_of_productInfluence_affineOrdinarySound
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q]
    {ρ σ Λ θ τ ν epsOut s : ℝ} {Ldeg N : ℕ}
    (hprod :
      LongCodeProjectionProductInfluenceLocalBoundLR
        q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ :
      longCodeProjectionProductThresholdBenchmarkLR
        q Ldeg G.leftCoordCard σ Λ θ ≤ τ)
    (hOrdinarySound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
        G.value labU labV ≤ s)
    (hOuterComplete :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - epsOut ≤ G.value labU labV)
    (hepsOut : 0 ≤ epsOut)
    (hbudget : (N : ℝ) * (N : ℝ) * s ≤ ν)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    (∃ F : (G.toProjectionOuter).FoldedProofFamily q,
        1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ (G.toProjectionOuter).foldedProjectionInnerValue (q := q) ρ F) ∧
      (∀ F : (G.toProjectionOuter).FoldedProofFamily q,
        (G.toProjectionOuter).foldedProjectionInnerValue (q := q) ρ F
          ≤ τ + (1 - τ) * ν) := by
  exact G.toProjectionOuter_gapBounds_of_productInfluence_affineListSound
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (τ := τ) (ν := ν) (epsOut := epsOut) (Ldeg := Ldeg) (N := N)
    hprod hρ hθ hΛ_nonneg hτ
    (AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) N N hOrdinarySound hbudget)
    hOuterComplete hepsOut hN hτ_le_one

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
