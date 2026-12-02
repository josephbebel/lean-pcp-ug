import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.BridgeGap
import UniqueGames.ConstantRegime.InfluenceList.Projection.LabelCoverNativeUG

/-!
# Native Unique Game gap for affine projection outers

This file turns the affine-to-projection folded gap into the native folded-query
Unique Game gap.  It is the finite-game endpoint of the projection-aware Mossel
compiler, before source-size bookkeeping and external PCP packaging.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionOuter

variable {qOuter deg : ℕ} [NeZero qOuter] (G : AffineProjectionOuter qOuter deg)

/--
Affine projection outer completeness gives native projection Unique Game
completeness after coordinatizing affine labels.
-/
theorem toProjectionOuter_nativeUG_completeness_of_affineCompleteness
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ epsOut : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hepsOut : 0 ≤ epsOut)
    (hOuterComplete :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - epsOut ≤ G.value labU labV) :
    ∃ ℓ : (G.toProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ := by
  rcases hOuterComplete with ⟨labU, labV, houter⟩
  let projOuter := G.toProjectionOuter
  let labU' : projOuter.U → Fin G.leftCoordCard := G.leftLabelingToFin labU
  let labV' : projOuter.V → Fin G.rightCoordCard := G.rightLabelingToFin labV
  let F := projOuter.dictatorProofFamily (q := q) labU' labV'
  refine ⟨projOuter.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F, ?_⟩
  have hprojOuter :
      1 - epsOut ≤ projOuter.value labU' labV' := by
    dsimp [projOuter, labU', labV']
    rw [G.toProjectionOuter_value_eq labU labV]
    exact houter
  have hdict :
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ projOuter.foldedProjectionInnerValue (q := q) ρ F := by
    exact projOuter.dictator_foldedProjectionInnerValue_ge_one_sub_losses
      (q := q) hρ hepsOut labU' labV' hprojOuter
  calc
    1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ projOuter.foldedProjectionInnerValue (q := q) ρ F := hdict
    _ =
        (projOuter.nativeFoldedProjectionUG (q := q) hρ).val
          (projOuter.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F) := by
          exact (projOuter.nativeFoldedProjectionUG_value_of_foldedProofFamily
            (q := q) hρ F).symm

/--
Affine projection outer list soundness gives native projection Unique Game
soundness, conditional on the local projection product-overlap theorem.
-/
theorem toProjectionOuter_nativeUG_soundness_of_productInfluence_affineListSound
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q]
    {ρ σ Λ θ τ ν : ℝ} {Ldeg N : ℕ}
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
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    ∀ ℓ : (G.toProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
      ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ
        ≤ τ + (1 - τ) * ν := by
  intro ℓ
  let projOuter := G.toProjectionOuter
  let F := projOuter.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
  have hListSoundProj :
      projOuter.ListSound N N ν :=
    G.toProjectionOuter_listSound hListSound
  calc
    (projOuter.nativeFoldedProjectionUG (q := q) hρ).val ℓ
        =
      projOuter.foldedProjectionInnerValue (q := q) ρ F := by
        exact projOuter.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
          (q := q) hρ ℓ
    _ ≤ τ + (1 - τ) * ν :=
        projOuter.foldedProjectionInnerValue_le_of_productInfluence_listSound
          (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
          (τ := τ) (ν := ν) (Ldeg := Ldeg) (N := N)
          hprod hρ hθ hΛ_nonneg hτ hListSoundProj F hN hτ_le_one

/--
Native projection Unique Game soundness from ordinary affine soundness, using
the `N^2` ordinary-to-list reduction at the affine outer layer.
-/
theorem toProjectionOuter_nativeUG_soundness_of_productInfluence_affineOrdinarySound
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q]
    {ρ σ Λ θ τ ν s : ℝ} {Ldeg N : ℕ}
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
    (hbudget : (N : ℝ) * (N : ℝ) * s ≤ ν)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    ∀ ℓ : (G.toProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
      ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ
        ≤ τ + (1 - τ) * ν := by
  exact G.toProjectionOuter_nativeUG_soundness_of_productInfluence_affineListSound
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (τ := τ) (ν := ν) (Ldeg := Ldeg) (N := N)
    hprod hρ hθ hΛ_nonneg hτ
    (AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) N N hOrdinarySound hbudget)
    hN hτ_le_one

/--
Affine projection outer list soundness and completeness imply a native
bipartite projection Unique Game YES/NO gap.
-/
theorem toProjectionOuter_nativeUG_gapBounds_of_productInfluence_affineListSound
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
    (∃ ℓ : (G.toProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
        1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ) ∧
      (∀ ℓ : (G.toProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
        ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ
          ≤ τ + (1 - τ) * ν) := by
  have hgap :=
    G.toProjectionOuter_gapBounds_of_productInfluence_affineListSound
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (τ := τ) (ν := ν) (epsOut := epsOut) (Ldeg := Ldeg) (N := N)
      hprod hρ hθ hΛ_nonneg hτ hListSound hOuterComplete hepsOut hN hτ_le_one
  rcases hgap with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨(G.toProjectionOuter).foldedProofFamilyToNativeFoldedUGLabeling
      (q := q) F, ?_⟩
    calc
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ (G.toProjectionOuter).foldedProjectionInnerValue (q := q) ρ F := hF
      _ =
          ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val
            ((G.toProjectionOuter).foldedProofFamilyToNativeFoldedUGLabeling
              (q := q) F) := by
            exact ((G.toProjectionOuter).nativeFoldedProjectionUG_value_of_foldedProofFamily
              (q := q) hρ F).symm
  · intro ℓ
    calc
      ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ
          =
        (G.toProjectionOuter).foldedProjectionInnerValue (q := q) ρ
          ((G.toProjectionOuter).nativeFoldedUGLabelingToProofFamily
            (q := q) ℓ) := by
          exact (G.toProjectionOuter).nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
            (q := q) hρ ℓ
      _ ≤ τ + (1 - τ) * ν :=
          hno ((G.toProjectionOuter).nativeFoldedUGLabelingToProofFamily
            (q := q) ℓ)

/--
Native projection Unique Game gap from ordinary affine soundness, using the
`N^2` ordinary-to-list reduction at the affine outer layer.
-/
theorem toProjectionOuter_nativeUG_gapBounds_of_productInfluence_affineOrdinarySound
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
    (∃ ℓ : (G.toProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
        1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ) ∧
      (∀ ℓ : (G.toProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
        ((G.toProjectionOuter).nativeFoldedProjectionUG (q := q) hρ).val ℓ
          ≤ τ + (1 - τ) * ν) := by
  exact G.toProjectionOuter_nativeUG_gapBounds_of_productInfluence_affineListSound
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (τ := τ) (ν := ν) (epsOut := epsOut) (Ldeg := Ldeg) (N := N)
    hprod hρ hθ hΛ_nonneg hτ
    (AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) N N hOrdinarySound hbudget)
    hOuterComplete hepsOut hN hτ_le_one

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
