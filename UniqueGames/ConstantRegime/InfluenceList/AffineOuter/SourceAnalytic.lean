import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.SourceBridge
import Invariance.Mossel.LongCode.Projection.ProductOverlap

/-!
# Source projection gap from projection product-overlap analytics

This file removes the raw local product-overlap theorem from the
source-facing affine projection bridge.  The source theorem now consumes the
projection/block analytic surface from `Invariance.Mossel.LongCode.Projection.ProductOverlap`, which
supplies the finite thresholded local list-soundness statement used by the
projection compiler.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

universe u v w

namespace AffineProjectionOuterGapReductionFamily

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/--
Source-level native projection Unique Game gap from the projection/block
Mossel analytic theorem.

The analytic input is the small projection product-overlap theorem packaged as
`Invariance.Mossel.ProjectionProductInfluenceGaussianBoundQary`.  The proof selects the
degree and threshold supplied by that theorem, converts ordinary affine
soundness into projection bounded-list soundness with the standard `N^2` loss,
and then averages the projection local list-soundness theorem over the outer
instance.
-/
theorem nativeProjectionUG_gap_of_projectionGaussianBound
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} qOuter Source IsYes)
    {ε s ρ σ η ν : ℝ} {q : ℕ} [NeZero q]
    (hε : 0 < ε) (hs : 0 < s) (φ : Source)
    [Nonempty (F.outer ε s hε hs φ).U]
    [NeZero (F.reduce ε s hε hs φ).1]
    (H : Invariance.Mossel.ProjectionProductInfluenceGaussianBoundQary q ρ σ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hτ_le_one : σ + η ≤ 1) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ, 0 < θ ∧
      ∀ {N : ℕ},
        (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
        (N : ℝ) * (N : ℝ) * s ≤ ν →
        (IsYes φ →
          ∃ ℓ : ((F.outer ε s hε hs φ).toProjectionOuter).NativeFoldedVertex q →
              LongCodeValue q,
            1 - ε - longCodeDictatorCompletenessLoss q ρ
              ≤ (((F.outer ε s hε hs φ).toProjectionOuter).nativeFoldedProjectionUG
                (q := q) hρ).val ℓ) ∧
          (¬ IsYes φ →
            ∀ ℓ : ((F.outer ε s hε hs φ).toProjectionOuter).NativeFoldedVertex q →
                LongCodeValue q,
              (((F.outer ε s hε hs φ).toProjectionOuter).nativeFoldedProjectionUG
                (q := q) hρ).val ℓ
                ≤ (σ + η) + (1 - (σ + η)) * ν) := by
  let G := F.outer ε s hε hs φ
  rcases Invariance.Mossel.projectionInfluenceListLocalSoundnessLR_of_gaussianBound
      (q := q) (ρ := ρ) (σ := σ) (η := η) (D := G.leftCoordCard)
      H hρ hη with
    ⟨Ldeg, θ, hθ, hlocal⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hN hbudget
  constructor
  · intro hyes
    exact G.toProjectionOuter_nativeUG_completeness_of_affineCompleteness
      (q := q) (ρ := ρ) (epsOut := ε)
      hρ (le_of_lt hε) (F.completeness ε s hε hs φ hyes)
  · intro hno ℓ
    let projOuter := G.toProjectionOuter
    let P := projOuter.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
    have hListSoundProj : projOuter.ListSound N N ν :=
      G.toProjectionOuter_listSound
        (AffineProjectionOuter.ListSound.of_ordinarySound
          (G := G) N N (F.soundness ε s hε hs φ hno) hbudget)
    calc
      (projOuter.nativeFoldedProjectionUG (q := q) hρ).val ℓ
          =
        projOuter.foldedProjectionInnerValue (q := q) ρ P := by
          exact projOuter.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
            (q := q) hρ ℓ
      _ ≤ (σ + η) + (1 - (σ + η)) * ν :=
          projOuter.projectionInnerValue_le_of_listSound
            (q := q) (ρ := ρ) (τ := σ + η) (θ := θ) (ν := ν)
            (Ldeg := Ldeg) (N := N)
            hlocal hListSoundProj P.toVertexPartitionFamily hθ hN hτ_le_one

end AffineProjectionOuterGapReductionFamily

end

end UniqueGames.ConstantRegime
