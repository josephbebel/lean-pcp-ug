import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.BridgeNativeGap
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterReduction

/-!
# Source-level bridge from affine projection reductions to projection native UGs

This file connects the existing `AffineProjectionOuterGapReductionFamily`
interface to the projection-aware Mossel compiler.  It deliberately stops at
the native finite Unique Game produced by the projection long-code sampler; the
remaining source-size and fixed-gap amplification bookkeeping can be layered on
top of this theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

universe u v w

namespace AffineProjectionOuterGapReductionFamily

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/--
An affine projection outer reduction family feeds the projection-aware Mossel
compiler for each source instance.  YES instances use the reduction family's
affine completeness; NO instances use its ordinary affine soundness, converted
to bounded-list soundness with the standard `N^2` selector loss.
-/
theorem nativeProjectionUG_gap_of_productInfluence
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} qOuter Source IsYes)
    {ε s ρ σ Λ θ τ ν : ℝ} {q : ℕ} [NeZero q] {Ldeg N : ℕ}
    (hε : 0 < ε) (hs : 0 < s) (φ : Source)
    [Nonempty (F.outer ε s hε hs φ).U]
    [NeZero (F.reduce ε s hε hs φ).1]
    (hprod :
      LongCodeProjectionProductInfluenceLocalBoundLR
        q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ :
      longCodeProjectionProductThresholdBenchmarkLR
        q Ldeg (F.outer ε s hε hs φ).leftCoordCard σ Λ θ ≤ τ)
    (hbudget : (N : ℝ) * (N : ℝ) * s ≤ ν)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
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
            ≤ τ + (1 - τ) * ν) := by
  let G := F.outer ε s hε hs φ
  constructor
  · intro hyes
    exact G.toProjectionOuter_nativeUG_completeness_of_affineCompleteness
      (q := q) (ρ := ρ) (epsOut := ε)
      hρ (le_of_lt hε) (F.completeness ε s hε hs φ hyes)
  · intro hno
    exact G.toProjectionOuter_nativeUG_soundness_of_productInfluence_affineOrdinarySound
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (τ := τ) (ν := ν) (s := s) (Ldeg := Ldeg) (N := N)
      hprod hρ hθ hΛ_nonneg hτ
      (F.soundness ε s hε hs φ hno)
      hbudget hN hτ_le_one

end AffineProjectionOuterGapReductionFamily

end

end UniqueGames.ConstantRegime
