import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.SampledCrossGapOutput
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterReduction

/-!
# Incidence budget for the sampled-cross route

The sampled-cross UG is now local and deterministic.  The remaining non-local issue is whether
the affine projection outer can be selected with enough ordinary soundness to pay for the
two-sided incidence list loss

`((ceil (1 / (incidenceExplainerDensity * η)) + 1 : ℕ) : ℝ)^2`.

This file makes that remaining selector explicit.  It deliberately stops at the major question:
proving `SampledCrossAffineOuterHasIncidenceBudget` for the concrete Rao affine outer family.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

universe u v w

variable {Source : Type w} {IsYes : Source → Prop}

/-- The squared incidence-list loss factor appearing in the sampled-cross soundness theorem. -/
def sampledCrossIncidenceBudgetLoss
    {D : ℕ} (G : AffineProjectionOuter 2 D) (r : ℕ) (η : ℝ) : ℝ :=
  ((Nat.ceil (1 / (incidenceExplainerDensity 2 r G * η)) + 1 : ℕ) : ℝ)^2

theorem sampledCross_quarter_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ε / 4 := by
  nlinarith

/--
The affine outer instance selected for the sampled-cross package at final completeness error
`ε`.  Because the compressed-output API is strict on the YES side, the sampled-cross package uses
outer completeness error `ε / 4`.
-/
def sampledCrossBudgetOuter
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} 2 Source IsYes)
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    AffineProjectionOuter 2 (F.reduce (ε / 4) s (sampledCross_quarter_pos hε) hs φ).1 :=
  F.outer (ε / 4) s (sampledCross_quarter_pos hε) hs φ

/--
Exact remaining budget selector for the sampled-cross route.

The circular-looking dependency is intentional: `s` controls the affine outer selected by the
reduction family, and the selected outer controls the incidence density in the loss factor.  The
major remaining question is whether this proposition holds for the concrete Rao-instantiated
binary affine outer family.
-/
def SampledCrossAffineOuterHasIncidenceBudget
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} 2 Source IsYes)
    (r : ℕ) (ε η γ : ℝ) (hε : 0 < ε) : Prop :=
  ∃ s : ℝ, ∃ hs : 0 < s,
    ∀ φ : Source,
      sampledCrossIncidenceBudgetLoss
          (sampledCrossBudgetOuter F hε hs φ) r η * s ≤ γ

/--
Unpack the sampled-cross incidence-budget selector into the exact outer completeness, soundness,
and budget facts consumed by `sampledCrossUG_gapOutput_of_affineOuter_budget`.
-/
theorem exists_affineOuter_soundness_budget_for_sampledCross
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} 2 Source IsYes)
    {r : ℕ} {ε η γ : ℝ} (hε : 0 < ε)
    (hbudget : SampledCrossAffineOuterHasIncidenceBudget F r ε η γ hε)
    (φ : Source) :
    ∃ s : ℝ, ∃ hs : 0 < s,
      let G := sampledCrossBudgetOuter F hε hs φ
      (IsYes φ →
        ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
          1 - ε / 4 ≤ G.value labU labV) ∧
      (¬ IsYes φ →
        ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
          G.value labU labV ≤ s) ∧
      sampledCrossIncidenceBudgetLoss G r η * s ≤ γ := by
  rcases hbudget with ⟨s, hs, hbudget_s⟩
  refine ⟨s, hs, ?_⟩
  dsimp only
  constructor
  · intro hyes
    exact F.completeness (ε / 4) s (sampledCross_quarter_pos hε) hs φ hyes
  constructor
  · intro hno
    exact F.soundness (ε / 4) s (sampledCross_quarter_pos hε) hs φ hno
  · exact hbudget_s φ

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
