import UniqueGames.InfluenceList.Parameters
import UniqueGames.InfluenceList.Product.Modulus

/-!
# Margin arithmetic for a product-overlap error modulus

Given the local bound `acceptance ≤ baseline + Phi(productScore)`, this file derives the folded
YES/NO gap from the threshold margin, the completeness budget, and outer list soundness.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Remaining gap below one after the product-modulus threshold benchmark. -/
def longCodeProductModulusThresholdMargin
    (q : ℕ) [NeZero q] (L : ℕ) (σ : ℝ) (Phi : ℝ → ℝ) (θ : ℝ) : ℝ :=
  1 - longCodeProductModulusThresholdBenchmark q L σ Phi θ

/-- The product-modulus threshold benchmark is exactly `1 - margin`. -/
theorem longCodeProductModulusThresholdBenchmark_eq_one_sub_margin
    (q : ℕ) [NeZero q] (L : ℕ) (σ : ℝ) (Phi : ℝ → ℝ) (θ : ℝ) :
    longCodeProductModulusThresholdBenchmark q L σ Phi θ =
      1 - longCodeProductModulusThresholdMargin q L σ Phi θ := by
  unfold longCodeProductModulusThresholdMargin
  ring

/-- Positivity of the named product-modulus threshold margin. -/
theorem longCodeProductModulusThresholdMargin_pos_of_threshold_lt_one
    (q : ℕ) [NeZero q] (L : ℕ) {σ θ : ℝ} {Phi : ℝ → ℝ}
    (hthreshold :
      longCodeProductModulusThresholdBenchmark q L σ Phi θ < 1) :
    0 < longCodeProductModulusThresholdMargin q L σ Phi θ := by
  unfold longCodeProductModulusThresholdMargin
  exact sub_pos.mpr hthreshold

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Explicit-margin YES/NO theorem for the product-modulus local theorem.

The analytic input is the local theorem with error modulus `Phi`; the remaining finite
assumptions say that the thresholded benchmark is at most `1 - gamma` and the outer list value is
at most `gamma / 2`.
-/
theorem gapBounds_of_productInfluenceModulus_margin
    {q : ℕ} [NeZero q]
    {α σ θ τ ν epsOut epsFinal γ : ℝ} {Phi : ℝ → ℝ} {Ldeg N : ℕ}
    (hprod :
      LongCodeProductInfluenceModulusLocalBound q (longCodeRhoOfAlpha α) σ Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hθ : 0 < θ)
    (hτ :
      longCodeProductModulusThresholdBenchmark q Ldeg σ Phi θ ≤ τ)
    (hListSound : G.ListSound N ν)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_nonneg : 0 ≤ τ)
    (hProductGap : τ ≤ 1 - γ)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 2) :
    (∃ F : G.FoldedProofFamily q,
        1 - epsFinal ≤ G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
      (∀ F : G.FoldedProofFamily q,
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F ≤ 1 - γ / 2) := by
  have hρ := longCodeRhoOfAlpha_unitInterval hα
  have hτ_le_one : τ ≤ 1 := by
    have hγ_nonneg : 0 ≤ γ := by nlinarith [hτ_nonneg, hProductGap]
    nlinarith
  constructor
  · rcases hOuterComplete with ⟨lab, houter⟩
    refine ⟨G.dictatorProofFamily (q := q) lab, ?_⟩
    have hdict :=
      G.dictator_foldedInnerValue_ge_one_sub_losses
        (q := q) hρ hepsOut lab houter
    have hloss :
        longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α)
          =
        α * (1 - 1 / q) :=
      longCodeDictatorCompletenessLoss_rhoOfAlpha_eq q α
    rw [hloss] at hdict
    have htarget : 1 - epsFinal ≤ 1 - epsOut - α * (1 - 1 / q) := by
      linarith
    exact le_trans htarget hdict
  · intro F
    have hF :
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F ≤ τ + (1 - τ) * ν :=
      G.foldedInnerValue_le_of_productInfluenceModulus_listSound
        (q := q) (ρ := longCodeRhoOfAlpha α) (σ := σ)
        (θ := θ) (τ := τ) (ν := ν) (Phi := Phi)
        (Ldeg := Ldeg) (N := N)
        hprod hPhi_mono hρ hθ hτ hListSound F hN hτ_le_one
    have hmargin : τ + (1 - τ) * ν ≤ 1 - γ / 2 :=
      borellBenchmark_listSound_margin hτ_nonneg hProductGap hν_nonneg hν
    exact le_trans hF hmargin

/--
Product-modulus gap theorem with `gamma` chosen to be the threshold margin
`longCodeProductModulusThresholdMargin`.
-/
theorem gapBounds_of_productInfluenceModulus_actualMargin
    {q : ℕ} [NeZero q]
    {α σ θ ν epsOut epsFinal : ℝ} {Phi : ℝ → ℝ} {Ldeg N : ℕ}
    (hprod :
      LongCodeProductInfluenceModulusLocalBound q (longCodeRhoOfAlpha α) σ Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hθ : 0 < θ)
    (hListSound : G.ListSound N ν)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hThresholdNonneg :
      0 ≤ longCodeProductModulusThresholdBenchmark q Ldeg σ Phi θ)
    (hThresholdLtOne :
      longCodeProductModulusThresholdBenchmark q Ldeg σ Phi θ < 1)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeProductModulusThresholdMargin q Ldeg σ Phi θ / 2) :
    0 < longCodeProductModulusThresholdMargin q Ldeg σ Phi θ ∧
      (∃ F : G.FoldedProofFamily q,
          1 - epsFinal ≤ G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
        (∀ F : G.FoldedProofFamily q,
          G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
            ≤
          1 - longCodeProductModulusThresholdMargin q Ldeg σ Phi θ / 2) := by
  have hmargin_pos :
      0 < longCodeProductModulusThresholdMargin q Ldeg σ Phi θ :=
    longCodeProductModulusThresholdMargin_pos_of_threshold_lt_one
      q Ldeg hThresholdLtOne
  exact ⟨hmargin_pos,
    G.gapBounds_of_productInfluenceModulus_margin
      (q := q) (α := α) (σ := σ) (θ := θ)
      (τ := longCodeProductModulusThresholdBenchmark q Ldeg σ Phi θ)
      (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
      (γ := longCodeProductModulusThresholdMargin q Ldeg σ Phi θ)
      (Phi := Phi) (Ldeg := Ldeg) (N := N)
      hprod hPhi_mono hα hθ le_rfl hListSound hOuterComplete
      hepsOut hCompleteBudget hN hThresholdNonneg
      (by
        rw [longCodeProductModulusThresholdBenchmark_eq_one_sub_margin])
      hν_nonneg hν⟩

end PermutationOuter

end

end
end UniqueGames
