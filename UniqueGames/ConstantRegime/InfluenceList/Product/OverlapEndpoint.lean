import UniqueGames.ConstantRegime.InfluenceList.Averaged.Local
import UniqueGames.ConstantRegime.InfluenceList.Smoothed.ProductReplacementRho

/-!
# Product-overlap endpoint for the ConstantRegime route

This file implements the UGC-sufficient averaged product-overlap route for the
legacy smoothed-product-replacement ConstantRegime surface.

The analytic input is the existing smoothed product-replacement theorem.  The
new point is the final composition surface: instead of converting every edge
to a pointwise no-common/list indicator, we keep the compatible product-overlap
averaged over outer edges and spend a small decoded-list value budget.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Final averaged product-overlap YES/NO gap from smoothed product replacement.

This is the paper-facing smoothed-replacement endpoint.  The theorem chooses a
low-degree cutoff, a decoded-list threshold, and an admissible outer list-value
budget.  Honest dictators give the YES value, while every folded proof is below
the exact Borell benchmark margin.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_averageProductOverlapGapBounds_of_smoothedProductReplacement_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal epsOut epsFinal : ℝ}
    (H :
      SmoothedProductReplacementExistsQary q (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ, ∃ ν0 : ℝ,
        0 < θ ∧
          0 < ν0 ∧
            ∀ {ν : ℝ} {N : ℕ},
              0 ≤ ν →
              ν ≤ ν0 →
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                (∃ F : G.FoldedProofFamily q,
                    1 - epsFinal ≤
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                  (∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                      ≤
                    1 - longCodeBorellPartitionMargin q
                      (longCodeRhoOfAlpha α) epsLocal) := by
  let epsAnalytic : ℝ := epsLocal / 2
  have hepsAnalytic_pos : 0 < epsAnalytic := by
    unfold epsAnalytic
    positivity
  rcases H hepsAnalytic_pos with ⟨P⟩
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_unit :
      0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1 :=
    longCodeRhoOfAlpha_unitInterval hα_unit
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  have hlocal :
      LongCodeProductInfluenceModulusLocalBound q (longCodeRhoOfAlpha α)
        (longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsAnalytic)
        (fun t : ℝ => P.Λ * t) P.L :=
    productModulusLocalBound_of_smoothedProductReplacementParameters
      (q := q) (rho := longCodeRhoOfAlpha α) (epsLocal := epsAnalytic)
      P (le_of_lt hρ_strict.1) (le_of_lt hρ_strict.2)
  have hprod :
      LongCodeProductInfluenceLocalBound q (longCodeRhoOfAlpha α)
        (longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsAnalytic)
        P.Λ P.L := by
    intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    exact hlocal π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  rcases
      UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_finalError_of_productInfluenceLocalBound
        (G := G) (q := q) (ρ := longCodeRhoOfAlpha α)
        (σ := longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsAnalytic)
        (η := epsAnalytic) (Λ := P.Λ) (Ldeg := P.L)
        hprod P.Lambda_nonneg hepsAnalytic_pos with
    ⟨θ, ν0, hθ, hν0, hsound⟩
  refine ⟨hmargin_pos, P.L, θ, ν0, hθ, hν0, ?_⟩
  intro ν N hν_nonneg hν_le hListSound hN
  constructor
  · rcases hOuterComplete with ⟨lab, houter⟩
    refine ⟨G.dictatorProofFamily (q := q) lab, ?_⟩
    have hdict :=
      G.dictator_foldedInnerValue_ge_one_sub_losses
        (q := q) (ρ := longCodeRhoOfAlpha α)
        hρ_unit hepsOut lab houter
    have htarget :
        1 - epsFinal ≤
          1 - epsOut -
            longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α) := by
      rw [longCodeDictatorCompletenessLoss_rhoOfAlpha_eq]
      linarith
    exact htarget.trans hdict
  · intro F
    have hF :=
      hsound (ν := ν) (N := N) hν_nonneg hν_le hListSound hN F
    have hbench :
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsAnalytic +
            epsAnalytic =
          longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal := by
      unfold longCodeBorellPartitionBenchmark borelGamma epsAnalytic
      ring
    have hFbench :
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
          ≤
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal := by
      rw [← hbench]
      exact hF
    calc
      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
          ≤
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal := hFbench
      _ =
        1 - longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal := by
          exact longCodeBorellPartitionBenchmark_eq_one_sub_margin
            q (longCodeRhoOfAlpha α) epsLocal

/--
Final averaged product-overlap YES/NO gap from smoothing-available analytic
replacement.

This variant performs the paper's smoothing-correlation choice internally
before applying the averaged product-overlap endpoint.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_averageProductOverlapGapBounds_of_smoothingAvailable_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal epsOut epsFinal : ℝ}
    (H :
      TwoFunctionSmoothedLowDegreeLinearReplacementAvailableForSmoothingQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ, ∃ ν0 : ℝ,
        0 < θ ∧
          0 < ν0 ∧
            ∀ {ν : ℝ} {N : ℕ},
              0 ≤ ν →
              ν ≤ ν0 →
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                (∃ F : G.FoldedProofFamily q,
                    1 - epsFinal ≤
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                  (∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                      ≤
                    1 - longCodeBorellPartitionMargin q
                      (longCodeRhoOfAlpha α) epsLocal) := by
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have Hparams :
      SmoothedProductReplacementExistsQary q (longCodeRhoOfAlpha α) :=
    smoothedProductReplacementExists_of_smoothingAvailable
      (q := q) (rho := longCodeRhoOfAlpha α)
      hq hρ_strict.1 hρ_strict.2 H
  exact G.exists_averageProductOverlapGapBounds_of_smoothedProductReplacement_actualBorellMargin
    (q := q) (α := α) (epsLocal := epsLocal)
    (epsOut := epsOut) (epsFinal := epsFinal)
    Hparams hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget

end

end

end UniqueGames.ConstantRegime
