import UniqueGames.ConstantRegime.InfluenceList.Averaged.Overlap
import UniqueGames.InfluenceList.BorellMargin
import UniqueGames.InfluenceList.FiberwiseProductInvariance

/-!
# Averaged product-overlap endpoint

This file packages the averaged product-overlap composition as a verifier
endpoint.  Compared with the older pointwise decoded-list route, the NO bound
uses the averaged overlap estimate directly: the theorem chooses both the
decoded-list threshold and the admissible outer list-value budget.
-/

namespace Invariance
section

open UniqueGames

noncomputable section

section
open UniqueGames.ConstantRegime.PermutationOuter
open Gaussian

variable {R : ℕ} [NeZero R] (G : UniqueGames.PermutationOuter R)

/--
Final YES/NO gap from the averaged product-overlap route.

The analytic input is the linear two-endpoint product-invariance theorem at
`rho = 1 - alpha`.  The theorem chooses a degree cutoff, a decoded-list
threshold, and an outer list-value budget `nu0`.  For every outer instance with
`ListSound N nu` and `nu <= nu0`, honest dictators achieve the YES value while
all folded proofs are below the exact Borell benchmark `1 - margin`.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageGapBounds_of_linearProductInvarianceWithMeanError_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal epsOut epsFinal : ℝ}
    (H :
      TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q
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
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_unit :
      0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1 :=
    longCodeRhoOfAlpha_unitInterval hα_unit
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  have hη : 0 < epsLocal := hepsLocal_pos
  rcases exists_averageFoldedSoundness_finalError_of_linearProductInvarianceWithMeanError
      (q := q) (ρ := longCodeRhoOfAlpha α) (η := epsLocal)
      (G := G) H hη with
    ⟨Ldeg, _Λ, θ, ν0, _hΛ, hθ, hν0, hsound⟩
  refine ⟨hmargin_pos, Ldeg, θ, ν0, hθ, hν0, ?_⟩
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
        (q : ℝ) * borellJ (1 / q) (1 / q) (longCodeRhoOfAlpha α) + epsLocal
          =
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal := by
      unfold longCodeBorellPartitionBenchmark borelGamma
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
Final averaged YES/NO gap from the one-fiber linear replacement theorem.

This is the same endpoint as
`exists_averageGapBounds_of_linearProductInvarianceWithMeanError_actualBorellMargin`,
but with the analytic assumption stated in the fiberwise two-function form
closest to Mossel's invariance proof.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageGapBounds_of_fiberwiseLinearProductReplacementWithMeanError_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal epsOut epsFinal : ℝ}
    (H :
      TwoFunctionLinearProductReplacementWithMeanErrorExistsQary q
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
  exact exists_averageGapBounds_of_linearProductInvarianceWithMeanError_actualBorellMargin
    (G := G)
    (q := q) (α := α) (epsLocal := epsLocal)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (twoEndpointLinearProductInvarianceWithMeanErrorExists_of_fiberwise
      (q := q) (ρ := longCodeRhoOfAlpha α) H)
    hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete hepsOut
    hCompleteBudget

end

end

end
end Invariance
