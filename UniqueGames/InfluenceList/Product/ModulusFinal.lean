import UniqueGames.InfluenceList.Product.ModulusChoice

/-!
# Threshold choice and YES/NO gap for a product-overlap error modulus

Given a base local benchmark separated from one by `gamma` and an error modulus that is
nonnegative and small at zero, this file chooses a positive influence threshold and proves the
folded YES/NO gap against every outer game whose list-soundness size is large enough for that
threshold.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Parameter closure for the product-modulus local theorem.

The theorem chooses a positive score threshold from the small-at-zero behavior of `Phi`.  For any
outer list-soundness size `N` covering the resulting decoded lists, folded proofs have YES value
at least `1 - epsFinal` and NO value at most `1 - gamma / 4`.
-/
theorem exists_threshold_gapBounds_of_productInfluenceModulus_baseMargin
    {q : ℕ} [NeZero q]
    {α σ ν epsOut epsFinal γ : ℝ} {Phi : ℝ → ℝ} {Ldeg : ℕ}
    (hprod :
      LongCodeProductInfluenceModulusLocalBound q (longCodeRhoOfAlpha α) σ Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hPhi_nonneg : InfluenceScoreErrorModulusNonnegative Phi)
    (hPhi_small : InfluenceScoreErrorModulusSmallAtZero Phi)
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hσ_nonneg : 0 ≤ σ)
    (hσ_gap : σ ≤ 1 - γ)
    (hγ : 0 < γ)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 4) :
    ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
            (∃ F : G.FoldedProofFamily q,
                1 - epsFinal ≤
                  G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
              (∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                  ≤ 1 - γ / 4) := by
  rcases exists_threshold_productModulusBenchmark_le_half_margin
      (q := q) Ldeg hPhi_small hσ_gap hγ with
    ⟨θ, hθ, hthreshold_gap⟩
  refine ⟨θ, hθ, ?_⟩
  intro N hListSound hN
  let τ : ℝ := longCodeProductModulusThresholdBenchmark q Ldeg σ Phi θ
  have harg_nonneg :
      0 ≤ θ * longCodeInfluenceScoreBudget q Ldeg +
        θ * longCodeInfluenceScoreBudget q Ldeg := by
    have hθ_nonneg : 0 ≤ θ := le_of_lt hθ
    have hB_nonneg := longCodeInfluenceScoreBudget_nonneg q Ldeg
    nlinarith [mul_nonneg hθ_nonneg hB_nonneg]
  have hτ_nonneg : 0 ≤ τ := by
    unfold τ longCodeProductModulusThresholdBenchmark
    exact add_nonneg hσ_nonneg (hPhi_nonneg harg_nonneg)
  have hν' : ν ≤ (γ / 2) / 2 := by
    nlinarith
  have hgap :
      τ ≤ 1 - γ / 2 := by
    simpa [τ] using hthreshold_gap
  rcases G.gapBounds_of_productInfluenceModulus_margin
      (q := q) (α := α) (σ := σ) (θ := θ) (τ := τ)
      (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
      (γ := γ / 2) (Phi := Phi) (Ldeg := Ldeg) (N := N)
      hprod hPhi_mono hα hθ
      (by
        unfold τ
        exact le_rfl)
      hListSound hOuterComplete hepsOut hCompleteBudget hN
      hτ_nonneg hgap hν_nonneg hν' with
    ⟨hyes, hno⟩
  refine ⟨hyes, ?_⟩
  intro F
  have hF := hno F
  have hrewrite : 1 - (γ / 2) / 2 = 1 - γ / 4 := by ring
  rwa [hrewrite] at hF

end PermutationOuter

end

end
end UniqueGames
