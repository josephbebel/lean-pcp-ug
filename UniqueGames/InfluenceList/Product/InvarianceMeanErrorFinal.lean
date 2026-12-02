import UniqueGames.InfluenceList.Product.InvarianceMeanError

/-!
# Approximate-mean product invariance with a single local error

The analytic proof splits the local error into a mean-continuity part and a replacement/tail
part.  This file removes that split from the final theorem: a requested `epsLocal` is divided
evenly between the two components, and the conclusion is stated with the Borell partition margin
for `epsLocal`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace PermutationOuter
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Parameter closure for approximate-mean linear product invariance with a single local error
`epsLocal`, split evenly between the mean and replacement errors.
-/
theorem exists_degree_threshold_gapBounds_of_linearProductInvarianceWithMeanError_actualBorellMargin_totalError
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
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
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α)
        epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 ≤ δ ∧
            0 < θ ∧
              ∀ {N : ℕ},
                G.ListSound N ν →
                (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                  (∃ F : G.FoldedProofFamily q,
                      1 - epsFinal ≤
                        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                    (∀ F : G.FoldedProofFamily q,
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                        ≤
                      1 - longCodeBorellPartitionMargin q
                        (longCodeRhoOfAlpha α) epsLocal / 4) := by
  have hsplit : epsLocal / 2 + epsLocal / 2 = epsLocal := by ring
  have hhalf_pos : 0 < epsLocal / 2 := by positivity
  have htotal_lt_gap :
      epsLocal / 2 + epsLocal / 2 < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q) := by
    simpa [hsplit] using hepsLocal_lt_gap
  have hν_split :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α)
        (epsLocal / 2 + epsLocal / 2) / 4 := by
    simpa [hsplit] using hν
  rcases G.exists_degree_threshold_gapBounds_of_linearProductInvarianceWithMeanError_actualBorellMargin
      (q := q) (α := α) (epsMean := epsLocal / 2)
      (epsReplace := epsLocal / 2) (ν := ν) (epsOut := epsOut)
      (epsFinal := epsFinal)
      H hq hα hhalf_pos hhalf_pos htotal_lt_gap
      hOuterComplete hepsOut hCompleteBudget hν_nonneg hν_split with
    ⟨hmargin_pos, hfinal⟩
  have hmargin_pos_total :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal := by
    simpa [hsplit] using hmargin_pos
  have hfinal_total :
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 ≤ δ ∧
            0 < θ ∧
              ∀ {N : ℕ},
                G.ListSound N ν →
                (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                  (∃ F : G.FoldedProofFamily q,
                      1 - epsFinal ≤
                        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                    (∀ F : G.FoldedProofFamily q,
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                        ≤
                      1 - longCodeBorellPartitionMargin q
                        (longCodeRhoOfAlpha α) epsLocal / 4) := by
    simpa [hsplit] using hfinal
  exact ⟨hmargin_pos_total, hfinal_total⟩

end PermutationOuter

end

end
end UniqueGames
