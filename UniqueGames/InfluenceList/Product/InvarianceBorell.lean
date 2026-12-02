import UniqueGames.InfluenceList.Product.Invariance
import UniqueGames.InfluenceList.BorellMargin

/-!
# Borell-benchmark closure for product invariance

This file specializes the parameter closure of `UniqueGames.InfluenceList.Product.Invariance`
to the benchmark `q * Γ_ρ(1/q) + epsLocal`, and then to `gamma` equal to the Borell partition
margin at `ρ = 1 - α`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace PermutationOuter
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Parameter closure from two-endpoint product invariance with the partition Borell benchmark
`q * Γ_ρ(1/q) + epsLocal`.
-/
theorem exists_threshold_gapBounds_of_twoEndpointProductInvariance_borellBenchmark
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal γ : ℝ} {Phi : ℝ → ℝ} {Ldeg : ℕ}
    (H :
      TwoEndpointProductInvarianceQary q (longCodeRhoOfAlpha α) Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hPhi_nonneg : InfluenceScoreErrorModulusNonnegative Phi)
    (hPhi_small : InfluenceScoreErrorModulusSmallAtZero Phi)
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hepsLocal_nonneg : 0 ≤ epsLocal)
    (hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
    (hBenchGap :
      longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal ≤ 1 - γ)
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
  exact G.exists_threshold_gapBounds_of_productInfluenceModulus_baseMargin
    (q := q) (α := α)
    (σ := longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
    (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
    (γ := γ) (Phi := Phi) (Ldeg := Ldeg)
    (productModulusLocalBound_of_twoEndpointProductInvariance_borellBenchmark
      (q := q) (ρ := longCodeRhoOfAlpha α) (ε := epsLocal)
      (Phi := Phi) (L := Ldeg) H hepsLocal_nonneg)
    hPhi_mono hPhi_nonneg hPhi_small hα hBenchNonneg hBenchGap hγ
    hOuterComplete hepsOut hCompleteBudget hν_nonneg hν

/--
Parameter closure from two-endpoint product invariance with `gamma` chosen to be the Borell
partition margin `1 - (q * Γ_ρ(1/q) + epsLocal)` at `ρ = 1 - α`.
-/
theorem exists_threshold_gapBounds_of_twoEndpointProductInvariance_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ} {Phi : ℝ → ℝ} {Ldeg : ℕ}
    (H :
      TwoEndpointProductInvarianceQary q (longCodeRhoOfAlpha α) Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hPhi_nonneg : InfluenceScoreErrorModulusNonnegative Phi)
    (hPhi_small : InfluenceScoreErrorModulusSmallAtZero Phi)
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_nonneg : 0 ≤ epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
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
                    ≤
                  1 - longCodeBorellPartitionMargin q
                    (longCodeRhoOfAlpha α) epsLocal / 4) := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  have hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionBenchmark_nonneg q
      (le_trans (by norm_num : 1 ≤ 2) hq) hρ_strict hepsLocal_nonneg
  refine ⟨hmargin_pos, ?_⟩
  exact G.exists_threshold_gapBounds_of_twoEndpointProductInvariance_borellBenchmark
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (γ := longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal)
    (Phi := Phi) (Ldeg := Ldeg)
    H hPhi_mono hPhi_nonneg hPhi_small hα_unit hepsLocal_nonneg
    hBenchNonneg
    (by
      rw [longCodeBorellPartitionBenchmark_eq_one_sub_margin])
    hmargin_pos hOuterComplete hepsOut hCompleteBudget hν_nonneg hν

end PermutationOuter

end

end
end UniqueGames
