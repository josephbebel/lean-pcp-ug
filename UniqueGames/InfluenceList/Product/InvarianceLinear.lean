import UniqueGames.InfluenceList.Product.InvarianceBorell

/-!
# Product invariance with a linear product error

The long-code product-invariance theorem has the concrete shape

`acceptance ≤ q * Γ_ρ(1/q) + Λ * productOverlap + localError`.

This file specializes the two-endpoint product-invariance results to the modulus
`Phi t = Λ * t`, so that the only hypothesis on the modulus is `0 ≤ Λ`, rather than separate
monotonicity, nonnegativity, and small-at-zero hypotheses for a general modulus.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/--
The replacement-style product-invariance hypothesis with linear product error
implies the linear product-overlap local theorem.
-/
theorem productLocalBound_of_twoEndpointProductInvariance_linear
    {q : ℕ} [NeZero q] {ρ Λ : ℝ} {L : ℕ}
    (H : TwoEndpointProductInvarianceQary q ρ (fun t : ℝ => Λ * t) L) :
    LongCodeProductInfluenceLocalBound q ρ
      ((q : ℝ) * borelGamma ρ (1 / q)) Λ L := by
  exact productModulusLocalBound_of_twoEndpointProductInvariance
    (q := q) (ρ := ρ) (Phi := fun t : ℝ => Λ * t) (L := L) H

/--
Linear product-invariance local theorem with the partition Borell benchmark and a local error
allowance.
-/
theorem productLocalBound_of_twoEndpointProductInvariance_linear_borellBenchmark
    {q : ℕ} [NeZero q] {ρ ε Λ : ℝ} {L : ℕ}
    (H : TwoEndpointProductInvarianceQary q ρ (fun t : ℝ => Λ * t) L)
    (hε : 0 ≤ ε) :
    LongCodeProductInfluenceLocalBound q ρ
      (longCodeBorellPartitionBenchmark q ρ ε) Λ L := by
  exact productModulusLocalBound_of_twoEndpointProductInvariance_borellBenchmark
    (q := q) (ρ := ρ) (ε := ε)
    (Phi := fun t : ℝ => Λ * t) (L := L) H hε

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Parameter closure for the linear product-invariance hypothesis with a Borell benchmark margin
`γ`.
-/
theorem exists_threshold_gapBounds_of_twoEndpointLinearProductInvariance_borellBenchmark
    {q : ℕ} [NeZero q]
    {α epsLocal Λ ν epsOut epsFinal γ : ℝ} {Ldeg : ℕ}
    (H :
      TwoEndpointProductInvarianceQary q (longCodeRhoOfAlpha α)
        (fun t : ℝ => Λ * t) Ldeg)
    (hΛ : 0 ≤ Λ)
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
  exact G.exists_threshold_gapBounds_of_twoEndpointProductInvariance_borellBenchmark
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal) (γ := γ)
    (Phi := fun t : ℝ => Λ * t) (Ldeg := Ldeg)
    H
    (influenceScoreErrorModulusMonotone_linear hΛ)
    (influenceScoreErrorModulusNonnegative_linear hΛ)
    (influenceScoreErrorModulusSmallAtZero_linear hΛ)
    hα hepsLocal_nonneg hBenchNonneg hBenchGap hγ
    hOuterComplete hepsOut hCompleteBudget hν_nonneg hν

/--
Parameter closure for the linear product-invariance hypothesis with `gamma` chosen to be the
Borell partition margin.
-/
theorem exists_threshold_gapBounds_of_twoEndpointLinearProductInvariance_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal Λ ν epsOut epsFinal : ℝ} {Ldeg : ℕ}
    (H :
      TwoEndpointProductInvarianceQary q (longCodeRhoOfAlpha α)
        (fun t : ℝ => Λ * t) Ldeg)
    (hΛ : 0 ≤ Λ)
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
  exact G.exists_threshold_gapBounds_of_twoEndpointProductInvariance_actualBorellMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (Phi := fun t : ℝ => Λ * t) (Ldeg := Ldeg)
    H
    (influenceScoreErrorModulusMonotone_linear hΛ)
    (influenceScoreErrorModulusNonnegative_linear hΛ)
    (influenceScoreErrorModulusSmallAtZero_linear hΛ)
    hq hα hepsLocal_nonneg hepsLocal_lt_gap
    hOuterComplete hepsOut hCompleteBudget hν_nonneg hν

end PermutationOuter

end

end
end UniqueGames
