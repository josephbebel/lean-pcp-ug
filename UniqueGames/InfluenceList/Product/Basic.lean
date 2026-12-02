import UniqueGames.InfluenceList.Gap

/-!
# Global soundness from the product-overlap local bound

Here the analytic local statement is a product-overlap bound
(`LongCodeProductInfluenceLocalBound`, defined in `UniqueGames.InfluenceList.Local`) rather
than a pure threshold statement.  This file names the threshold budget it yields and derives the
global and folded-proof soundness bounds against a permutation outer game.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Total endpoint influence-score budget for q-ary balanced partitions. -/
def longCodeInfluenceScoreBudget (q : ℕ) [NeZero q] (L : ℕ) : ℝ :=
  (L : ℝ) * (1 - 1 / q)

/--
Thresholded local value `σ + Λ * (2 θ B)` obtained from a product-overlap bound with coefficient
`Λ`, where `B = L * (1 - 1/q)` is the score budget `longCodeInfluenceScoreBudget q L`.
-/
def longCodeProductThresholdBenchmark
    (q : ℕ) [NeZero q] (L : ℕ) (σ Λ θ : ℝ) : ℝ :=
  σ + Λ * (θ * longCodeInfluenceScoreBudget q L +
    θ * longCodeInfluenceScoreBudget q L)

/--
The named product threshold benchmark is exactly the local budget used by
`influenceListLocalSoundness_of_productInfluence_unitInterval`.
-/
theorem longCodeProductThresholdBenchmark_eq_raw
    (q : ℕ) [NeZero q] (L : ℕ) (σ Λ θ : ℝ) :
    longCodeProductThresholdBenchmark q L σ Λ θ =
      σ + Λ * (θ * ((L : ℝ) * (1 - 1 / q)) +
        θ * ((L : ℝ) * (1 - 1 / q))) := by
  rfl

/-- Local list soundness from a product-overlap theorem in named-budget form. -/
theorem influenceListLocalSoundness_of_productInfluence_budget
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ : ℝ} {L : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ L)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProductThresholdBenchmark q L σ Λ θ ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  exact influenceListLocalSoundness_of_productInfluence_unitInterval
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ) (τ := τ) (L := L)
    hprod hρ hθ hΛ_nonneg
    (by simpa [longCodeProductThresholdBenchmark, longCodeInfluenceScoreBudget] using hτ)

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/-- Global pair-edge soundness from a product-overlap local theorem. -/
theorem innerValue_le_of_productInfluence_listSound
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ ν : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProductThresholdBenchmark q Ldeg σ Λ θ ≤ τ)
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.innerValue (q := q) ρ P ≤ τ + (1 - τ) * ν := by
  exact G.innerValue_le_of_listSound
    (q := q) (ρ := ρ) (τ := τ) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    (influenceListLocalSoundness_of_productInfluence_budget
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (τ := τ) (L := Ldeg) hprod hρ hθ hΛ_nonneg hτ)
    hListSound P hθ
    (by simpa [longCodeInfluenceScoreBudget] using hN)
    hτ_le_one

/-- Folded-proof soundness from a product-overlap local theorem. -/
theorem foldedInnerValue_le_of_productInfluence_listSound
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ ν : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProductThresholdBenchmark q Ldeg σ Λ θ ≤ τ)
    (hListSound : G.ListSound N ν)
    (F : G.FoldedProofFamily q)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.foldedInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
  exact G.innerValue_le_of_productInfluence_listSound
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (τ := τ) (ν := ν) (Ldeg := Ldeg) (N := N)
    hprod hρ hθ hΛ_nonneg hτ hListSound
    F.toVertexPartitionFamily hN hτ_le_one

end PermutationOuter

end

end
end UniqueGames
