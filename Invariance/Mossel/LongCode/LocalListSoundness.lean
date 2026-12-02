import Invariance.Mossel.LongCode.PartitionOverlap

/-!
# Local influence-list soundness from the partition product-overlap theorem

This file derives `LongCodeInfluenceListLocalSoundness` directly from the partition
product-overlap statement: choose a threshold so that every incompatible pair of decoded influence
lists forces the product overlap below the threshold of Mossel's Gaussian bound, and use the
trivial bound `≤ 1` on compatible edges.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators
open UniqueGames

noncomputable section

/--
Pointwise influence-list local soundness from the partition product-overlap statement
`PartitionProductOverlapSoundnessQary` at value `q J(1/q, 1/q, ρ) + η`.

When the decoded lists are incompatible, the deterministic score threshold bound makes the overlap
small enough to apply the Gaussian bound directly; when they are compatible, the local value is at
most one. No linearized product-overlap penalty is needed.
-/
theorem influenceListLocalSoundness_of_partitionProductOverlapSoundness
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H :
      PartitionProductOverlapSoundnessQary q ρ
        ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η))
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeInfluenceListLocalSoundness q ρ
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) L θ := by
  rcases H with ⟨L, κ, hκ, hsmall⟩
  let B : ℝ := longCodeInfluenceScoreBudget q L
  have hB_nonneg : 0 ≤ B := by
    exact longCodeInfluenceScoreBudget_nonneg q L
  rcases exists_pos_threshold_two_mul_budget_le hB_nonneg hκ with
    ⟨θ, hθ, hθ_budget⟩
  refine ⟨L, θ, hθ, ?_⟩
  classical
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  by_cases hcompat :
      longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1
  · rw [ite_eq_left hcompat]
    have hle_one :
        longCodeTransportedPartitionCrossAcceptance
            (q := q) (R := R) π ρ h0 h1 ≤ 1 :=
      longCodeTransportedPartitionCrossAcceptance_le_one
        (q := q) (R := R) hρ π h0non h1non h0sum h1sum
    nlinarith
  · rw [ite_eq_right hcompat]
    have hmass0 :
        (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h0 i)
          ≤ longCodeInfluenceScoreBudget q L :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := R) L h0non h0sum h0bal
    have hmass1 :
        (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h1 i)
          ≤ longCodeInfluenceScoreBudget q L :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := R) L h1non h1sum h1bal
    have hoverlap_budget :
        longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
          ≤
        θ * longCodeInfluenceScoreBudget q L +
          θ * longCodeInfluenceScoreBudget q L :=
      longCodeInfluenceScoreOverlap_le_two_mul_mass_mul_threshold_of_no_compatible
        (q := q) (R := R) L hθ π h0 h1 hmass0 hmass1 hcompat
    have hoverlap_small :
        longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 ≤ κ := by
      exact hoverlap_budget.trans (by simpa [B] using hθ_budget)
    have hacc :=
      hsmall π h0 h1 h0non h1non h0sum h1sum h0bal h1bal hoverlap_small
    simpa using hacc

/--
Pointwise influence-list local soundness from the product-influence Gaussian bound
`ProductInfluenceGaussianBoundQary q ρ`, for `0 ≤ ρ ≤ 1` and `η > 0`.
-/
theorem influenceListLocalSoundness_of_partitionProductOverlap
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeInfluenceListLocalSoundness q ρ
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) L θ := by
  exact influenceListLocalSoundness_of_partitionProductOverlapSoundness
    (q := q) (ρ := ρ) (η := η)
    (partitionProductOverlapSoundness_of_gaussianBound
      (q := q) (ρ := ρ) (η := η) H hη)
    hρ

end

end Invariance.Mossel
