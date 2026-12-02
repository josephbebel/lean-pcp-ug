import UniqueGames.InfluenceList.Benchmark
import Gaussian.Borell.CrossReduction

/-!
# Gaussian cross-Borell bounds for q-ary partitions

The Gaussian facts are collected in `Gaussian.CrossBorellReductionData`: a diagonal Borell bound
and positivity of the quadratic form on differences.  This file specializes that abstract
reduction to the balanced q-ary partition benchmark `q * Γ_ρ(1/q) + ε` used in influence-list
soundness.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/--
Equal-mean cross-Borell for one fiber, with the local error allowance used by
the q-ary long-code theorem.
-/
theorem gaussian_cross_borell_equal_mean_le_fiberBenchmark
    {α : Type*} {q : ℕ} [NeZero q] {ρ ε : ℝ}
    (D : Gaussian.CrossBorellReductionData α ρ)
    (f g : α)
    (hfmean : D.mean f = 1 / q)
    (hgmean : D.mean g = 1 / q)
    (hε : 0 ≤ ε) :
    D.cross f g ≤ longCodeBorellFiberBenchmark q ρ ε := by
  have hmean : D.mean f = D.mean g := by
    rw [hfmean, hgmean]
  have hcross : D.cross f g ≤ borelGamma ρ (D.mean f) :=
    D.cross_bound_of_mean_eq hmean
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hε_div_nonneg : 0 ≤ ε / (q : ℝ) := by
    positivity
  unfold longCodeBorellFiberBenchmark
  rw [hfmean] at hcross
  linarith

/--
Balanced q-ary Gaussian partition cross-Borell:
the sum over answer fibers is at most `q * Γρ(1/q)`.
-/
theorem gaussian_partition_cross_borell_bound
    {α : Type*} (q : ℕ) [NeZero q] {ρ : ℝ}
    (D : Gaussian.CrossBorellReductionData α ρ)
    (f g : LongCodeValue q → α)
    (hfmean : ∀ a : LongCodeValue q, D.mean (f a) = 1 / q)
    (hgmean : ∀ a : LongCodeValue q, D.mean (g a) = 1 / q) :
    (∑ a : LongCodeValue q, D.cross (f a) (g a))
      ≤
    (q : ℝ) * borelGamma ρ (1 / q) := by
  have h :=
    D.sum_cross_bound_of_balanced f g (1 / q) hfmean hgmean
  simpa [LongCodeValue, ZMod.card] using h

/--
Balanced q-ary Gaussian partition cross-Borell with the local error allowance
used by `longCodeBorellPartitionBenchmark`.
-/
theorem gaussian_partition_cross_borell_bound_le_partitionBenchmark
    {α : Type*} (q : ℕ) [NeZero q] {ρ ε : ℝ}
    (D : Gaussian.CrossBorellReductionData α ρ)
    (f g : LongCodeValue q → α)
    (hfmean : ∀ a : LongCodeValue q, D.mean (f a) = 1 / q)
    (hgmean : ∀ a : LongCodeValue q, D.mean (g a) = 1 / q)
    (hε : 0 ≤ ε) :
    (∑ a : LongCodeValue q, D.cross (f a) (g a))
      ≤
    longCodeBorellPartitionBenchmark q ρ ε := by
  have hcross :=
    gaussian_partition_cross_borell_bound
      (q := q) D f g hfmean hgmean
  unfold longCodeBorellPartitionBenchmark
  linarith

end

end
end UniqueGames
