import UniqueGames.InfluenceList.CrossBorell

/-!
# Gaussian cross-Borell bound with approximate means

After smoothing, truncation, clipping, and Lindeberg replacement, the Gaussian replacement fibers
of a long-code partition may have means only close to `1 / q`.  This file states the needed
mean-continuity property of `borelGamma` as a hypothesis and proves the finite partition bound
from it.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/--
Local control of the Borell profile near the balanced q-ary mean: for every `μ` with
`|μ - 1/q| ≤ δ`, `Γ_ρ(μ) ≤ Γ_ρ(1/q) + η`.

For `δ = 0` it holds for every `η ≥ 0` (`borellGammaMeanNeighborhoodBound_zero`); for `η > 0`
and some `δ > 0` it is a continuity property of `borelGamma` in the mean variable, which is taken
here as a hypothesis.
-/
def BorellGammaMeanNeighborhoodBound
    (q : ℕ) [NeZero q] (ρ δ η : ℝ) : Prop :=
  ∀ μ : ℝ, |μ - 1 / q| ≤ δ →
    borelGamma ρ μ ≤ borelGamma ρ (1 / q) + η

/-- Exact mean matching is the zero-radius case of the mean-neighborhood bound. -/
theorem borellGammaMeanNeighborhoodBound_zero
    (q : ℕ) [NeZero q] (ρ : ℝ) {η : ℝ}
    (hη : 0 ≤ η) :
    BorellGammaMeanNeighborhoodBound q ρ 0 η := by
  intro μ hμ
  have hzero : |μ - 1 / q| = 0 := by
    exact le_antisymm hμ (abs_nonneg _)
  have hmean : μ = 1 / q := by
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  rw [hmean]
  linarith

/--
Approximate-mean cross-Borell for one fiber.

If both endpoint means lie in a `δ`-neighborhood where `borelGamma` is at most
`eps / q` above its balanced value, then the cross term is bounded by the usual
per-fiber benchmark.
-/
theorem gaussian_cross_borell_approx_mean_le_fiberBenchmark
    {α : Type*} {q : ℕ} [NeZero q] {ρ δ eps : ℝ}
    (D : Gaussian.CrossBorellReductionData α ρ)
    (f g : α)
    (hctrl : BorellGammaMeanNeighborhoodBound q ρ δ (eps / q))
    (hfmean : |D.mean f - 1 / q| ≤ δ)
    (hgmean : |D.mean g - 1 / q| ≤ δ) :
    D.cross f g ≤ longCodeBorellFiberBenchmark q ρ eps := by
  have hcross :
      D.cross f g ≤
        (borelGamma ρ (D.mean f) + borelGamma ρ (D.mean g)) / 2 :=
    D.cross_bound f g
  have hfGamma :
      borelGamma ρ (D.mean f) ≤ borelGamma ρ (1 / q) + eps / q :=
    hctrl (D.mean f) hfmean
  have hgGamma :
      borelGamma ρ (D.mean g) ≤ borelGamma ρ (1 / q) + eps / q :=
    hctrl (D.mean g) hgmean
  unfold longCodeBorellFiberBenchmark
  linarith

/--
Approximate-mean q-ary Gaussian partition cross-Borell bound, for use when replacement and
clipping preserve the balanced fiber means only up to a controlled error.
-/
theorem gaussian_partition_cross_borell_approx_mean_le_partitionBenchmark
    {α : Type*} (q : ℕ) [NeZero q] {ρ δ eps : ℝ}
    (D : Gaussian.CrossBorellReductionData α ρ)
    (f g : LongCodeValue q → α)
    (hctrl : BorellGammaMeanNeighborhoodBound q ρ δ (eps / q))
    (hfmean : ∀ a : LongCodeValue q, |D.mean (f a) - 1 / q| ≤ δ)
    (hgmean : ∀ a : LongCodeValue q, |D.mean (g a) - 1 / q| ≤ δ) :
    (∑ a : LongCodeValue q, D.cross (f a) (g a))
      ≤
    longCodeBorellPartitionBenchmark q ρ eps := by
  calc
    (∑ a : LongCodeValue q, D.cross (f a) (g a))
        ≤ ∑ _a : LongCodeValue q, longCodeBorellFiberBenchmark q ρ eps := by
          exact Finset.sum_le_sum fun a _ha =>
            gaussian_cross_borell_approx_mean_le_fiberBenchmark
              (q := q) D (f a) (g a) hctrl (hfmean a) (hgmean a)
    _ = (q : ℝ) * longCodeBorellFiberBenchmark q ρ eps := by
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
    _ = longCodeBorellPartitionBenchmark q ρ eps :=
          q_mul_longCodeBorellFiberBenchmark_eq q ρ eps

/-- The approximate-mean endpoint recovers the exact balanced endpoint. -/
theorem gaussian_partition_cross_borell_zero_mean_error_le_partitionBenchmark
    {α : Type*} (q : ℕ) [NeZero q] {ρ eps : ℝ}
    (D : Gaussian.CrossBorellReductionData α ρ)
    (f g : LongCodeValue q → α)
    (hε : 0 ≤ eps)
    (hfmean : ∀ a : LongCodeValue q, D.mean (f a) = 1 / q)
    (hgmean : ∀ a : LongCodeValue q, D.mean (g a) = 1 / q) :
    (∑ a : LongCodeValue q, D.cross (f a) (g a))
      ≤
    longCodeBorellPartitionBenchmark q ρ eps := by
  exact gaussian_partition_cross_borell_approx_mean_le_partitionBenchmark
    (q := q) (ρ := ρ) (δ := 0) (eps := eps)
    D f g
    (borellGammaMeanNeighborhoodBound_zero q ρ (by
      have hq_pos : (0 : ℝ) < q := by
        exact_mod_cast Nat.pos_of_neZero q
      positivity))
    (fun a => by simp [hfmean a])
    (fun a => by simp [hgmean a])

end

end
end UniqueGames
