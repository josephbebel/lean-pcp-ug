import Invariance.Mossel.LongCode.ProjectionBlock.MIST
import UniqueGames.LongCodeMOO.Parameters

/-!
# The mixture correlation parameter of projection blocks

For a projection fiber of size at most `D`, the block law has maximal correlation at most

`r_D(ρ) = sqrt (1 - (1 - ρ)^D)`

(proved in `Invariance.Mossel.LongCode.ProjectionBlock.MixtureCorrelation`). This file proves the
scalar facts about `r_D(ρ)`: it lies in `(0, 1)` for `D > 0` and `0 < ρ < 1`, it is monotone in the
fiber size, and for large enough `q` the `q`-ary Gaussian benchmark `Γ_q(r_D(ρ))` is small
(`exists_q_qaryGaussianBenchmark_projectionBlockMixture_add_le_delta_half`).
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace FiniteProbabilityMass
open Gaussian

/-- The projection-block mixture-event correlation parameter `sqrt (1 - (1 - ρ)^D)`. -/
def projectionBlockMixtureCorrelationBound (D : ℕ) (ρ : ℝ) : ℝ :=
  Real.sqrt (1 - (1 - ρ) ^ D)

theorem projectionBlockMixtureCorrelationBound_nonneg (D : ℕ) (ρ : ℝ) :
    0 ≤ projectionBlockMixtureCorrelationBound D ρ := by
  exact Real.sqrt_nonneg _

theorem projectionBlockMixtureCorrelationBound_pos
    {D : ℕ} {ρ : ℝ} (hD : 0 < D) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < projectionBlockMixtureCorrelationBound D ρ := by
  have hbase0 : 0 ≤ 1 - ρ := by linarith
  have hbase1 : 1 - ρ < 1 := by linarith
  have hpow_lt : (1 - ρ) ^ D < 1 :=
    pow_lt_one₀ hbase0 hbase1 (Nat.ne_of_gt hD)
  have hinside : 0 < 1 - (1 - ρ) ^ D := by linarith
  exact Real.sqrt_pos.mpr hinside

theorem projectionBlockMixtureCorrelationBound_lt_one
    {D : ℕ} {ρ : ℝ} (hρ1 : ρ < 1) :
    projectionBlockMixtureCorrelationBound D ρ < 1 := by
  have hbase_pos : 0 < 1 - ρ := by linarith
  have hpow_pos : 0 < (1 - ρ) ^ D := pow_pos hbase_pos D
  have hinside_lt : 1 - (1 - ρ) ^ D < 1 := by linarith
  rw [projectionBlockMixtureCorrelationBound, Real.sqrt_lt' one_pos]
  simpa using hinside_lt

theorem projectionBlockMixtureCorrelationBound_mono_fiber
    {m D : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    Real.sqrt (1 - (1 - ρ) ^ m)
      ≤ projectionBlockMixtureCorrelationBound D ρ := by
  have hbase0 : 0 ≤ 1 - ρ := by linarith
  have hbase1 : 1 - ρ ≤ 1 := by linarith
  have hpow : (1 - ρ) ^ D ≤ (1 - ρ) ^ m :=
    pow_le_pow_of_le_one hbase0 hbase1 hmD
  unfold projectionBlockMixtureCorrelationBound
  exact Real.sqrt_le_sqrt (by linarith)

theorem qaryGaussianBenchmark_eq_borelGamma
    (q : ℕ) [NeZero q] (ρ : ℝ) :
    qaryGaussianBenchmark q ρ =
      (q : ℝ) * borelGamma ρ (1 / q) := by
  rfl

/--
For `D > 0`, `0 < ρ < 1`, `δ > 0` and `η ≤ δ / 4`, there is an alphabet size `q ≥ 2` with
`Γ_q(sqrt (1 - (1 - ρ)^D)) + η ≤ δ / 2`, where `Γ_q = qaryGaussianBenchmark q`.
-/
theorem exists_q_qaryGaussianBenchmark_projectionBlockMixture_add_le_delta_half
    {D : ℕ} {ρ η δ : ℝ}
    (hD : 0 < D) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (hη : η ≤ δ / 4) :
    ∃ q : ℕ, ∃ hq0 : NeZero q,
      letI : NeZero q := hq0
      2 ≤ q ∧
        qaryGaussianBenchmark q
            (projectionBlockMixtureCorrelationBound D ρ) + η
          ≤ δ / 2 := by
  let r : ℝ := projectionBlockMixtureCorrelationBound D ρ
  have hr0 : 0 < r :=
    projectionBlockMixtureCorrelationBound_pos hD hρ0 hρ1
  have hr1 : r < 1 :=
    projectionBlockMixtureCorrelationBound_lt_one hρ1
  have hδhalf : 0 < δ / 2 := by linarith
  rcases UniqueGames.exists_q_baseline_lt_half_delta
      (ρ := r) (δ := δ / 2) ⟨hr0, hr1⟩ hδhalf with
    ⟨q, hq, hbench_lt⟩
  have hq0 : NeZero q :=
    ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 2) hq)⟩
  let : NeZero q := hq0
  have hbench :
      qaryGaussianBenchmark q r < δ / 4 := by
    have hbench' :
        qaryGaussianBenchmark q r < δ / 2 / 2 := by
      simpa [qaryGaussianBenchmark_eq_borelGamma, r] using hbench_lt
    have htarget : δ / 2 / 2 = δ / 4 := by ring
    simpa [htarget] using hbench'
  refine ⟨q, hq0, hq, ?_⟩
  linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
