import UniqueGames.InfluenceList.BorellMargin

/-!
# UniqueGames.ConstantRegime.InfluenceList.Borell.PowerMargin

Computable Borell-margin bounds for the near-one parametrization
`rho = 1 - alpha`.

`Gaussian.q_mul_borelGamma_one_div_q_le` bounds the balanced q-ary Borell benchmark
by `q ^ (-(1 - rho) / (1 + rho))`.  This file specializes that estimate to the
parameter `rho = 1 - alpha`, giving a concrete sufficient condition for the
positive local margin used by the influence-list route.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/--
Power-law upper bound for the balanced q-ary Borell benchmark at
`rho = 1 - alpha`.
-/
theorem q_mul_borelGamma_rhoOfAlpha_one_div_q_le_power
    (q : ℕ) [NeZero q] {α : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1) :
    (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q)
      ≤
    (q : ℝ) ^ (-(α / (2 - α))) := by
  have hρ := longCodeRhoOfAlpha_pos_lt_one hα
  have hbase :=
    Gaussian.q_mul_borelGamma_one_div_q_le
      q hq (ρ := longCodeRhoOfAlpha α) hρ
  have hexp :
      (longCodeRhoOfAlpha α - 1) / (1 + longCodeRhoOfAlpha α)
        =
      -(α / (2 - α)) := by
    unfold longCodeRhoOfAlpha
    have hden : 2 - α ≠ 0 := by linarith
    have hden' : 1 + (1 - α) ≠ 0 := by linarith
    field_simp [hden, hden']
    ring
  simpa [hexp] using hbase

/--
The paper-facing Borell partition benchmark is bounded by the computable
near-one power benchmark plus the local error.
-/
theorem longCodeBorellPartitionBenchmark_rhoOfAlpha_le_power_add
    (q : ℕ) [NeZero q] {α ε : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1) :
    longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) ε
      ≤
    (q : ℝ) ^ (-(α / (2 - α))) + ε := by
  have hbase :=
    q_mul_borelGamma_rhoOfAlpha_one_div_q_le_power q hq hα
  unfold longCodeBorellPartitionBenchmark
  linarith

/-- The computable near-one power benchmark is strictly below one. -/
theorem rhoOfAlpha_powerBenchmark_lt_one
    (q : ℕ) [NeZero q] {α : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1) :
    (q : ℝ) ^ (-(α / (2 - α))) < 1 := by
  have hq_gt_one : (1 : ℝ) < q := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hq)
  have hden_pos : 0 < 2 - α := by linarith
  have hexp_neg : -(α / (2 - α)) < 0 := by
    have hfrac_pos : 0 < α / (2 - α) := div_pos hα.1 hden_pos
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one hexp_neg

/-- Positive computable power gap below one. -/
theorem rhoOfAlpha_powerGap_pos
    (q : ℕ) [NeZero q] {α : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1) :
    0 < 1 - (q : ℝ) ^ (-(α / (2 - α))) := by
  exact sub_pos.mpr (rhoOfAlpha_powerBenchmark_lt_one q hq hα)

/--
The computable power gap minus local error is a lower bound for the actual
Borell partition margin.
-/
theorem rhoOfAlpha_powerGap_sub_error_le_borellPartitionMargin
    (q : ℕ) [NeZero q] {α ε : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1) :
    1 - (q : ℝ) ^ (-(α / (2 - α))) - ε
      ≤
    longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) ε := by
  have hbenchmark :=
    longCodeBorellPartitionBenchmark_rhoOfAlpha_le_power_add
      q hq hα (ε := ε)
  unfold longCodeBorellPartitionMargin
  linarith

/-- Strict positivity of the computable power gap after subtracting a small local error. -/
theorem rhoOfAlpha_powerGap_sub_error_pos
    (q : ℕ) [NeZero q] {α ε : ℝ}
    (hε : ε < 1 - (q : ℝ) ^ (-(α / (2 - α)))) :
    0 < 1 - (q : ℝ) ^ (-(α / (2 - α))) - ε := by
  linarith

/--
The concrete power gap is a sufficient condition for the abstract Borell
baseline gap.
-/
theorem eps_lt_borell_base_gap_of_lt_power_gap
    (q : ℕ) [NeZero q] {α ε : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1)
    (hε : ε < 1 - (q : ℝ) ^ (-(α / (2 - α)))) :
    ε < 1 - (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q) := by
  have hbase :=
    q_mul_borelGamma_rhoOfAlpha_one_div_q_le_power q hq hα
  linarith

/--
Positive actual Borell margin from the computable power-gap assumption.
-/
theorem longCodeBorellPartitionMargin_rhoOfAlpha_pos_of_error_lt_power_gap
    (q : ℕ) [NeZero q] {α ε : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1)
    (hε : ε < 1 - (q : ℝ) ^ (-(α / (2 - α)))) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) ε := by
  exact longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα
    (eps_lt_borell_base_gap_of_lt_power_gap q hq hα hε)

end

end UniqueGames.ConstantRegime
