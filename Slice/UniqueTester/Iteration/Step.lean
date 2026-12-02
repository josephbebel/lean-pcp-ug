import Probability.Average.Basic
import Slice.Walk
import Slice.Restrict              -- mean_indicator_restrictAt_eq_conditionalMean, one_step_density_increment
import Slice.BlockBump             -- hasSingletonBump, conditionalMean
import Slice.Influence.Sum          -- exists_coord_with_influence_le_avg
import Slice.UniqueTester.Iteration.InfluenceChoice       -- no_bump_iff_forall_conditionalMean_le, choose_coord_small_influence_under_no_bump

import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-!
# One-Step Iteration for Density Increment

This file provides the core one-step disjunction used in the density increment
iteration for the UGC hardness proof. At each step, we either:
1. Find a coordinate with a "bump" that yields a multiplicative density increment, or
2. Find a coordinate with low influence and bounded conditional mean.

## Main Results

* `density_increment_under_bump_at_scale`: A bump implies a density increment.
* `choose_lowInfluence_coord_and_restrict_mean`: Under no-bump, find a low-influence coordinate.
* `iterate_or_bump_step`: The one-step disjunction combining both branches.
-/

noncomputable section
open BigOperators

namespace Slice.UniqueTester
open Probability

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- **Density increment under a singleton bump.**

If `U` has a singleton bump by factor `1 + c_0` over mean `mu`, then for any
scale `kappa` with `0 < kappa <= c_0`, there exists a coordinate `i` such that
restricting on `{S : i in S}` and deleting `i` yields a new mean at least `(1 + kappa) * mu`.

The proof applies `one_step_density_increment` with increment `Delta := kappa * mu`. -/
lemma density_increment_under_bump_at_scale
  (hr : 0 < r) (hrn : r ≤ n)
  (U : Finset (Slice n r))
  (μ c₀ κ : ℝ) (hκpos : 0 < κ) (hκle : κ ≤ c₀)
  (hBump : hasSingletonBump U c₀ μ) :
  ∃ i : Fin n, avg (indicatorRestrictAt hr U i) ≥ (1 + κ) * μ := by
  classical
  rcases hBump with ⟨i, hi⟩
  -- From bump: α_i > (1 + c₀) μ ≥ (1 + κ) μ
  have hcmp : (1 + κ) * μ ≤ conditionalMean (indicator U) i := by
    -- Case split on sign of μ
    by_cases hμ : 0 ≤ μ
    · -- If μ ≥ 0, multiply inequality κ ≤ c₀ by μ
      have h1 : (1 + κ) ≤ (1 + c₀) := by linarith
      have h2 : (1 + κ) * μ ≤ (1 + c₀) * μ :=
        mul_le_mul_of_nonneg_right h1 hμ
      exact le_trans h2 (le_of_lt hi)
    · -- If μ < 0, then (1 + κ) * μ < 0
      push Not at hμ
      have hκpos' : 0 < 1 + κ := by linarith
      have hneg : (1 + κ) * μ < 0 := mul_neg_of_pos_of_neg hκpos' hμ
      -- conditionalMean of indicator is in [0, 1], so ≥ 0
      have hcm_nonneg : 0 ≤ conditionalMean (indicator U) i := by
        -- conditionalMean is avg / denom, where avg is sum of indicators / card
        -- Each indicator value is 0 or 1, so sum ≥ 0, so avg ≥ 0
        -- Division by positive denom preserves ≥ 0
        simp only [conditionalMean]
        split_ifs with hdenom
        · linarith
        · apply div_nonneg
          · simp only [avg]
            apply div_nonneg
            · apply Finset.sum_nonneg
              intro S _
              by_cases hmem : i ∈ S.val
              · simp [hmem]
                unfold indicator
                by_cases hU : S ∈ U
                · simp [hU]
                · simp [hU]
              · simp [hmem]
            · exact Nat.cast_nonneg _
          · have hr_pos : 0 < r := hr
            have hn_pos : 0 < n := by
              by_contra h'
              push Not at h'
              interval_cases n
              · -- n = 0, so r ≤ 0, but r > 0, contradiction
                linarith [hrn]
            have : (0 : ℝ) < r / n := by
              apply div_pos <;> exact Nat.cast_pos.mpr ‹_›
            linarith
      linarith
  -- Apply one-step density increment with Δ = κ μ
  -- We have: (1 + κ) * μ ≤ conditionalMean, and (1 + κ) * μ = μ + κ * μ
  have hcmp' : conditionalMean (indicator U) i ≥ μ + κ * μ := by
    have : (1 + κ) * μ = μ + κ * μ := by ring
    rw [← this]
    exact hcmp
  have hStep := one_step_density_increment hr hrn U i μ (κ * μ) hcmp'
  -- Conclude avg ≥ (1 + κ) μ
  use i
  have : μ + κ * μ = (1 + κ) * μ := by ring
  rw [← this]
  exact hStep

/-- **Low-influence coordinate choice under no-bump.**

If there is no singleton bump of factor `1 + c_0`, then there exists a coordinate `i`
satisfying both:
1. Its normalized influence is at most the average: `Inf_i <= (2/n) * E(1_U)`.
2. Its restricted mean is bounded: `avg(1_{U|i}) <= (1 + c_0) * mu`.

The restricted mean equals the conditional mean by `mean_indicator_restrictAt_eq_conditionalMean`. -/
lemma choose_lowInfluence_coord_and_restrict_mean
  (hr : 0 < r) (hrn_lt : r < n) (hn : 0 < n)
  (U : Finset (Slice n r)) (μ c₀ : ℝ)
  (hNoBump : ¬ hasSingletonBump U c₀ μ) :
  ∃ i : Fin n,
    normalizedInfluence (indicator U) i
      ≤ (2 / (n : ℝ)) * energy (indicator U)
    ∧
    avg (indicatorRestrictAt hr U i) ≤ (1 + c₀) * μ := by
  classical
  -- Pick i with influence ≤ average and conditional mean bounded.
  rcases choose_coord_small_influence_under_no_bump
          hn U μ c₀ hNoBump
    with ⟨i, hiInf, hiCond⟩
  -- Turn conditional-mean bound into restricted-mean bound.
  have hRestr :
    avg (indicatorRestrictAt hr U i)
      = conditionalMean (indicator U) i :=
    mean_indicator_restrictAt_eq_conditionalMean hr
      (by exact le_of_lt hrn_lt) U i
  exact ⟨i, hiInf, by simpa [hRestr] using hiCond⟩

/-- **One-step iterate-or-bump disjunction.**

Given parameters `mu`, `c_0`, and `kappa` with `0 < kappa <= c_0`, exactly one of
the following holds:

1. **Bump branch**: There exists a coordinate whose restriction yields a
   multiplicative density increment `(1 + kappa) * mu`.

2. **No-bump branch**: There exists a coordinate with influence at most `(2/n) * E(1_U)`
   and restricted mean at most `(1 + c_0) * mu`.

This disjunction is the core of the density increment iteration. -/
lemma iterate_or_bump_step
  (hr : 0 < r) (hrn_lt : r < n) (hn : 0 < n)
  (U : Finset (Slice n r))
  (μ c₀ κ : ℝ) (hκpos : 0 < κ) (hκle : κ ≤ c₀) :
  (∃ i : Fin n, avg (indicatorRestrictAt hr U i) ≥ (1 + κ) * μ)
  ∨
  (∃ i : Fin n,
      normalizedInfluence (indicator U) i
        ≤ (2 / (n : ℝ)) * energy (indicator U)
      ∧ avg (indicatorRestrictAt hr U i) ≤ (1 + c₀) * μ) := by
  classical
  by_cases hBump : hasSingletonBump U c₀ μ
  · -- Bump case: get increment at chosen scale κ.
    have := density_increment_under_bump_at_scale
      hr (le_of_lt hrn_lt) U μ c₀ κ hκpos hκle hBump
    exact Or.inl this
  · -- No bump: pick low-influence coordinate with restricted mean control.
    have := choose_lowInfluence_coord_and_restrict_mean
      hr hrn_lt hn U μ c₀ hBump
    exact Or.inr this

end Slice.UniqueTester
