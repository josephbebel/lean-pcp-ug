import Slice.Walk
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean          -- for `normalizedInfluence`
import Slice.BlockBump               -- for `hasSingletonBump`, `conditionalMean`, etc.
import Slice.Influence.Sum            -- for `exists_coord_with_influence_le_avg`
import Mathlib.Tactic

/-!
# Coordinate Choice Under Influence and Bump Constraints

This file provides lemmas for choosing coordinates in the Johnson slice based on
normalized influence bounds and singleton bump conditions. These are key ingredients
in the density increment iteration for the UGC hardness proof.

## Main Results

* `normalizedInfluence_nonneg`: Normalized influence is always nonnegative.
* `no_bump_iff_forall_conditionalMean_le`: Characterizes absence of singleton bumps
  via pointwise conditional-mean bounds.
* `choose_coord_small_influence_under_no_bump`: Under no-bump, there exists a coordinate
  with influence at most the average and bounded conditional mean.
-/

noncomputable section
open BigOperators

namespace Slice.UniqueTester

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- **Nonnegativity of normalized influence.**

The normalized influence `Inf_i(f)` is a sum of squared differences divided by
a positive denominator, hence always nonnegative. -/
lemma normalizedInfluence_nonneg
  (hr : 0 < r) (hrn : r < n)
  (f : Slice n r → ℝ) (i : Fin n) :
  0 ≤ normalizedInfluence f i := by
  classical
  -- Unfold the definition of normalizedInfluence
  unfold normalizedInfluence
  -- Denominator positivity
  have dpos :
      (0 : ℝ) <
        (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by
    have h1 : (0 : ℝ) < Fintype.card (Slice n r) := by
      have : (0 : ℕ) < Fintype.card (Slice n r) := card_slice_pos (Nat.le_of_lt hrn)
      exact_mod_cast this
    have h2 : (0 : ℝ) < r := by
      exact_mod_cast hr
    have h3 : (0 : ℝ) < n - r := by
      have hn_r : 0 < n - r := Nat.sub_pos_of_lt hrn
      have : (0 : ℝ) < ((n - r) : ℕ) := by exact_mod_cast hn_r
      convert this using 2
      exact (Nat.cast_sub (Nat.le_of_lt hrn)).symm
    have : (0 : ℝ) < r * (n - r) := mul_pos h2 h3
    exact mul_pos h1 this
  -- The goal has division inside nested sums; prove each term is nonnegative
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.sum_nonneg
  intro ab hab
  -- Each term is (square) / positive, hence ≥ 0
  exact div_nonneg (sq_nonneg _) (le_of_lt dpos)

omit [DecidableEq (Fin n)] in
/-- **No-bump is equivalent to a pointwise conditional-mean upper bound.**

The negation of `hasSingletonBump U c_0 mu` is equivalent to requiring that
all coordinates have conditional mean at most `(1 + c_0) * mu`. -/
lemma no_bump_iff_forall_conditionalMean_le
  (U : Finset (Slice n r)) (μ c₀ : ℝ) :
  (¬ hasSingletonBump U c₀ μ)
  ↔ (∀ i : Fin n, conditionalMean (indicator U) i ≤ (1 + c₀) * μ) := by
  classical
  unfold hasSingletonBump
  constructor
  · intro h i
    -- From ¬∃i, (1+c₀)μ < α_i we get ∀i, α_i ≤ (1+c₀)μ
    have hforall : ∀ i : Fin n,
        ¬ ((1 + c₀) * μ < conditionalMean (indicator U) i) :=
      not_exists.mp h
    exact le_of_not_gt (hforall i)
  · intro h
    -- From ∀i, α_i ≤ (1+c₀)μ we conclude ¬∃i, (1+c₀)μ < α_i
    exact not_exists.mpr (fun i => not_lt.mpr (h i))

/-- **Coordinate choice under the no-bump condition.**

If there is no singleton bump by factor `1 + c_0` over mean `mu`, then there exists
a coordinate `i` satisfying both:
1. Its normalized influence is at most the average: `Inf_i <= (2/n) * E(f)`.
2. Its conditional mean is bounded: `alpha_i <= (1 + c_0) * mu`.

This is the key existential used in the no-bump branch of the iteration. -/
lemma choose_coord_small_influence_under_no_bump
  (hn : 0 < n)
  (U : Finset (Slice n r))
  (μ c₀ : ℝ)
  (hNoBump : ¬ hasSingletonBump U c₀ μ) :
  ∃ i : Fin n,
    normalizedInfluence (indicator U) i
      ≤ (2 / (n : ℝ)) * energy (indicator U)
    ∧
    conditionalMean (indicator U) i ≤ (1 + c₀) * μ := by
  classical
  -- Pick `i` with influence ≤ average (2/n)*energy.
  obtain ⟨i, hi⟩ :=
    exists_coord_with_influence_le_avg
      (indicator U) hn
  -- Under `¬ hasSingletonBump`, all conditional means are ≤ (1+c₀)μ.
  have hAll :=
    (no_bump_iff_forall_conditionalMean_le U μ c₀).mp hNoBump
  exact ⟨i, hi, hAll i⟩

end Slice.UniqueTester
