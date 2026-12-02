import Games.Rao.Concentration.Budget.DensitySlack

/-!
# Theorem 7 above an explicit threshold on `n`

This file collects the three lower bounds on `n` assumed by the explicit form of Rao's
Theorem 7 (in `Games.Rao.Concentration.Budget.DensitySlack`) into a single threshold
`raoDensityEndpointLargeNThreshold c ε δ`, and restates the theorem for every `n` above it. This
is the formal counterpart of the paper's final "for a small enough universal constant" step; the
constants come from the formal main lemma with `β = δ / 400`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- The threshold on `n`: with `β = δ / 400` and `a = 1 - ε + δ / 4`, the maximum of
`(δ/4 - β²)⁻¹`, `log₂((5β²)⁻¹) / (2β²(1 - δ/4))` and
`(-log₂ a + β²)(c + β² - log₂ a) / (c β²)`. -/
def raoDensityEndpointLargeNThreshold (c ε δ : ℝ) : ℝ :=
  let β := δ / 400
  let a := 1 - ε + δ / 4
  let sizeBudget := log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2)
  max ((δ / 4 - β ^ 2)⁻¹)
    (max (sizeBudget / (1 - δ / 4))
      (((-log2 a + β ^ 2) * (c + β ^ 2 - log2 a)) / (c * β ^ 2)))

/-- `δ/4 - (δ/400)² > 0` for `0 < δ ≤ 1`. -/
theorem delta_div_four_sub_sq_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < δ / 4 - (δ / 400) ^ 2 := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  have hsq_le : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr hδ1)]
  nlinarith

/-- `1 - δ/4 > 0` for `δ ≤ 1`. -/
theorem one_sub_delta_div_four_pos {δ : ℝ} (hδ1 : δ ≤ 1) :
    0 < 1 - δ / 4 := by
  nlinarith

/-- For `c ≥ 1`, `0 < δ ≤ 1` and `n ≥ raoDensityEndpointLargeNThreshold c ε δ`, the three
lower bounds on `n` assumed by
`rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_density_budget_product` hold. -/
theorem raoDensityEndpoint_largeN_conditions
    {n : ℕ} {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hN : raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ)) :
    (1 ≤ (δ / 4 - (δ / 400) ^ 2) * (n : ℝ)) ∧
    (log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
      (1 - δ / 4) * (n : ℝ)) ∧
    ((-log2 (1 - ε + δ / 4) + (δ / 400) ^ 2) *
        (c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4)) ≤
      c * ((δ / 400) ^ 2 * (n : ℝ))) := by
  let β : ℝ := δ / 400
  let a : ℝ := 1 - ε + δ / 4
  let sizeBudget : ℝ := log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2)
  have hsmallThresh : (δ / 4 - β ^ 2)⁻¹ ≤ (n : ℝ) := by
    exact le_trans (le_max_left _ _) hN
  have hsizeThresh : sizeBudget / (1 - δ / 4) ≤ (n : ℝ) := by
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hbudgetThresh :
      ((-log2 a + β ^ 2) * (c + β ^ 2 - log2 a)) / (c * β ^ 2) ≤ (n : ℝ) := by
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hsmallDen : 0 < δ / 4 - β ^ 2 := by
    dsimp [β]
    exact delta_div_four_sub_sq_pos hδ hδ1
  have hsizeDen : 0 < 1 - δ / 4 := one_sub_delta_div_four_pos hδ1
  have hbudgetDen : 0 < c * β ^ 2 := by
    have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hβpos : 0 < β := by dsimp [β]; positivity
    positivity
  have hlarge : 1 ≤ (δ / 4 - β ^ 2) * (n : ℝ) := by
    have h := hsmallThresh
    rw [inv_eq_one_div] at h
    rw [div_le_iff₀ hsmallDen] at h
    nlinarith
  have hsize : sizeBudget ≤ (1 - δ / 4) * (n : ℝ) := by
    have h := hsizeThresh
    rw [div_le_iff₀ hsizeDen] at h
    nlinarith
  have hbudget :
      (-log2 a + β ^ 2) * (c + β ^ 2 - log2 a) ≤ c * (β ^ 2 * (n : ℝ)) := by
    have h := hbudgetThresh
    rw [div_le_iff₀ hbudgetDen] at h
    nlinarith
  constructor
  · dsimp [β] at hlarge
    exact hlarge
  constructor
  · dsimp [sizeBudget, β] at hsize
    exact hsize
  · dsimp [a, β] at hbudget
    exact hbudget

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 7 of Rao with explicit constants: if the game has value at most `1 - ε`,
`0 < δ ≤ min ε 1`, `c ≥ 1` and `n ≥ raoDensityEndpointLargeNThreshold c ε δ`, then the
probability of winning at least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ²/320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hδε : δ ≤ ε)
    (hN : raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ))
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  have hconds := raoDensityEndpoint_largeN_conditions (n := n) (c := c) (ε := ε) (δ := δ)
    hc hδ hδ1 hN
  exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_density_budget_product
    n σ hc hδ hδε hconds.1 hbasePos hdenBase hval hconds.2.1 hconds.2.2

end

end

end Games.Rao
