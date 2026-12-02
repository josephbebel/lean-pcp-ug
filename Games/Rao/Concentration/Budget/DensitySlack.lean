import Games.Rao.Concentration.Budget.DensityEndpoint

/-!
# Theorem 7 with a polynomial slack hypothesis

The explicit form of Rao's Theorem 7 in `Games.Rao.Concentration.Budget.DensityEndpoint` assumes
a slack inequality `-log₂ a + β² ≤ c t` for `t = raoDensityBudgetTime β n c a`, which absorbs
the rounding of `t` to `⌈t⌉`. This file derives that inequality from the condition
`(-log₂ a + β²)(c + β² - log₂ a) ≤ c β² n`, which does not mention `t`, and restates the theorem
with it.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- If `(-log₂ a + β²)(c + β² - log₂ a) ≤ c β² n` and the denominator `c + β² - log₂ a` is
positive, then `-log₂ a + β² ≤ c · raoDensityBudgetTime β n c a`. -/
theorem raoDensityBudgetTime_slack_of_mul_budget {β n c a : ℝ}
    (hdenPos : 0 < c + β ^ 2 - log2 a)
    (hbudgetLarge : (-log2 a + β ^ 2) * (c + β ^ 2 - log2 a) ≤ c * (β ^ 2 * n)) :
    -log2 a + β ^ 2 ≤ c * raoDensityBudgetTime β n c a := by
  unfold raoDensityBudgetTime
  rw [← mul_div_assoc]
  rw [le_div_iff₀ hdenPos]
  nlinarith

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 7 of Rao with explicit constant, as in
`rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_density_budget_time`, with the ceiling
slack replaced by the hypothesis
`(-log₂ a + β²)(c + β² - log₂ a) ≤ c β² n` for `a = 1 - ε + δ/4`, `β = δ/400`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_density_budget_product
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hlarge : 1 ≤ (δ / 4 - (δ / 400) ^ 2) * (n : ℝ))
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε)
    (hsizeLarge :
      log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
        (1 - δ / 4) * (n : ℝ))
    (hbudgetLarge :
      (-log2 (1 - ε + δ / 4) + (δ / 400) ^ 2) *
          (c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4)) ≤
        c * ((δ / 400) ^ 2 * (n : ℝ))) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have hbaseLeOne : 1 - ε + δ / 4 ≤ 1 := by nlinarith
  have hlogNonneg : 0 ≤ -log2 (1 - ε + δ / 4) := by
    exact neg_nonneg.mpr (log2_nonpos_of_pos_le_one hbasePos hbaseLeOne)
  have hdenGe : (δ / 400) ^ 2 ≤ c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4) :=
    raoDensityBudgetTime_denominator_ge_beta_sq (β := δ / 400) hc0 hlogNonneg
  have hdenPos : 0 < c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4) :=
    lt_of_lt_of_le (by positivity : 0 < (δ / 400) ^ 2) hdenGe
  exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_density_budget_time
    n σ hc hδ hδε hlarge hbasePos hdenBase hval hsizeLarge
    (raoDensityBudgetTime_slack_of_mul_budget
      (β := δ / 400) (n := (n : ℝ)) (c := c) (a := 1 - ε + δ / 4)
      hdenPos hbudgetLarge)

end

end

end Games.Rao
