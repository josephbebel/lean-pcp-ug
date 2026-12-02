import Games.Rao.Concentration.Budget.Size

/-!
# Theorem 7 with the density threshold time

Rao states Theorem 7 (the concentration bound) with an unspecified universal constant. The
formal main lemma uses the threshold parameter `β = δ / 400`, and this file proves the
concentration bound with prefix length `⌈t⌉` for `t = raoDensityBudgetTime (δ / 400) n c a`
and `a = 1 - ε + δ / 4`, which gives the explicit exponent constant `1 / 320000`:

`P[at least ⌈(1 - ε + δ) n⌉ wins] ≤ 2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ²/320000) n / (c - log₂ a))`.

The preliminary lemmas bound the denominator `c + β² - log₂ a` and compare `⌈t⌉` with `n`,
`β² n` and the exponent.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- For `c ≥ 0` and `-log₂ a ≥ 0`, the denominator `c + β² - log₂ a` is at least `β²`. -/
theorem raoDensityBudgetTime_denominator_ge_beta_sq {β c a : ℝ}
    (hc : 0 ≤ c)
    (hlogNonneg : 0 ≤ -log2 a) :
    β ^ 2 ≤ c + β ^ 2 - log2 a := by
  linarith [sq_nonneg β]

/-- For `c ≥ 1` and `-log₂ a ≥ 0`, the denominator `c + β² - log₂ a` is at least `1`. -/
theorem raoDensityBudgetTime_denominator_one {β c a : ℝ}
    (hc : 1 ≤ c)
    (hlogNonneg : 0 ≤ -log2 a) :
    1 ≤ c + β ^ 2 - log2 a := by
  nlinarith [sq_nonneg β]

/-- If the denominator `c + β² - log₂ a` is positive and at least `β²`, then
`raoDensityBudgetTime β n c a ≤ n` (for `n ≥ 0`). -/
theorem raoDensityBudgetTime_le_n_of_denominator_ge_beta_sq {β n c a : ℝ}
    (hn : 0 ≤ n)
    (hdenPos : 0 < c + β ^ 2 - log2 a)
    (hdenGe : β ^ 2 ≤ c + β ^ 2 - log2 a) :
    raoDensityBudgetTime β n c a ≤ n := by
  unfold raoDensityBudgetTime
  rw [div_le_iff₀ hdenPos]
  have hmul := mul_le_mul_of_nonneg_left hdenGe hn
  nlinarith

/-- Ceiling form of `raoDensityBudgetTime_le_n_of_denominator_ge_beta_sq`. -/
theorem ceil_raoDensityBudgetTime_le_nat_of_denominator_ge_beta_sq {n : ℕ} {β c a : ℝ}
    (hdenPos : 0 < c + β ^ 2 - log2 a)
    (hdenGe : β ^ 2 ≤ c + β ^ 2 - log2 a) :
    Nat.ceil (raoDensityBudgetTime β (n : ℝ) c a) ≤ n := by
  exact Nat.ceil_le.mpr
    (raoDensityBudgetTime_le_n_of_denominator_ge_beta_sq (n := (n : ℝ))
      (β := β) (c := c) (a := a) (Nat.cast_nonneg n) hdenPos hdenGe)

/-- If the denominator `c + β² - log₂ a` is at least one, then
`raoDensityBudgetTime β n c a ≤ β² n`. -/
theorem raoDensityBudgetTime_le_beta_sq_mul_n_of_one_le_denominator {β n c a : ℝ}
    (hn : 0 ≤ n)
    (hdenOne : 1 ≤ c + β ^ 2 - log2 a) :
    raoDensityBudgetTime β n c a ≤ β ^ 2 * n := by
  have hnumNonneg : 0 ≤ β ^ 2 * n := mul_nonneg (sq_nonneg β) hn
  have hdenPos : 0 < c + β ^ 2 - log2 a := lt_of_lt_of_le zero_lt_one hdenOne
  unfold raoDensityBudgetTime
  rw [div_le_iff₀ hdenPos]
  have hmul : β ^ 2 * n ≤ β ^ 2 * n * (c + β ^ 2 - log2 a) :=
    le_mul_of_one_le_right hnumNonneg hdenOne
  simpa [mul_assoc] using hmul

/-- For `β = δ / 400` and `a = 1 - ε + δ / 4`: if the denominator is at least one and
`(δ/4 - β²) n ≥ 1`, then `t + 1 ≤ (δ/4) n`, so `⌈t⌉ ≤ (δ/4) n`. -/
theorem raoDensityBudgetTime_delta_over_four_hundred_add_one_le_delta_div_four_mul_nat
    {n : ℕ} {c ε δ : ℝ}
    (hdenOne : 1 ≤ c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4))
    (hlarge : 1 ≤ (δ / 4 - (δ / 400) ^ 2) * (n : ℝ)) :
    raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4) + 1 ≤
      (δ / 4) * (n : ℝ) := by
  have ht := raoDensityBudgetTime_le_beta_sq_mul_n_of_one_le_denominator
    (β := δ / 400) (n := (n : ℝ)) (c := c) (a := 1 - ε + δ / 4)
    (Nat.cast_nonneg n) hdenOne
  nlinarith

/-- For `c ≥ 0`, `0 ≤ δ ≤ ε` and `1 - ε + δ/4 > 0`, the denominator
`c - log₂(1 - ε + δ/4)` is at least `(δ/400)²`. -/
theorem density_denominator_dominates_delta_over_four_hundred_sq {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ : 0 ≤ δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    (δ / 400) ^ 2 ≤ c - log2 (1 - ε + δ / 4) := by
  let a : ℝ := 1 - ε + δ / 4
  have ha_le_one : a ≤ 1 := by
    dsimp [a]
    nlinarith
  have hlog := one_sub_sq_le_log2_inv (x := a) (by simpa [a] using hbasePos) ha_le_one
  have hbeta_le_gap : δ / 400 ≤ 1 - a := by
    dsimp [a]
    nlinarith
  have hbeta_nonneg : 0 ≤ δ / 400 := by positivity
  have hsq : (δ / 400) ^ 2 ≤ (1 - a) ^ 2 :=
    pow_le_pow_left₀ hbeta_nonneg hbeta_le_gap 2
  have hneglog : (1 - a) ^ 2 ≤ -log2 a := by
    simpa [log2_inv] using hlog
  calc
    (δ / 400) ^ 2 ≤ (1 - a) ^ 2 := hsq
    _ ≤ -log2 a := hneglog
    _ ≤ c - log2 a := by linarith
    _ = c - log2 (1 - ε + δ / 4) := by rfl

/-- With `D = c - log₂ a` positive and at least `β²`, the exponent `(β²/2) n / D` is at most
`⌈raoDensityBudgetTime β n c a⌉`. -/
theorem density_rate_le_ceil {n : ℕ} {β c a : ℝ}
    (hD : 0 < c - log2 a)
    (hdom : β ^ 2 ≤ c - log2 a) :
    (β ^ 2 / 2) * (n : ℝ) / (c - log2 a) ≤
      (Nat.ceil (raoDensityBudgetTime β (n : ℝ) c a) : ℝ) := by
  let D : ℝ := c - log2 a
  have hcore : (β ^ 2 / 2) * (n : ℝ) / D ≤ β ^ 2 * (n : ℝ) / (D + β ^ 2) :=
    half_beta_sq_mul_div_le_beta_sq_mul_div_add (β := β) (D := D) (n := (n : ℝ))
      (Nat.cast_nonneg n) (by simpa [D] using hD) (by simpa [D] using hdom)
  have htime : raoDensityBudgetTime β (n : ℝ) c a = β ^ 2 * (n : ℝ) / (D + β ^ 2) := by
    unfold raoDensityBudgetTime
    dsimp [D]
    ring_nf
  rw [htime]
  exact le_trans hcore (Nat.le_ceil _)

/-- For `c ≥ 0`, `0 < δ ≤ ε` and `1 - ε + δ/4 > 0`, the exponent
`(δ²/320000) n / (c - log₂(1 - ε + δ/4))` is at most `⌈raoDensityBudgetTime (δ/400) n c a⌉`,
where `a = 1 - ε + δ/4`. -/
theorem density_rate_delta_over_four_hundred_le_ceil_of_delta_le_epsilon
    {n : ℕ} {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    (δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) ≤
      (Nat.ceil (raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4)) : ℝ) := by
  have hdom : (δ / 400) ^ 2 ≤ c - log2 (1 - ε + δ / 4) :=
    density_denominator_dominates_delta_over_four_hundred_sq hc hδ.le hδε hbasePos
  have hD : 0 < c - log2 (1 - ε + δ / 4) := by
    exact lt_of_lt_of_le (by positivity : 0 < (δ / 400) ^ 2) hdom
  convert density_rate_le_ceil (n := n) (β := δ / 400) (c := c)
    (a := 1 - ε + δ / 4) hD hdom using 1
  ring

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 7 of Rao with explicit constant: if the game has value at most `1 - ε`,
`0 < δ ≤ ε`, `c ≥ 1`, and `n` is large enough (the hypotheses `hlarge`, `hsizeLarge` and the
slack `hbudgetSlack` absorbing the ceiling of `t = raoDensityBudgetTime (δ / 400) n c a`), then
the probability of winning at least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ²/320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_density_budget_time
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
    (hbudgetSlack :
      -log2 (1 - ε + δ / 4) + (δ / 400) ^ 2 ≤
        c * raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4)) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  let t : ℝ := raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4)
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have hbaseLeOne : 1 - ε + δ / 4 ≤ 1 := by nlinarith
  have hlogNonneg : 0 ≤ -log2 (1 - ε + δ / 4) := by
    exact neg_nonneg.mpr (log2_nonpos_of_pos_le_one hbasePos hbaseLeOne)
  have hdenGe : (δ / 400) ^ 2 ≤ c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4) :=
    raoDensityBudgetTime_denominator_ge_beta_sq (β := δ / 400) hc0 hlogNonneg
  have hdenPos : 0 < c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4) :=
    lt_of_lt_of_le (by positivity : 0 < (δ / 400) ^ 2) hdenGe
  have hdenOne : 1 ≤ c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4) :=
    raoDensityBudgetTime_denominator_one (β := δ / 400) hc hlogNonneg
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact raoDensityBudgetTime_nonneg (Nat.cast_nonneg n) hdenPos
  have hceiln : Nat.ceil t ≤ n := by
    dsimp [t]
    exact ceil_raoDensityBudgetTime_le_nat_of_denominator_ge_beta_sq
      (n := n) (β := δ / 400) (c := c) (a := 1 - ε + δ / 4) hdenPos hdenGe
  have htSmall : t + 1 ≤ (δ / 4) * (n : ℝ) := by
    dsimp [t]
    exact raoDensityBudgetTime_delta_over_four_hundred_add_one_le_delta_div_four_mul_nat
      (n := n) (c := c) (ε := ε) (δ := δ) hdenOne hlarge
  have hceilSmall : (Nat.ceil t : ℝ) ≤ (δ / 4) * (n : ℝ) :=
    ceil_le_of_nonneg_add_one_le ht0 htSmall
  have hsizeGlobal :
      log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
        ((n - Nat.ceil t : ℕ) : ℝ) :=
    size_budget_of_fraction_remaining (n := n) (k := Nat.ceil t) (η := δ / 4)
      hceiln hceilSmall hsizeLarge
  have hbudgetGlobal :
      (-log2 (1 - ε + δ / 4)) * (Nat.ceil t : ℝ) ≤
        (δ / 400) ^ 2 * ((n - Nat.ceil t : ℕ) : ℝ) := by
    dsimp [t]
    exact raoDensityBudgetTime_delta_over_four_hundred_ceil_log_budget_of_slack
      (n := n) (c := c) (ε := ε) (δ := δ) hδ.le hδε hbasePos hdenPos hceiln
      hbudgetSlack
  have hrceil :
      (δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) ≤
        (Nat.ceil t : ℝ) := by
    dsimp [t]
    exact density_rate_delta_over_four_hundred_le_ceil_of_delta_le_epsilon
      (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos
  exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_paper_decay_of_real_time_global_log_budget
    n σ hrceil ht0 htSmall hceiln hbasePos hdenBase hval hδ hsizeGlobal hbudgetGlobal

end

end

end Games.Rao
