import PCP.BGHSV05.Theorem26.ChainCore
import PCP.BGHSV05.MainConstruct.Ingredient
import PCP.BGHSV05.Theorem26.Crossover

/-!
# What a per-level presentation loss costs the Stage-I chain

Presenting a language with a `B(K)`-gate decision circuit as Circuit Value costs the factor
`K/B(K)` of proximity (`isFarFromLanguage_toCircuitValueInput_budget`), and
`exists_restrict_presentedRobustVerifierSpec` transports robustness verbatim, so the ingredient
built from the Main Construct returns robustness `(1-γ)·δ₂·K/B(K)`. Writing `θ` for that
retention factor, `PCP.BGHSV05.iterate_composeBudgetRobust` reaches robustness `θ^i·ρ₀` after `i`
levels, and the chain's terminal proximity — hence the Main Construct's applicability floor
`1/(γδ)^p` (`generalMainConstruct_size_hypothesis_false_of_small`) — carries the extra factor
`θ^{-p·levels}`.

This module is the arithmetic of that factor. It is budget-agnostic: everything is stated for an
abstract retention factor `θ` and an abstract per-level bit cost `Lw = log₂(1/θ)`, so that the
linear budget (`Lw = log₂ c`) and the decision-complexity budget (`Lw = log₂ c + 2·log₂log₂ K`) are
two instances.  It imports `PCP.BGHSV05.MainConstruct.Ingredient`, which provides the
presented Main Construct (`exists_generalMainConstructFixedPresented`,
`exists_mainConstruct_budgetChainLevel`) and the physical decision-circuit chain it rests on.

## The two conclusions

* `levels_loss_tradeoff` — a *constant* per-level loss `w` is affordable exactly when
  `log₂ m ≳ p·log₂ w`, i.e. when the chain's per-level query-shrinking exponent `m` exceeds
  `w^p`. This is a **floor** on `m`, not a cap.
* `polylog_loss_exceeds_budget` — a per-level loss that is *polylog in the level's own statement
  size* is never affordable: one single level already costs `p·e·log₂log₂K₀` bits of the terminal
  proximity, whereas the whole query budget is only `log₂ B ≈ log₂log₂K₀` bits in the polylog-`q₀`
  regime the chain runs in.

## Where the per-level loss comes from

Instantiating the first bullet at the linear budget (`w = cIn`, `p = 4`) gives `m ≥ cIn⁴`, which is
compatible with the level-`0` size hypothesis `n^{1/m} ≥ m^{c·m}/(γδ)⁴`; that one caps `m` at
roughly `√(log₂log₂T / log₂log₂log₂T)`, far above any constant `cIn⁴`. So a *constant* per-level
loss is bought off by raising `m`. The second bullet says no amount of raising `m` buys off a
polylog one.

Relaxing the gate budget therefore does not make the Main Construct applicable: the per-level loss
is paid by `PCP.BGHSV04.circuitValueLanguage`, whose implicit input is the circuit's whole
`n`-slot variable array while only the first `k` slots are constrained, so relative distance
dilutes by exactly `k/n` (`PCP.BGHSV04.relativeDistance_padBinaryInput`). BGHSV04a measures the
proximity of a Circuit-Value instance against the circuit's *input*, where there is no dilution at
all and the chain's robustness decays only by `1-γ` per level. Closing the gap means removing the
dilution, e.g. presenting the padded coordinates as a repetition code of the real ones, so that a
far word stays far relative to the whole array, not enlarging `B`.

`PCP.BGHSV05.Theorem26.RepetitionCircuitValue` constructs that repetition-code presentation, and
the third section of this module re-runs the accounting at the loss it leaves. The outcome: the
per-level loss is the universal constant `c₀ = 23`, the constant-loss row applies, and it closes,
at the price of a *floor* `m ≥ 2^25` on the chain's per-level query-shrinking exponent
(`constantLoss_row_repetition`; `m > 23⁴` under the sharper accounting that drops the crude
`1/(1-γ) ≤ 2`). Because `log₂log₂T` is exponential in `log₂log₂log₂T`
(`two_pow_pred_theorem26LogLogLog_le`), the level-`0` cap `m ≲ √(log₂log₂T / log₂log₂log₂T)` grows
past any constant, so floor and cap are compatible for all large enough statements
(`sq_mul_succ_le_two_pow_of_log`). -/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The floor, with the per-level retention factor factored out -/

/-- **The chain's applicability floor splits as "the ideal floor" times `θ^{-p·levels}`.**

This is `PCP.BGHSV05.theorem26Gamma_floor_eq` with the retention factor left free. At `θ = 1` it is
the ideal accounting the linear chain assumes; at `θ = (1-γ)·K/B(K)` the second factor is the whole
price of presenting the level's language as Circuit Value inside the budget `B`. -/
theorem chainFloor_eq (γ ρ₀ θ : ℝ) (levels p : ℕ) :
    1 / (γ * (θ ^ levels * ρ₀)) ^ p = (1 / (γ * ρ₀) ^ p) * (1 / θ ^ levels) ^ p := by
  have h : γ * (θ ^ levels * ρ₀) = γ * ρ₀ * θ ^ levels := by ring
  rw [h, mul_pow, div_pow, one_pow]
  exact (one_div_mul_one_div _ _).symm

/-- The extra factor is at least `2^{p·levels}` once the per-level loss reaches `2`. -/
theorem two_pow_le_inv_pow {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) (levels p : ℕ) :
    (2 : ℝ) ^ (p * levels) ≤ (1 / θ ^ levels) ^ p := by
  have hmul : (2 : ℝ) * θ ≤ 1 := by linarith
  have h2 : (2 : ℝ) ^ levels ≤ 1 / θ ^ levels := by
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    exact pow_le_one₀ (by positivity) hmul
  calc (2 : ℝ) ^ (p * levels) = ((2 : ℝ) ^ levels) ^ p := by
        rw [← pow_mul, Nat.mul_comm]
    _ ≤ (1 / θ ^ levels) ^ p := pow_le_pow_left₀ (by positivity) h2 p

/-! ## The bit-level trade-off

The chain is constrained from two sides. Writing `QQ = log₂log₂ q₀` for the log-log of the base
query complexity, `BB = log₂log₂ B` for that of the terminal query budget, `Lm = log₂ m` and
`Lw = log₂ w` for the per-level loss factor `w`:

* one level replaces `K` by roughly `K^{1/m}`, so reaching the budget needs
  `QQ ≤ levels·Lm + BB`;
* the terminal floor `w^{p·levels}/(γρ₀)^p` must itself fit inside the query budget `B`, i.e.
  `p·levels·Lw ≤ log₂ B` — and in the regime the chain runs in, `log₂ B` is itself only about `QQ`.
-/

/-- **The per-level loss the chain can afford.**

`hred` is the query-shrinking requirement and `hfit` is the floor-fits-the-budget requirement.
The conclusion is the trade-off in its sharpest form: an affordable per-level loss must satisfy
`p·Lw·(QQ - BB) ≤ Bq·Lm`. With `QQ - BB ≈ Bq` — which is what the polylog-`q₀` regime gives, since
the terminal query budget's `log₂` and the base query complexity's `log₂log₂` are both
`Θ(log₂log₂log₂ T)` — this reads `p·Lw ≤ Lm`, i.e. **`m ≥ w^p`**. -/
theorem levels_loss_tradeoff {levels Lm Lw Bq QQ BB p : ℕ}
    (hred : QQ ≤ levels * Lm + BB) (hfit : p * (levels * Lw) ≤ Bq) :
    p * Lw * (QQ - BB) ≤ Bq * Lm := by
  have h1 : p * Lw * (QQ - BB) ≤ p * Lw * (levels * Lm) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : p * Lw * (levels * Lm) = (p * (levels * Lw)) * Lm := by ring
  calc p * Lw * (QQ - BB) ≤ p * Lw * (levels * Lm) := h1
    _ = (p * (levels * Lw)) * Lm := h2
    _ ≤ Bq * Lm := Nat.mul_le_mul_right _ hfit

/-- **A polylog per-level loss is never affordable.**

`hfit` is the floor-fits-the-budget requirement for a *single* level whose loss factor is
`(log₂ K₀)^e`, so `Lw = e·QQ` with `QQ = log₂log₂ K₀`. `hBq` records the regime: in the
polylog-`q₀` chain the terminal query budget is `B = Θ(log₂log₂T / log₂log₂log₂T)` while
`log₂ q₀ = Θ(log₂log₂T)`, so `log₂ B ≤ log₂log₂ q₀ + k` for an absolute constant `k`.

With `p ≥ 2` and `e ≥ 1` the two force `QQ ≤ k`: the statement is only satisfiable at a bounded
base query complexity. So the first composition level alone exhausts the entire query budget, at
**every** `m` — unlike a constant loss, which `levels_loss_tradeoff` shows is bought off by taking
`m ≥ w^p`. -/
theorem polylog_loss_exceeds_budget {p e QQ Bq k : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    (hfit : p * (e * QQ) ≤ Bq) (hBq : Bq ≤ QQ + k) : QQ ≤ k := by
  have h : 2 * (1 * QQ) ≤ p * (e * QQ) :=
    Nat.mul_le_mul hp (Nat.mul_le_mul_right _ he)
  omega

/-! ## Re-running the accounting at the undiluted per-level loss

`PCP.BGHSV05.Theorem26.RepetitionCircuitValue` removes the dilution: the pad coordinates are
presented as a *repetition code* of the real ones, so every coordinate of the presented word is
constrained and `relativeDistance_repEncode_le_of_dvd` preserves relative distance exactly when
`K ∣ n` — which is the shape `exists_canonicalPad` normalizes to. The only surviving loss is
`exists_repLift_linearCircuitPresented`'s **universal** constant `c₀ = 23`, the DNF cost of the
two-bit code checks; it does not depend on `K` nor on the language's own gate budget.

The chain's per-level retention factor is therefore `θ = (1-γ)·(1/c₀)`, a constant, and the
constant-loss row of `levels_loss_tradeoff` applies. The lemmas below run it in the affordable
direction: they take the row's hypothesis and *produce* `p·(levels·Lw) ≤ Bq`, i.e. they show the
compounded floor factor `(1/θ^levels)^p` fits inside the query budget `2^Bq`.
-/

/-- **The per-level loss of the repetition-code presentation is at most `2·c₀`.**

`θ = (1-γ)·(1/c₀)` with `γ ≤ 1/2`, so `1/θ = c₀/(1-γ) ≤ 2·c₀`. The crude `1/(1-γ) ≤ 2` is all that
is needed: the point is that the bound is a constant, and in the chain's regime
`γ = s/(levels+2)` is far smaller, so the true per-level loss tends to `c₀`. -/
theorem inv_retention_le_two_mul {c₀ : ℕ} {γ : ℝ} (hγ : γ ≤ 1 / 2) (hc₀ : 0 < c₀) :
    1 / ((1 - γ) * (1 / (c₀ : ℝ))) ≤ 2 * (c₀ : ℝ) := by
  have hc0R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have h1 : (0 : ℝ) < 1 - γ := by linarith
  have hpos : (0 : ℝ) < (1 - γ) * (1 / (c₀ : ℝ)) := mul_pos h1 (by positivity)
  rw [div_le_iff₀ hpos]
  have hcancel : 2 * (c₀ : ℝ) * ((1 - γ) * (1 / (c₀ : ℝ))) = 2 * (1 - γ) := by
    field_simp
  rw [hcancel]
  linarith

/-- At the repetition-code presentation's universal constant `c₀ = 23` the per-level loss costs
`6` bits: `2·23 = 46 ≤ 64`. -/
theorem repetitionLoss_le_two_pow_six {γ : ℝ} (hγ : γ ≤ 1 / 2) :
    1 / ((1 - γ) * (1 / (23 : ℝ))) ≤ 2 ^ 6 := by
  have h := inv_retention_le_two_mul (c₀ := 23) hγ (by norm_num)
  norm_num at h ⊢
  linarith

/-- **The compounded floor factor, in bits.** A per-level loss of at most `2^Lw` compounds to at
most `2^{p·levels·Lw}` after `levels` levels and `p` powers. -/
theorem inv_pow_le_two_pow {θ : ℝ} (hθ0 : 0 < θ) {Lw : ℕ} (hθ : 1 / θ ≤ 2 ^ Lw)
    (levels p : ℕ) : (1 / θ ^ levels) ^ p ≤ 2 ^ (p * (levels * Lw)) := by
  have hinv : (1 : ℝ) / θ ^ levels = (1 / θ) ^ levels := by rw [one_div, one_div, inv_pow]
  have h0 : (0 : ℝ) ≤ 1 / θ := le_of_lt (by positivity)
  have hstep : ((1 : ℝ) / θ) ^ levels ≤ 2 ^ (levels * Lw) := by
    calc ((1 : ℝ) / θ) ^ levels ≤ ((2 : ℝ) ^ Lw) ^ levels := pow_le_pow_left₀ h0 hθ levels
      _ = 2 ^ (levels * Lw) := by rw [← pow_mul, Nat.mul_comm]
  rw [hinv]
  calc (((1 : ℝ) / θ) ^ levels) ^ p ≤ ((2 : ℝ) ^ (levels * Lw)) ^ p :=
        pow_le_pow_left₀ (pow_nonneg h0 levels) hstep p
    _ = 2 ^ (p * (levels * Lw)) := by rw [← pow_mul, Nat.mul_comm]

/-! ### The minimal number of levels -/

/-- `⌈D/Lm⌉` levels do reach the budget: `D ≤ levels·Lm`. -/
theorem le_div_add_one_mul {D Lm : ℕ} (hLm : 0 < Lm) : D ≤ (D / Lm + 1) * Lm := by
  calc D = Lm * (D / Lm) + D % Lm := (Nat.div_add_mod D Lm).symm
    _ ≤ Lm * (D / Lm) + Lm := Nat.add_le_add_left (le_of_lt (Nat.mod_lt _ hLm)) _
    _ = (D / Lm + 1) * Lm := by ring

/-- …and they overshoot by less than one level: `levels·Lm ≤ D + Lm`. -/
theorem div_add_one_mul_le (D Lm : ℕ) : (D / Lm + 1) * Lm ≤ D + Lm := by
  calc (D / Lm + 1) * Lm = D / Lm * Lm + Lm := by ring
    _ ≤ D + Lm := Nat.add_le_add_right (Nat.div_mul_le_self D Lm) _

/-! ### The affordable direction of the trade-off -/

/-- **The converse of `levels_loss_tradeoff` at a constant per-level loss.**

`hmin` says the level count is the minimal one, `⌈D/Lm⌉`, for the `D = QQ - BB` bits of query-count
reduction the chain must achieve (`le_div_add_one_mul`, `div_add_one_mul_le`); `h` is exactly
`levels_loss_tradeoff`'s conclusion with that overshoot allowed for. The output is the
floor-fits-the-budget hypothesis `hfit`. -/
theorem constantLoss_fits {levels Lm Lw Bq D p : ℕ} (hLm : 0 < Lm)
    (hmin : levels * Lm ≤ D + Lm) (h : p * Lw * (D + Lm) ≤ Bq * Lm) :
    p * (levels * Lw) ≤ Bq := by
  have h1 : p * (levels * Lw) * Lm = p * Lw * (levels * Lm) := by ring
  have h2 : p * Lw * (levels * Lm) ≤ p * Lw * (D + Lm) := Nat.mul_le_mul_left _ hmin
  exact Nat.le_of_mul_le_mul_right (by rw [h1]; exact h2.trans h) hLm

/-- **The row itself, at a constant per-level loss.**

`hD` records the regime — the bits of reduction `D = QQ - BB` exceed the query budget `Bq = log₂ B`
by at most an absolute constant `e` — `hLm` is the **floor on the chain's per-level query-shrinking
exponent**, `m ≥ 2^{p·Lw + 1}`, and `hslack` says the budget is large compared with those
constants. -/
theorem constantLoss_row {D Bq Lm e p Lw : ℕ} (hD : D ≤ Bq + e)
    (hLm : p * Lw + 1 ≤ Lm) (hslack : p * Lw * (e + Lm) ≤ Bq) :
    p * Lw * (D + Lm) ≤ Bq * Lm := by
  have h1 : p * Lw * (D + Lm) ≤ p * Lw * (Bq + (e + Lm)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : p * Lw * (Bq + (e + Lm)) = p * Lw * Bq + p * Lw * (e + Lm) := by ring
  have h3 : p * Lw * Bq + p * Lw * (e + Lm) ≤ (p * Lw + 1) * Bq := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hslack _
  have h4 : (p * Lw + 1) * Bq ≤ Lm * Bq := Nat.mul_le_mul_right _ hLm
  calc p * Lw * (D + Lm) ≤ p * Lw * (Bq + (e + Lm)) := h1
    _ = p * Lw * Bq + p * Lw * (e + Lm) := h2
    _ ≤ (p * Lw + 1) * Bq := h3
    _ ≤ Lm * Bq := h4
    _ = Bq * Lm := Nat.mul_comm _ _

/-- **A constant per-level loss fits the query budget.** At a constant per-level loss `2^Lw`, the
compounded floor factor `(1/θ^levels)^p` — the whole price `chainFloor_eq` isolates — fits inside
the query budget `2^Bq`.

Contrast `polylog_loss_exceeds_budget`, which shows there is no such conclusion when `Lw` grows
with the level's own statement size. -/
theorem constantLoss_floor_le_budget {θ : ℝ} (hθ0 : 0 < θ) {Lw levels Lm D Bq p : ℕ}
    (hθ : 1 / θ ≤ 2 ^ Lw) (hLm : 0 < Lm) (hmin : levels * Lm ≤ D + Lm)
    (hrow : p * Lw * (D + Lm) ≤ Bq * Lm) :
    (1 / θ ^ levels) ^ p ≤ 2 ^ Bq :=
  (inv_pow_le_two_pow hθ0 hθ levels p).trans
    (pow_le_pow_right₀ (by norm_num) (constantLoss_fits hLm hmin hrow))

/-- **The row at the repetition-code presentation's constants**, `p = 4` and `Lw = 6`
(`repetitionLoss_le_two_pow_six`). The floor it imposes on the per-level query-shrinking exponent is
`m ≥ 2^25`; the sharper accounting that drops the crude `1/(1-γ) ≤ 2` gives `m > c₀^p = 23^4`. Both
are *constants*, and both are floors, so `2 ≤ m` is untouched. -/
theorem constantLoss_row_repetition {D Bq Lm e : ℕ} (hD : D ≤ Bq + e) (hLm : 25 ≤ Lm)
    (hslack : 24 * (e + Lm) ≤ Bq) : 4 * 6 * (D + Lm) ≤ Bq * Lm :=
  constantLoss_row (p := 4) (Lw := 6) hD (by omega) (by omega)

/-! ### The floor against the level-`0` cap

The level-`0` size hypothesis `n^{1/m} ≥ m^{c·m}/(γδ)^p` caps `m` at roughly `√(λ/μ)`, with
`λ = log₂log₂T` and `μ = log₂log₂log₂T`: at `m = √(λ/μ)` one has `log₂ m ≈ μ/2`, so
`m²·log₂ m ≈ λ/2`. The cap is therefore the inequality `m²·μ ≤ λ`, and since
`two_pow_pred_theorem26LogLogLog_le` makes `λ` exponential in `μ`, **every constant `m` clears it
for `μ` large enough**. That is what the next two lemmas say. -/

/-- `M²·μ + 1 ≤ 2^{μ-1}` once `μ` exceeds `2·log₂M + log₂μ` by a constant: a fixed `M` is
eventually below the cap, because the cap's right-hand side is exponential in `μ`. -/
theorem sq_mul_succ_le_two_pow {M μ a b : ℕ} (hM : M ≤ 2 ^ a) (hμ : μ ≤ 2 ^ b)
    (h : 2 * a + b + 2 ≤ μ) : M * M * μ + 1 ≤ 2 ^ (μ - 1) := by
  have h1 : M * M * μ ≤ 2 ^ a * 2 ^ a * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul hM hM) hμ
  have h2 : 2 ^ a * 2 ^ a * 2 ^ b = 2 ^ (2 * a + b) := by
    rw [← pow_add, ← pow_add]; ring_nf
  have h3 : 2 ^ (2 * a + b) ≤ 2 ^ (μ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (μ - 2) * 2 = 2 ^ (μ - 1) := by rw [← pow_succ]; congr 1; omega
  have h5 : 1 ≤ 2 ^ (μ - 2) := Nat.one_le_two_pow
  omega

/-- The same with the auxiliary exponent for `μ` chosen canonically. -/
theorem sq_mul_succ_le_two_pow_of_log {M μ a : ℕ} (hM : M ≤ 2 ^ a)
    (h : 2 * a + Nat.log 2 μ + 3 ≤ μ) : M * M * μ + 1 ≤ 2 ^ (μ - 1) :=
  sq_mul_succ_le_two_pow hM (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) μ)) (by omega)

/-- **The concrete crossover for the repetition-code presentation.** At `M = 2^25` — the floor
`constantLoss_row_repetition` imposes on `m` — the cap `M²·μ ≤ λ` is cleared as soon as
`μ = log₂log₂log₂T ≥ 59`, far below the `μ ≳ 730` that `constantLoss_row_repetition`'s own `hslack`
already demands. So the binding constraint is the budget, not the cap. -/
theorem sq_mul_succ_le_two_pow_repetition {μ : ℕ} (hμ : 59 ≤ μ) (hlog : Nat.log 2 μ ≤ μ - 56) :
    2 ^ 25 * 2 ^ 25 * μ + 1 ≤ 2 ^ (μ - 1) :=
  sq_mul_succ_le_two_pow_of_log (le_refl (2 ^ 25)) (by omega)

/-- **The cap, at Theorem 2.6's own quantities.** `two_pow_pred_theorem26LogLogLog_le` says
`2^{μ-1} ≤ λ + 1`, so the previous lemma turns into the level-`0` cap `M²·μ ≤ λ` for any constant
`M` once `μ = log₂log₂log₂T` is large enough. This is the formal version of "the floor
`m ≥ 2^25` is compatible with `m ≲ √(λ/μ)`". -/
theorem theorem26_cap_admits_const (T : ℕ → ℕ) (n M a : ℕ) (hM : M ≤ 2 ^ a)
    (h : 2 * a + Nat.log 2 (theorem26LogLogLog T n) + 3 ≤ theorem26LogLogLog T n) :
    M * M * theorem26LogLogLog T n ≤ theorem25LogLog T n := by
  have h1 := two_pow_pred_theorem26LogLogLog_le T n
  have h2 := sq_mul_succ_le_two_pow_of_log hM h
  omega

/-- The concrete instance at the floor `m = 2^25`: the cap is cleared from
`log₂log₂log₂T ≥ 59` on. -/
theorem theorem26_cap_admits_pow_two_25 (T : ℕ → ℕ) (n : ℕ)
    (hμ : 59 ≤ theorem26LogLogLog T n)
    (hlog : Nat.log 2 (theorem26LogLogLog T n) ≤ theorem26LogLogLog T n - 56) :
    2 ^ 25 * 2 ^ 25 * theorem26LogLogLog T n ≤ theorem25LogLog T n :=
  theorem26_cap_admits_const T n (2 ^ 25) 25 le_rfl (by omega)

/-! ## The decision-complexity budget's loss factor -/

/-- The decision-complexity budget is `K` times the loss factor `c·(log₂(K+1)+1)⁴`. -/
theorem decisionBudget_eq_loss_mul (c K : ℕ) :
    decisionBudget c K = (c * logFactor K ^ 4) * K := by
  rw [decisionBudget]; ring

/-- The loss factor of `decisionBudget` costs at least `4·log₂log₂K` bits, the instance of
`polylog_loss_exceeds_budget` corresponding to the concrete decision exponent. -/
theorem four_mul_log_logFactor_le (c K : ℕ) (hc : 1 ≤ c) :
    4 * Nat.log 2 (logFactor K) ≤ Nat.log 2 (c * logFactor K ^ 4) := by
  have hf : 0 < logFactor K := logFactor_pos K
  have hpow : 2 ^ (4 * Nat.log 2 (logFactor K)) ≤ logFactor K ^ 4 := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.ne_of_gt hf)) 4
  refine Nat.le_log_of_pow_le (by norm_num) (hpow.trans ?_)
  exact Nat.le_mul_of_pos_left _ hc

/-! ## The query clause, across the crossover

`PCP.BGHSV05.crossoverBranch_query_le` reads the crossover's case split at the crude
`q ≤ q^m < cap`, which throws away exactly what Theorem 3.1's query clause is *for*: the cap is
stated in the `m`-th power precisely because the level's query count is the `m`-th **root** of the
level's instance size.  This section extracts that root, runs it down the chain, and compares the
result with Theorem 2.6's query budget `cq/ε`.

The outcome is the trade-off `queryBudget_sq_ge`: writing `Lm = log₂ m` for the per-level
query-shrinking exponent, `Lw = log₂(1/θ)` for the per-level proximity loss and `Bq = log₂ B` for
the query budget, a chain that reduces `log₂log₂ q₀ = D` bits of query complexity must satisfy

`Lw · D ≤ Bq²`.

Both hypotheses are forced by the *same* per-level datum: `Lm ≤ Bq` because the level's query count
carries Theorem 3.1's polynomial factor `(m + log₂ N + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^c ≥ m^c`, and
`Lw·levels ≤ Bq` because the same factor carries `⌈1/δ⌉^c` at the level's own proximity
`δ = θ^{levels}·ρ₀/c₀`.  Raising `m` buys reduction but costs `Lm`; lowering it costs levels, hence
`Lw·levels`.  The two meet at `Bq ≈ √(Lw·D)`.
-/

/-- **The `m`-th root of `K`, rounded up to a power of two**: `2^{⌈log₂K⌉/m + 1}`. -/
def queryRootPow (M K : ℕ) : ℕ := 2 ^ (Nat.clog 2 K / M + 1)

/-- The defining property: `queryRootPow M K` is an `M`-th root of `K` from above. -/
theorem le_queryRootPow_pow {M : ℕ} (hM : 0 < M) (K : ℕ) : K ≤ queryRootPow M K ^ M := by
  calc K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by norm_num) K
    _ ≤ 2 ^ ((Nat.clog 2 K / M + 1) * M) :=
        Nat.pow_le_pow_right (by norm_num) (le_div_add_one_mul hM)
    _ = queryRootPow M K ^ M := by rw [queryRootPow, ← pow_mul]

/-- `queryRootPow` is at least `2`, and in particular positive. -/
theorem two_le_queryRootPow (M K : ℕ) : 2 ≤ queryRootPow M K := by
  have : (2 : ℕ) ^ 1 ≤ 2 ^ (Nat.clog 2 K / M + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 _)
  simpa [queryRootPow] using this

/-- `queryRootPow M` is monotone in the radicand. -/
theorem queryRootPow_mono (M : ℕ) {K K' : ℕ} (h : K ≤ K') :
    queryRootPow M K ≤ queryRootPow M K' :=
  Nat.pow_le_pow_right (by norm_num)
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.clog_mono_right 2 h)) 1)

/-- The `⌈log₂⌉` of the root is exactly the exponent it was built from. -/
theorem clog_queryRootPow (M K : ℕ) :
    Nat.clog 2 (queryRootPow M K) = Nat.clog 2 K / M + 1 :=
  Nat.clog_pow 2 _ (by norm_num)

/-- **One chain level's query count, at the `m`-th root of its cap.**

`mainConstructLevelQueryCap` is `Cst^m·(2^m·(5·(3N+19)))`; its `m`-th root is
`2·Cst·(5·(3N+19))^{1/m}`, which is Theorem 3.1's displayed `n^{1/m}·poly(m, log n, 1/γ, 1/δ)`. -/
def mainConstructLevelQueryRoot (c c₀ cIn M bound : ℕ) (γ δ₂ : ℝ) : ℕ :=
  2 * PCP.BGHSV04.generalMainConstructFixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ
      (δ₂ / (c₀ : ℝ)) *
    queryRootPow M (5 * (3 * (c₀ * decisionBudget cIn bound) + 19))

/-- The root really is an `m`-th root of the cap. -/
theorem mainConstructLevelQueryCap_le_pow {M : ℕ} (hM : 0 < M) (c c₀ cIn bound : ℕ) (γ δ₂ : ℝ) :
    mainConstructLevelQueryCap c c₀ cIn M bound γ δ₂ ≤
      mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂ ^ M := by
  have hX := le_queryRootPow_pow hM (5 * (3 * (c₀ * decisionBudget cIn bound) + 19))
  calc mainConstructLevelQueryCap c c₀ cIn M bound γ δ₂
      ≤ PCP.BGHSV04.generalMainConstructFixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ
            (δ₂ / (c₀ : ℝ)) ^ M *
          (2 ^ M * queryRootPow M (5 * (3 * (c₀ * decisionBudget cIn bound) + 19)) ^ M) := by
        rw [mainConstructLevelQueryCap]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
    _ = mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂ ^ M := by
        rw [mainConstructLevelQueryRoot]; ring

/-- **Theorem 3.1's query clause, with the `m`-th root taken.**

The sharp reading of `q^m < cap`, replacing `PCP.BGHSV05.le_of_pow_lt_queryCap`'s `q ≤ q^m < cap`. -/
theorem lt_mainConstructLevelQueryRoot_of_pow_lt {c c₀ cIn M bound q : ℕ} {γ δ₂ : ℝ} (hM : 0 < M)
    (h : q ^ M < mainConstructLevelQueryCap c c₀ cIn M bound γ δ₂) :
    q < mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂ := by
  rcases lt_or_ge q (mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂) with hlt | hge
  · exact hlt
  · exfalso
    have hpow : mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂ ^ M ≤ q ^ M :=
      Nat.pow_le_pow_left hge M
    have := mainConstructLevelQueryCap_le_pow hM c c₀ cIn bound γ δ₂
    omega

/-- **The crossover's case split, read at the `m`-th root.**

The sharpening of `PCP.BGHSV05.crossoverBranch_query_le`: at a Main Construct level the query count
is below the `m`-th root of the level's cap, and at a read-everything level it equals the statement
size `bound`. -/
theorem crossoverBranch_query_root_le {c c₀ cIn M : ℕ} {γ ρ₀ : ℝ} {ℓIn rIn d : ℕ → ℕ → ℕ}
    (hM : 0 < M)
    (hbranch : ∀ i bound : ℕ,
      (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn M i bound γ ρ₀ ∧
          d i bound ^ M < mainConstructLevelQueryCap c c₀ cIn M bound γ
            (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
        (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0)) (i bound : ℕ) :
    d i bound ≤ max bound (mainConstructLevelQueryRoot c c₀ cIn M bound γ
      (mainConstructRetention c₀ γ ^ i * ρ₀)) := by
  rcases hbranch i bound with ⟨_, _, hq⟩ | ⟨_, hd, _⟩
  · exact le_max_of_le_right (lt_mainConstructLevelQueryRoot_of_pow_lt hM hq).le
  · exact le_max_of_le_left (le_of_eq hd)

/-! ### Running the root down the chain -/

/-- The decision budget is monotone in the statement size. -/
theorem decisionBudget_mono (c : ℕ) {K K' : ℕ} (h : K ≤ K') :
    decisionBudget c K ≤ decisionBudget c K' := by
  rw [decisionBudget, decisionBudget]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.pow_le_pow_left (logFactor_mono h) 4)

/-- Theorem 3.1's polynomial factor is monotone in the instance size (through its `log₂ n`). -/
theorem fixedQueryConstant_mono_size (c M : ℕ) (γ δ : ℝ) {n n' : ℕ} (h : n ≤ n') :
    PCP.BGHSV04.generalMainConstructFixedQueryConstant c M n γ δ ≤
      PCP.BGHSV04.generalMainConstructFixedQueryConstant c M n' γ δ := by
  rw [PCP.BGHSV04.generalMainConstructFixedQueryConstant, PCP.BGHSV04.generalMainConstructFixedQueryConstant]
  refine Nat.pow_le_pow_left ?_ c
  simp only [PCP.BGHSV04.generalMainConstructQueryBase]
  have := Nat.log_mono_right (b := 2) h
  omega

/-- The level's root cap is monotone in the statement size, which is what lets a numeric majorant
be pushed down the chain. -/
theorem mainConstructLevelQueryRoot_mono (c c₀ cIn M : ℕ) (γ δ₂ : ℝ) {b b' : ℕ} (h : b ≤ b') :
    mainConstructLevelQueryRoot c c₀ cIn M b γ δ₂ ≤
      mainConstructLevelQueryRoot c c₀ cIn M b' γ δ₂ := by
  have hN : c₀ * decisionBudget cIn b ≤ c₀ * decisionBudget cIn b' :=
    Nat.mul_le_mul_left _ (decisionBudget_mono cIn h)
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (fixedQueryConstant_mono_size c M γ _ hN)) ?_
  exact queryRootPow_mono M (by omega)

/-- **The chain's query count against a numeric majorant.**

The query analogue of `PCP.BGHSV05.chainRand_le_of_rIn_le`: with a level-and-size majorant `R` for
the ingredient — which `crossoverBranch_query_root_le` supplies, at
`R i x = max x (mainConstructLevelQueryRoot … x …)` — any numeric sequence `Q` that starts above
`q₀` and absorbs one application of `R` per level majorizes the whole chain.  This is the reduction
Theorem 2.6's query clause needs: what is left is to *exhibit* such a `Q` from `q₀` and `levels`,
both of which are data of the base verifier. -/
theorem chainQuery_le_of_majorant {d R : ℕ → ℕ → ℕ} {q₀ : ℕ} {Q : ℕ → ℕ} {levels : ℕ}
    (hd : ∀ i x : ℕ, d i x ≤ max x (R i x))
    (hR : ∀ i x y : ℕ, x ≤ y → R i x ≤ R i y)
    (hQ0 : q₀ ≤ Q 0)
    (hstep : ∀ i, i < levels → max (Q i) (R i (Q i)) ≤ Q (i + 1)) :
    ∀ j, j ≤ levels → chainQuery d q₀ j ≤ Q j := by
  intro j
  induction j with
  | zero => intro _; simpa using hQ0
  | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      rw [chainQuery_succ]
      calc d j (chainQuery d q₀ j) ≤ max (chainQuery d q₀ j) (R j (chainQuery d q₀ j)) := hd _ _
        _ ≤ max (Q j) (R j (Q j)) := max_le_max hprev (hR j _ _ hprev)
        _ ≤ Q (j + 1) := hstep j (by omega)

/-! ### What one level of the chain costs in queries

The two lower bounds below are the whole content of the query accounting.  Theorem 3.1's polynomial
factor is `(m + log₂ N + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^c`, so the level's query count carries **both** the
root exponent `m` and the reciprocal of the level's own proximity parameter, each to the power `c`.
Across the chain the first is the price of shrinking fast and the second is the price of shrinking
often, and `queryBudget_sq_ge` below is where they meet. -/

/-- The polynomial factor carries `m^c`. -/
theorem pow_le_fixedQueryConstant (c M n : ℕ) (γ δ : ℝ) :
    M ^ c ≤ PCP.BGHSV04.generalMainConstructFixedQueryConstant c M n γ δ := by
  rw [PCP.BGHSV04.generalMainConstructFixedQueryConstant]
  refine Nat.pow_le_pow_left ?_ c
  simp only [PCP.BGHSV04.generalMainConstructQueryBase]
  omega

/-- The polynomial factor carries `⌈1/δ⌉^c`. -/
theorem pow_ceil_le_fixedQueryConstant (c M n : ℕ) (γ δ : ℝ) :
    ⌈1 / δ⌉₊ ^ c ≤ PCP.BGHSV04.generalMainConstructFixedQueryConstant c M n γ δ := by
  rw [PCP.BGHSV04.generalMainConstructFixedQueryConstant]
  refine Nat.pow_le_pow_left ?_ c
  simp only [PCP.BGHSV04.generalMainConstructQueryBase]
  omega

/-- The polynomial factor is positive. -/
theorem fixedQueryConstant_pos (c M n : ℕ) (γ δ : ℝ) :
    0 < PCP.BGHSV04.generalMainConstructFixedQueryConstant c M n γ δ := by
  rw [PCP.BGHSV04.generalMainConstructFixedQueryConstant]
  exact Nat.pow_pos (by simp only [PCP.BGHSV04.generalMainConstructQueryBase]; omega)

/-- **A level's query count costs `m^c`.** -/
theorem pow_le_mainConstructLevelQueryRoot (c c₀ cIn M bound : ℕ) (γ δ₂ : ℝ) :
    M ^ c ≤ mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂ := by
  have h1 := pow_le_fixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ (δ₂ / (c₀ : ℝ))
  have h2 := two_le_queryRootPow M (5 * (3 * (c₀ * decisionBudget cIn bound) + 19))
  rw [mainConstructLevelQueryRoot]
  calc M ^ c ≤ PCP.BGHSV04.generalMainConstructFixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ
        (δ₂ / (c₀ : ℝ)) := h1
    _ ≤ 2 * PCP.BGHSV04.generalMainConstructFixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ
        (δ₂ / (c₀ : ℝ)) * queryRootPow M (5 * (3 * (c₀ * decisionBudget cIn bound) + 19)) := by
        nlinarith [Nat.zero_le (PCP.BGHSV04.generalMainConstructFixedQueryConstant c M
          (c₀ * decisionBudget cIn bound) γ (δ₂ / (c₀ : ℝ)))]

/-- **A level's query count costs `⌈c₀/δ₂⌉^c`**, the reciprocal of the level's own (diluted)
proximity parameter.  Since the chain's proximity decays geometrically — `δ₂ = θ^i·ρ₀` — this is
the summand that grows with the *number* of levels. -/
theorem pow_ceil_le_mainConstructLevelQueryRoot (c c₀ cIn M bound : ℕ) (γ δ₂ : ℝ) :
    ⌈1 / (δ₂ / (c₀ : ℝ))⌉₊ ^ c ≤ mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂ := by
  have h1 := pow_ceil_le_fixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ (δ₂ / (c₀ : ℝ))
  have h2 := two_le_queryRootPow M (5 * (3 * (c₀ * decisionBudget cIn bound) + 19))
  rw [mainConstructLevelQueryRoot]
  calc ⌈1 / (δ₂ / (c₀ : ℝ))⌉₊ ^ c
      ≤ PCP.BGHSV04.generalMainConstructFixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ
        (δ₂ / (c₀ : ℝ)) := h1
    _ ≤ 2 * PCP.BGHSV04.generalMainConstructFixedQueryConstant c M (c₀ * decisionBudget cIn bound) γ
        (δ₂ / (c₀ : ℝ)) * queryRootPow M (5 * (3 * (c₀ * decisionBudget cIn bound) + 19)) := by
        nlinarith [Nat.zero_le (PCP.BGHSV04.generalMainConstructFixedQueryConstant c M
          (c₀ * decisionBudget cIn bound) γ (δ₂ / (c₀ : ℝ)))]

/-! ### How fast the chain can shrink

Theorem 3.1's cap is an `m`-th root of the *instance* size `5·(3N+19)`, and `N` is at least the
statement size, so one level divides `⌈log₂⌉` by at most `m`.  That is the shrinking rate, and it
is the second half of the trade-off: reaching a query budget `B` from a base query count `q₀`
forces `m^{levels} ≳ log₂q₀ / log₂B`. -/

/-- `⌈log₂(a·b)⌉ ≤ ⌈log₂a⌉ + ⌈log₂b⌉`. -/
theorem clog_mul_le_add (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)

/-- `⌈log₂(aⁿ)⌉ ≤ n·⌈log₂a⌉`. -/
theorem clog_pow_le (a : ℕ) : ∀ n : ℕ, Nat.clog 2 (a ^ n) ≤ n * Nat.clog 2 a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have := clog_mul_le_add (a ^ n) a
      have hpow : a ^ (n + 1) = a ^ n * a := by ring
      rw [hpow]
      calc Nat.clog 2 (a ^ n * a) ≤ Nat.clog 2 (a ^ n) + Nat.clog 2 a := this
        _ ≤ n * Nat.clog 2 a + Nat.clog 2 a := Nat.add_le_add_right ih _
        _ = (n + 1) * Nat.clog 2 a := by ring

/-- The level's presented instance dominates its statement size. -/
theorem le_levelRadicand {c₀ cIn : ℕ} (hc₀ : 0 < c₀) (hcIn : 0 < cIn) (bound : ℕ) :
    bound ≤ 5 * (3 * (c₀ * decisionBudget cIn bound) + 19) := by
  have h1 : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcIn
  have h2 : decisionBudget cIn bound ≤ c₀ * decisionBudget cIn bound :=
    Nat.le_mul_of_pos_left _ hc₀
  omega

/-- **One chain level divides `⌈log₂⌉` by at most `m`.**

The rate side of the accounting: Theorem 3.1's query clause is an `m`-th root of the level's
*instance* size, which is at least the statement size, so the level's query count is at least the
`m`-th root of the statement size. -/
theorem clog_div_le_clog_mainConstructLevelQueryRoot {c c₀ cIn M bound : ℕ} (hc₀ : 0 < c₀)
    (hcIn : 0 < cIn) (γ δ₂ : ℝ) :
    Nat.clog 2 bound / M ≤ Nat.clog 2 (mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂) := by
  set N := c₀ * decisionBudget cIn bound with hN
  set X := 5 * (3 * N + 19) with hX
  have hbX : Nat.clog 2 bound ≤ Nat.clog 2 X :=
    Nat.clog_mono_right 2 (le_levelRadicand hc₀ hcIn bound)
  have hCst : 0 < PCP.BGHSV04.generalMainConstructFixedQueryConstant c M N γ (δ₂ / (c₀ : ℝ)) :=
    fixedQueryConstant_pos c M N γ (δ₂ / (c₀ : ℝ))
  have hroot : queryRootPow M X ≤ mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂ := by
    rw [mainConstructLevelQueryRoot, ← hN, ← hX]
    exact Nat.le_mul_of_pos_left _ (by omega)
  calc Nat.clog 2 bound / M ≤ Nat.clog 2 X / M := Nat.div_le_div_right hbX
    _ ≤ Nat.clog 2 (queryRootPow M X) := by rw [clog_queryRootPow]; omega
    _ ≤ Nat.clog 2 (mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂) :=
        Nat.clog_mono_right 2 hroot

/-- **`levels` levels divide `⌈log₂⌉` by at most `m^{levels}`.**

The iterated rate bound: any numeric majorant of the chain that starts above `q₀` and shrinks one
level at a time stays above `⌈log₂q₀⌉ / m^{levels}`. -/
theorem clog_div_pow_le_of_majorant {Q : ℕ → ℕ} {M q₀ levels : ℕ} (hQ0 : q₀ ≤ Q 0)
    (hstep : ∀ i, i < levels → Nat.clog 2 (Q i) / M ≤ Nat.clog 2 (Q (i + 1))) :
    ∀ j, j ≤ levels → Nat.clog 2 q₀ / M ^ j ≤ Nat.clog 2 (Q j) := by
  intro j
  induction j with
  | zero => intro _; simpa using Nat.clog_mono_right 2 hQ0
  | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hsplit : Nat.clog 2 q₀ / M ^ (j + 1) = Nat.clog 2 q₀ / M ^ j / M := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      rw [hsplit]
      exact le_trans (Nat.div_le_div_right hprev) (hstep j (by omega))

/-! ### The trade-off itself

Both sides of the accounting are now stated against the same per-level datum, and they pull in
opposite directions:

* raising `m` shrinks the chain faster (`clog_div_pow_le_of_majorant`) but costs `m^c` queries at
  every level (`pow_le_mainConstructLevelQueryRoot`);
* lowering `m` needs more levels, and the level's proximity parameter `θ^i·ρ₀` decays
  geometrically, so the last level costs `⌈c₀/(θ^{levels}ρ₀)⌉^c ≥ (1/θ)^{c·levels}` queries
  (`pow_ceil_le_mainConstructLevelQueryRoot`).

`queryBudget_sq_ge` multiplies the two: the query budget in bits must be at least the *geometric
mean* of the per-level proximity loss and the number of bits of query complexity to be removed. -/

/-- **The query clause's own trade-off.**

`hred` is the shrinking requirement — `D` bits of `log₂log₂` query complexity must be removed, at
`Lm = log₂ m` bits per level — and `hcost`, `hloss` are the two costs the *same* level charges,
each bounded by the query budget `Bq = log₂ B` because the chain's endpoint must fit inside it.
The conclusion is that the budget must be at least `√(Lw·D)`.

Contrast `levels_loss_tradeoff`, which is the corresponding statement for the *floor*
`1/(γδ)^p`: there the level count enters only through the floor, and raising `m` buys the loss off
outright (`constantLoss_row`). Here raising `m` is itself charged, so no choice of `m` escapes:
`Lw·D ≤ Bq²` is a constraint on `Bq` alone. -/
theorem queryBudget_sq_ge {Lm Lw levels Bq D : ℕ}
    (hred : D ≤ levels * Lm) (hcost : Lm ≤ Bq) (hloss : Lw * levels ≤ Bq) :
    Lw * D ≤ Bq * Bq := by
  calc Lw * D ≤ Lw * (levels * Lm) := Nat.mul_le_mul_left _ hred
    _ = (Lw * levels) * Lm := by ring
    _ ≤ Bq * Bq := Nat.mul_le_mul hloss hcost

/-- **A bounded query budget bounds the base query complexity.**

The contrapositive reading of `queryBudget_sq_ge`, and the form in which it bears on Theorem 2.6:
`Theorem26EpsilonAdmissible` allows `ε` to be a **constant** (it only requires `ε < 1` and
`ε ≥ theorem26EpsilonLowerBound`), and at a constant `ε` the query budget `cq/ε` is a constant, so
`Bq` is a constant. Then `D = ⌈log₂log₂q₀⌉` is bounded by that constant squared — i.e. the chain
can only start from a query count `q₀` bounded by a *fixed tower*, whereas §6.2's Basic-Verifier
starts at `q₀ = polylog T`, for which `D = Θ(log₂log₂log₂T) → ∞`. -/
theorem clog_clog_le_of_queryBudget {Lm Lw levels Bq D : ℕ} (hLw : 1 ≤ Lw)
    (hred : D ≤ levels * Lm) (hcost : Lm ≤ Bq) (hloss : Lw * levels ≤ Bq) :
    D ≤ Bq * Bq := by
  have h := queryBudget_sq_ge hred hcost hloss
  nlinarith

/-! ### The two costs at the chain's own proximity parameters -/

/-- **The level's proximity cost, in bits.**

At level `i` the chain hands the ingredient the proximity parameter `θ^i·ρ₀`, which the Circuit-Value
presentation dilutes to `θ^i·ρ₀/c₀`; its reciprocal is at least `(1/θ)^i`, so a per-level loss of
`2^{Lw}` costs `Lw·i` bits inside Theorem 3.1's polynomial factor. -/
theorem pow_two_le_ceil_levelProximity {c₀ Lw i : ℕ} {θ ρ₀ : ℝ} (hθ0 : 0 < θ)
    (hLw : (2 : ℝ) ^ Lw ≤ 1 / θ) (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ (c₀ : ℝ)) :
    2 ^ (Lw * i) ≤ ⌈1 / ((θ ^ i * ρ₀) / (c₀ : ℝ))⌉₊ := by
  have hθi : (0 : ℝ) < θ ^ i := pow_pos hθ0 i
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := lt_of_lt_of_le hρ₀ hρc
  have hstep : ((2 : ℝ) ^ Lw) ^ i ≤ (1 / θ) ^ i := pow_le_pow_left₀ (by positivity) hLw i
  have hinv : ((1 : ℝ) / θ) ^ i = 1 / θ ^ i := by rw [div_pow, one_pow]
  have hsmall : (θ ^ i * ρ₀) / (c₀ : ℝ) ≤ θ ^ i := by
    rw [div_le_iff₀ hc₀R]
    nlinarith
  have hpos : (0 : ℝ) < (θ ^ i * ρ₀) / (c₀ : ℝ) := by positivity
  have hmono : (1 : ℝ) / θ ^ i ≤ 1 / ((θ ^ i * ρ₀) / (c₀ : ℝ)) := by
    exact one_div_le_one_div_of_le hpos hsmall
  have hcast : (((2 : ℕ) ^ (Lw * i) : ℕ) : ℝ) = ((2 : ℝ) ^ Lw) ^ i := by
    push_cast [pow_mul]
    ring
  have hfinal : (((2 : ℕ) ^ (Lw * i) : ℕ) : ℝ) ≤ 1 / ((θ ^ i * ρ₀) / (c₀ : ℝ)) := by
    rw [hcast]
    calc ((2 : ℝ) ^ Lw) ^ i ≤ (1 / θ) ^ i := hstep
      _ = 1 / θ ^ i := hinv
      _ ≤ 1 / ((θ ^ i * ρ₀) / (c₀ : ℝ)) := hmono
  exact_mod_cast hfinal.trans (Nat.le_ceil _)

/-- **The level's proximity cost, charged to its query count.**

`pow_ceil_le_mainConstructLevelQueryRoot` at the chain's own level-`i` proximity parameter: the
level's query count is at least `2^{Lw·i·c}`. -/
theorem pow_two_le_mainConstructLevelQueryRoot {c c₀ cIn M bound Lw i : ℕ} {γ θ ρ₀ : ℝ}
    (hθ0 : 0 < θ) (hLw : (2 : ℝ) ^ Lw ≤ 1 / θ) (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ (c₀ : ℝ)) :
    2 ^ (Lw * i * c) ≤ mainConstructLevelQueryRoot c c₀ cIn M bound γ (θ ^ i * ρ₀) := by
  have hceil := pow_two_le_ceil_levelProximity (c₀ := c₀) (Lw := Lw) (i := i) hθ0 hLw hρ₀ hρc
  calc (2 : ℕ) ^ (Lw * i * c) = (2 ^ (Lw * i)) ^ c := by rw [← pow_mul]
    _ ≤ ⌈1 / ((θ ^ i * ρ₀) / (c₀ : ℝ))⌉₊ ^ c := Nat.pow_le_pow_left hceil c
    _ ≤ mainConstructLevelQueryRoot c c₀ cIn M bound γ (θ ^ i * ρ₀) :=
        pow_ceil_le_mainConstructLevelQueryRoot c c₀ cIn M bound γ (θ ^ i * ρ₀)

/-! ### The clause, assembled

`chainQuery_le_of_majorant` reduces Theorem 2.6's query clause to exhibiting a numeric majorant `Q`
for the chain; `queryBudget_sq_ge_of_chain` then reads off what any such majorant must satisfy.  The
remaining quantities are the base verifier's query count `q₀` and one free choice, the root
exponent `m`, and the theorem says the two cannot both be accommodated unless the query budget is
at least `√(log₂(1/θ)·log₂log₂q₀)` bits. -/

/-- **What any numeric majorant of the chain must satisfy.**

`hstep` is the majorant hypothesis of `chainQuery_le_of_majorant` at the crossover's own root cap
and `hB` says the majorant ends inside the query budget `B`.  The conclusion is `queryBudget_sq_ge`
at the chain's own quantities: with `Bq = ⌈log₂B⌉` and `Lw = log₂(1/θ)`,

`Lw · ⌈log₂⌈log₂q₀⌉⌉ ≤ (Lw + Bq)·Bq + Lw·⌈log₂(Bq+1)⌉`.

Its three inputs all come from the *same* per-level datum, Theorem 3.1's query cap:

* `m ≤ B`, because the polynomial factor carries `m^c` (`pow_le_mainConstructLevelQueryRoot`);
* `2^{Lw·(levels-1)} ≤ B`, because it carries `⌈1/δ⌉^c` at the level's own proximity
  `θ^{levels-1}·ρ₀` (`pow_two_le_mainConstructLevelQueryRoot`);
* `⌈log₂q₀⌉ ≤ m^{levels}·(Bq+1)`, because the cap is an `m`-th root of an instance at least as
  large as the statement (`clog_div_pow_le_of_majorant`).

**Consequence.** `Theorem26EpsilonAdmissible` allows `ε` to be a constant — it asks only for
`0 < ε < 1` and `ε ≥ theorem26EpsilonLowerBound` — and at a constant `ε` the query budget `cq/ε` is
a constant, so `Bq` is a constant and the left-hand side is bounded.  But §6.2's Basic-Verifier
starts the chain at `q₀ = polylog T`, for which `⌈log₂⌈log₂q₀⌉⌉ = Θ(log₂log₂log₂T) → ∞` while `Lw`
is the fixed `log₂(c₀/κ(1-γ)) ≥ 1`.  So this chain — Main Construct levels above the crossover, the
read-everything verifier below it — cannot meet the query clause across the whole admissible range
of `ε`; it meets it exactly when `log₂(1/ε) ≳ √(Lw·log₂log₂log₂T)`, which at the *smallest*
admissible `ε` (where `log₂(1/ε) ≈ log₂log₂log₂T`) holds for all large `T`. -/
theorem queryBudget_sq_ge_of_chain {c c₀ cIn M levels q₀ B Lw : ℕ} {γ θ ρ₀ : ℝ}
    (hc : 1 ≤ c) (hc₀ : 0 < c₀) (hcIn : 0 < cIn) (hM : 0 < M) (hlev : 1 ≤ levels)
    (hθ0 : 0 < θ) (hLw : (2 : ℝ) ^ Lw ≤ 1 / θ) (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ (c₀ : ℝ))
    {Q : ℕ → ℕ} (hQ0 : q₀ ≤ Q 0)
    (hstep : ∀ i, i < levels →
      max (Q i) (mainConstructLevelQueryRoot c c₀ cIn M (Q i) γ (θ ^ i * ρ₀)) ≤ Q (i + 1))
    (hB : Q levels ≤ B) :
    Lw * Nat.clog 2 (Nat.clog 2 q₀) ≤
      (Lw + Nat.clog 2 B) * Nat.clog 2 B + Lw * Nat.clog 2 (Nat.clog 2 B + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, levels = k + 1 := ⟨levels - 1, by omega⟩
  have hlastB : mainConstructLevelQueryRoot c c₀ cIn M (Q k) γ (θ ^ k * ρ₀) ≤ B :=
    le_trans (le_trans (le_max_right _ _) (hstep k (by omega))) hB
  -- (a) the polynomial factor's `m^c`
  have hcost : Nat.clog 2 M ≤ Nat.clog 2 B :=
    Nat.clog_mono_right 2
      (le_trans (Nat.le_self_pow (by omega) M)
        (le_trans (pow_le_mainConstructLevelQueryRoot c c₀ cIn M (Q k) γ (θ ^ k * ρ₀)) hlastB))
  -- (b) the polynomial factor's `⌈1/δ⌉^c` at the level's own proximity
  have hloss : Lw * k ≤ Nat.clog 2 B := by
    have hlossB : (2 : ℕ) ^ (Lw * k * c) ≤ B :=
      le_trans (pow_two_le_mainConstructLevelQueryRoot (c := c) (c₀ := c₀) (cIn := cIn) (M := M)
        (bound := Q k) (Lw := Lw) (i := k) (γ := γ) hθ0 hLw hρ₀ hρc) hlastB
    have h1 : Lw * k * c ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num) hlossB
    have h2 : Nat.log 2 B ≤ Nat.clog 2 B := Nat.log_le_clog 2 B
    have h3 : Lw * k ≤ Lw * k * c := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- (c) the shrinking rate
  have hrate : ∀ i, i < k + 1 → Nat.clog 2 (Q i) / M ≤ Nat.clog 2 (Q (i + 1)) := by
    intro i hi
    exact le_trans (clog_div_le_clog_mainConstructLevelQueryRoot hc₀ hcIn γ (θ ^ i * ρ₀))
      (Nat.clog_mono_right 2 (le_trans (le_max_right _ _) (hstep i hi)))
  have hdiv : Nat.clog 2 q₀ / M ^ (k + 1) ≤ Nat.clog 2 B :=
    le_trans (clog_div_pow_le_of_majorant hQ0 hrate (k + 1) le_rfl) (Nat.clog_mono_right 2 hB)
  have hlt : Nat.clog 2 q₀ < (Nat.clog 2 B + 1) * M ^ (k + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hM)).mp (by omega)
  have hred : Nat.clog 2 (Nat.clog 2 q₀) ≤ Nat.clog 2 (Nat.clog 2 B + 1) + (k + 1) * Nat.clog 2 M := by
    have h1 := Nat.clog_mono_right 2 (le_of_lt hlt)
    have h2 := clog_mul_le_add (Nat.clog 2 B + 1) (M ^ (k + 1))
    have h3 := clog_pow_le M (k + 1)
    omega
  -- the trade-off
  calc Lw * Nat.clog 2 (Nat.clog 2 q₀)
      ≤ Lw * (Nat.clog 2 (Nat.clog 2 B + 1) + (k + 1) * Nat.clog 2 M) :=
        Nat.mul_le_mul_left _ hred
    _ = (Lw * k + Lw) * Nat.clog 2 M + Lw * Nat.clog 2 (Nat.clog 2 B + 1) := by ring
    _ ≤ (Nat.clog 2 B + Lw) * Nat.clog 2 B + Lw * Nat.clog 2 (Nat.clog 2 B + 1) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hcost) _
    _ = (Lw + Nat.clog 2 B) * Nat.clog 2 B + Lw * Nat.clog 2 (Nat.clog 2 B + 1) := by ring

/-! ### Why a *constant* `ε` is the binding case

`Theorem26EpsilonAdmissible` bounds `ε` from below by `theorem26EpsilonLowerBound = μ/(2λ)` and from
above by `1`.  The lemmas here record that the *upper* end of that range is populated: the constant
function `ε = 1/2` is admissible for every `T` that is eventually positive.  There the query budget
`cq/ε` is the constant `2·cq`, so `queryBudget_sq_ge_of_chain`'s right-hand side is a constant while
its left-hand side is `Lw·⌈log₂⌈log₂q₀⌉⌉`, which grows without bound at a `polylog T` base query
count. -/

/-- `n + 1 < 2^n` for `n ≥ 2`. -/
theorem succ_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
      omega

/-- `log₂log₂ T ≥ 2` as soon as `T ≥ 1`. -/
theorem two_le_theorem25LogLog (T : ℕ → ℕ) (m : ℕ) (hT : 0 < T m) :
    2 ≤ theorem25LogLog T m := by
  have h1 : 1 ≤ Nat.log 2 (T m + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2 : 2 ≤ theorem25Log T m := by simp only [theorem25Log]; omega
  have h3 : 1 ≤ Nat.log 2 (theorem25Log T m) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  simp only [theorem25LogLog]; omega

/-- `log₂log₂log₂ T ≤ log₂log₂ T` once `log₂log₂ T ≥ 2`. -/
theorem theorem26LogLogLog_le_theorem25LogLog (T : ℕ → ℕ) (m : ℕ)
    (h : 2 ≤ theorem25LogLog T m) : theorem26LogLogLog T m ≤ theorem25LogLog T m := by
  have hlt : Nat.log 2 (theorem25LogLog T m + 1) < theorem25LogLog T m :=
    Nat.log_lt_of_lt_pow (by omega) (succ_lt_two_pow h)
  simp only [theorem26LogLogLog]
  omega

/-- **The constant `ε = 1/2` is admissible.**

So `exists_theorem26_chainIngredients` must hold at it, where its query clause reads
`chainQuery … ≤ 2·cq` — a *constant* bound on the chain's endpoint query count. -/
theorem theorem26Epsilon_const_admissible (T : ℕ → ℕ) (hT : ∀ m, 0 < T m) :
    Theorem26EpsilonAdmissible T (fun _ => 1 / 2) := by
  intro m
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hmuLam : theorem26LogLogLog T m ≤ theorem25LogLog T m :=
    theorem26LogLogLog_le_theorem25LogLog T m (two_le_theorem25LogLog T m (hT m))
  have hcast : ((theorem26LogLogLog T m : ℕ) : ℝ) ≤ ((theorem25LogLog T m : ℕ) : ℝ) := by
    exact_mod_cast hmuLam
  have hpos : (0 : ℝ) < (theorem25LogLog T m : ℝ) := by
    exact_mod_cast theorem25LogLog_pos T m
  dsimp [theorem26EpsilonLowerBound]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The base query count a bounded budget admits.**

`queryBudget_sq_ge_of_chain` divided by `Lw ≥ 1` — the form in which the obstruction is read: the
right-hand side depends only on the query budget `B` and the per-level proximity loss `Lw`, both
constants at a constant `ε`, so the chain can only start from a base query count `q₀` with
`⌈log₂⌈log₂q₀⌉⌉` below that constant. -/
theorem clog_clog_le_of_chain {c c₀ cIn M levels q₀ B Lw : ℕ} {γ θ ρ₀ : ℝ}
    (hc : 1 ≤ c) (hc₀ : 0 < c₀) (hcIn : 0 < cIn) (hM : 0 < M) (hlev : 1 ≤ levels) (hLw : 1 ≤ Lw)
    (hθ0 : 0 < θ) (hLwθ : (2 : ℝ) ^ Lw ≤ 1 / θ) (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ (c₀ : ℝ))
    {Q : ℕ → ℕ} (hQ0 : q₀ ≤ Q 0)
    (hstep : ∀ i, i < levels →
      max (Q i) (mainConstructLevelQueryRoot c c₀ cIn M (Q i) γ (θ ^ i * ρ₀)) ≤ Q (i + 1))
    (hB : Q levels ≤ B) :
    Nat.clog 2 (Nat.clog 2 q₀) ≤
      (Lw + Nat.clog 2 B) * Nat.clog 2 B + Lw * Nat.clog 2 (Nat.clog 2 B + 1) := by
  have h := queryBudget_sq_ge_of_chain hc hc₀ hcIn hM hlev hθ0 hLwθ hρ₀ hρc hQ0 hstep hB
  nlinarith [Nat.clog 2 (Nat.clog 2 q₀)]

end

end
end PCP.BGHSV05
