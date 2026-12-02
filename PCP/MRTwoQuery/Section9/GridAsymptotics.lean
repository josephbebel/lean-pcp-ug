import PCP.MRTwoQuery.Section9.SizeBound
import PCP.MRTwoQuery.Section8Realizations

/-!
# §9.6 grid asymptotics for the Theorem 14 size budgets

This module collects the *grid-shape* logarithmic facts that feed the six per-factor
`log`-budgets of `section96_sixFactorBudget` (`PCP.MRTwoQuery.Section9.SizeBound`), and the
pure-real threshold algebra that discharges them.

The six budgets each compare a grid quantity to the `(ov/6)·log R` margin, where
`R = (max n 2 : ℝ)` and `ov` is the size overhead (`= theorem14Overhead n = 1/log(log n)` for
`n ≥ 3`, supplied by the caller).  Writing `ℓ = logb 2 n` and `scale = ℓ^α`, the paper's §9.6
grid choices give:

* `log₂|F| ≤ ℓ^α + C·loglog n`  (`|F| ≤ |𝕂|³(B_F+2)|𝕂|^{Bᵟ}`, `|𝕂| = 2^{O(loglog n)}`, `B_F` poly),
* `log₂|𝕂| ≤ C·loglog n`,
* `log₂ Δ ≤ C·loglog n`,
* `m ≤ ℓ^{1-α}+1`, with `m·log₂ h ≤ ℓ + o(ℓ)` (`grid_log_near_tight`),
* `w = composition.outer.target.dimension = O(loglog n)`  (the §9.3 doubly-nested clog:
  `w = O(log(k+Δ) + loglog d)`, `target_dimension_bound`), and `e = O(loglog n)`.

The first lemmas below are pure-real: positivity of the `(ov/6)·log R` margin and the generic
"capped exponent times bounded base-log" budget reductions.  They carry no grid data; the
`log` bounds in `loglog n` are supplied on top of them by the Theorem 14 size argument.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open scoped Real

/-- For `n ≥ 2`, `max n 2 = n`, so `log (max n 2 : ℝ) = log n`. -/
theorem section96_logR_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.log (((Nat.max n 2 : ℕ) : ℝ)) = Real.log (n : ℝ) := by
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  rw [hmax]

/-- `log R = log (max n 2 : ℝ)` is positive for `n ≥ 2`. -/
theorem section96_logR_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.log (((Nat.max n 2 : ℕ) : ℝ)) := by
  rw [section96_logR_eq hn]
  apply Real.log_pos
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- The `(ov/6)·log R` margin is positive when `ov > 0` and `n ≥ 2`. -/
theorem section96_overheadMargin_pos {n : ℕ} {ov : ℝ} (hn : 2 ≤ n) (hov : 0 < ov) :
    0 < (ov / 6) * Real.log (((Nat.max n 2 : ℕ) : ℝ)) := by
  have hlogR : 0 < Real.log (((Nat.max n 2 : ℕ) : ℝ)) := section96_logR_pos hn
  positivity

/-- **Generic large-instance budget threshold (`exp·logBase ≤ (ov/6)·log R`).**

The non-`b0` budgets all reduce to `exp·logBase ≤ (ov/6)·logR` for a capped exponent `exp ≤ cap`
and a bounded base-log `logBase ≤ logBaseBd`.  This lemma is the explicit *threshold* form: given
the single numeric inequality `6·cap·logBaseBd ≤ ov·logR` (the large-`n` margin: `cap·logBaseBd`
is the factor's `o(log n)` contribution, `ov·logR/6 = Θ(log n / loglog n)` the available room), the
budget closes.  The grid supplies `cap`, `logBaseBd`, and the numeric margin. -/
theorem section96_budget_threshold
    {exp cap logBase logBaseBd ov logR : ℝ}
    (hexp_nonneg : 0 ≤ exp) (hexp_cap : exp ≤ cap)
    (hlogBase_nonneg : 0 ≤ logBase) (hlogBase_bd : logBase ≤ logBaseBd)
    (hmargin : 6 * (cap * logBaseBd) ≤ ov * logR) :
    exp * logBase ≤ (ov / 6) * logR := by
  have hbudget : cap * logBaseBd ≤ (ov / 6) * logR := by linarith
  exact section96_factor_log_bridge hexp_nonneg hexp_cap hlogBase_nonneg hlogBase_bd hbudget

/-- **`b5` large-instance budget threshold (`exp·logF + logΔ ≤ (ov/6)·log R`).**

The `b5` budget `(cInner·binom(w+e,w))·log|F| + logΔ` reduces, via the cap `exp ≤ cap` (with
`cap = cInner·binom`, `binom ≤ 2^{w+e}`) and the bounds `log|F| ≤ logFBd`, `logΔ ≤ logΔBd`, to the
single numeric margin `6·(cap·logFBd + logΔBd) ≤ ov·logR`.  With `w,e = O(loglog n)` (the §9.3
doubly-nested clog `target_dimension_bound`) and `log|F| = O(ℓ^α)`, `binom·log|F| = polylog(n)`, so
the margin holds for large `n`.  The grid supplies the bounds and the margin. -/
theorem section96_b5_budget_threshold
    {exp cap logF logFBd logΔ logΔBd ov logR : ℝ}
    (hexp_nonneg : 0 ≤ exp) (hexp_cap : exp ≤ cap)
    (hlogF_nonneg : 0 ≤ logF) (hlogF_bd : logF ≤ logFBd)
    (hlogΔ_bd : logΔ ≤ logΔBd)
    (hmargin : 6 * (cap * logFBd + logΔBd) ≤ ov * logR) :
    exp * logF + logΔ ≤ (ov / 6) * logR := by
  have hbudget : cap * logFBd + logΔBd ≤ (ov / 6) * logR := by linarith
  exact section96_b5_log_bridge hexp_nonneg hexp_cap hlogF_nonneg hlogF_bd hlogΔ_bd hbudget

/-- **`b0` large-instance budget threshold (`m·log|F| ≤ log n + (ov/6)·log R`).**

The dominant `b0` budget needs `m·log|F| ≤ log n + (ov/6)·log R`.  Splitting `log|F| = log h + Δ_F`
(`Δ_F = log(|F|/h) ≥ 0` the field-inflation excess) and using the grid near-tightness
`m·log h ≤ log n + nearExcess` (`grid_log_near_tight`, in `Real.log` form via `section96_b0_logb_bridge`),
the remaining obligation is `m·Δ_F + nearExcess ≤ (ov/6)·log R`.  This lemma states that reduction:
given `m·log h ≤ log n + tail` and the single numeric margin `tail + m·Δ_F ≤ (ov/6)·log R`, the
budget closes.  Here `m·Δ_F = O(ℓ^{1-α}·loglog n)` and `tail = O(ℓ^{1-α} + ℓ^α)`, both
`o(log n/loglog n)` for large `n`. -/
theorem section96_b0_budget_threshold
    {m logF logh tail ov logR logn : ℝ}
    (hnear : m * logh ≤ logn + tail)
    (hmargin : tail + m * (logF - logh) ≤ (ov / 6) * logR) :
    m * logF ≤ logn + (ov / 6) * logR := by
  have hmlogF : m * logF ≤ m * logh + m * (logF - logh) := by
    have : m * logF = m * logh + m * (logF - logh) := by ring
    linarith
  calc m * logF ≤ m * logh + m * (logF - logh) := hmlogF
    _ ≤ (logn + tail) + m * (logF - logh) := by linarith [hnear]
    _ = logn + (tail + m * (logF - logh)) := by ring
    _ ≤ logn + (ov / 6) * logR := by linarith [hmargin]

/-! ### §9.6 grid-selector `log`-decomposition lemmas

These reduce the `log`-of-card facts the six budgets need to bounds on the free selector fields
(`fieldPrime`, `subfieldBound`, `fieldBound`, `deltaFieldDegreeBudget`, `Delta`).  They are direct
consequences of the two-sided `subfieldCard_le` / `fieldCard_le` structure fields: they turn the
algebraic card bounds into additive `log` form, isolating the four scalar `log`-quantities
(`log p`, `log(B_K+2)`, `log(B_F+2)`, `log Δ`) whose `loglog n`-bounds are the remaining grid
numerics. -/

/-- **`log|𝕂|` decomposition** from `subfieldCard_le : |𝕂| ≤ p·(B_K+2)`.

`log|𝕂| ≤ log p + log(B_K+2)`.  Pure `Real.log_mul`/`Real.log_le_log` from the structure field. -/
theorem section96_logK_decomp
    {profile : RightDegreeReductionProfile} {α : ℝ} {n k N : ℕ} {ε : ℝ}
    (selGrid : Section96SelectedGridParametersFor profile α n k N ε)
    (hp : 1 ≤ selGrid.toSel.selected.fieldPrime) :
    Real.log ((selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
      ≤ Real.log (selGrid.toSel.selected.fieldPrime : ℝ)
        + Real.log ((selGrid.subfieldBound + 2 : ℕ) : ℝ) := by
  have hKcard : selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree ≤
      selGrid.toSel.selected.fieldPrime * (selGrid.subfieldBound + 2) := selGrid.subfieldCard_le
  have hppos : (0 : ℝ) < (selGrid.toSel.selected.fieldPrime : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hBpos : (0 : ℝ) < ((selGrid.subfieldBound + 2 : ℕ) : ℝ) := by
    have : 0 < selGrid.subfieldBound + 2 := by omega
    exact_mod_cast this
  have hKpos : (0 : ℝ) < ((selGrid.toSel.selected.fieldPrime ^
      selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) := by
    have : 0 < selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
      Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
    exact_mod_cast this
  have hle : Real.log ((selGrid.toSel.selected.fieldPrime ^
        selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤
      Real.log ((selGrid.toSel.selected.fieldPrime * (selGrid.subfieldBound + 2) : ℕ) : ℝ) :=
    Real.log_le_log hKpos (by exact_mod_cast hKcard)
  refine hle.trans (le_of_eq ?_)
  rw [Nat.cast_mul, Real.log_mul hppos.ne' hBpos.ne']

/-- **`log|F|` decomposition** from `fieldCard_le : |F| ≤ |𝕂|^{2}·(|𝕂|·(B_F+2))·|𝕂|^{Bᵟ}`.

`log|F| ≤ (3 + Bᵟ)·log|𝕂| + log(B_F+2)`.  Pure `Real.log_mul`/`Real.log_pow` from the field. -/
theorem section96_logF_decomp
    {profile : RightDegreeReductionProfile} {α : ℝ} {n k N : ℕ} {ε : ℝ}
    (selGrid : Section96SelectedGridParametersFor profile α n k N ε)
    (hp : 1 ≤ selGrid.toSel.selected.fieldPrime) :
    Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
      ≤ (3 + selGrid.deltaFieldDegreeBudget : ℝ)
          * Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
        + Real.log ((selGrid.fieldBound + 2 : ℕ) : ℝ) := by
  set K : ℕ := selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree with hKdef
  have hKpos : 0 < K := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hBpos : (0 : ℝ) < ((selGrid.fieldBound + 2 : ℕ) : ℝ) := by
    have : 0 < selGrid.fieldBound + 2 := by omega
    exact_mod_cast this
  have hFcard : selGrid.toSel.selected.source.fieldCard ≤
      K ^ 2 * (K * (selGrid.fieldBound + 2)) * K ^ selGrid.deltaFieldDegreeBudget :=
    selGrid.fieldCard_le
  have hFpos : (0 : ℝ) < (selGrid.toSel.selected.source.fieldCard : ℝ) := by
    have : 0 < selGrid.toSel.selected.source.fieldCard :=
      Nat.lt_of_lt_of_le (by have := selGrid.two_le_gridAlpha; omega) selGrid.gridAlpha_le_fieldCard
    exact_mod_cast this
  -- `log|F| ≤ log(K^2 · (K·(B_F+2)) · K^Bᵟ)` then expand the RHS.
  have hle : Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
      Real.log ((K ^ 2 * (K * (selGrid.fieldBound + 2)) * K ^ selGrid.deltaFieldDegreeBudget : ℕ)
        : ℝ) := Real.log_le_log hFpos (by exact_mod_cast hFcard)
  refine hle.trans (le_of_eq ?_)
  -- Expand the product log: `2·logK + (logK + log(B_F+2)) + Bᵟ·logK = (3+Bᵟ)·logK + log(B_F+2)`.
  -- Keep `Real.log (K:ℝ)` as an atom by casting the OUTER structure only (not unfolding `K`).
  have hcast : ((K ^ 2 * (K * (selGrid.fieldBound + 2)) *
        K ^ selGrid.deltaFieldDegreeBudget : ℕ) : ℝ)
      = (K : ℝ) ^ 2 * ((K : ℝ) * ((selGrid.fieldBound : ℝ) + 2)) *
        (K : ℝ) ^ selGrid.deltaFieldDegreeBudget := by push_cast; ring
  have hBcast : ((selGrid.fieldBound + 2 : ℕ) : ℝ) = (selGrid.fieldBound : ℝ) + 2 := by
    push_cast; ring
  rw [hcast, hBcast,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **Natural-log form of the grid near-tightness** (`grid_log_near_tight`, base-2 → base-e).

The selector exposes its grid capacity near-tightness `m·log₂h ≤ log₂n + (ℓ^{1-α}+6ℓ^α+6)` in
base-2 (`grid_log_near_tight`).  `section96_sixBudget_grid_assembled` takes the near-tightness
hypothesis in natural log (`(m:ℝ)·logh ≤ log n + tail`).  Multiplying the base-2 field through by
`log 2 > 0` and using `logb 2 x · log 2 = log x` gives exactly that shape, with the excess
`tail = (ℓ^{1-α} + 6·ℓ^α + 6)·log 2`.  This is the near-tightness input of the `b0` budget. -/
theorem section96_grid_near_tight_log
    {profile : RightDegreeReductionProfile} {α : ℝ} {n k N : ℕ} {ε : ℝ}
    (selGrid : Section96SelectedGridParametersFor profile α n k N ε) :
    (selGrid.gridDim : ℝ) * Real.log (selGrid.gridAlpha : ℝ) ≤
      Real.log (n : ℝ) +
        (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
          6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbridge : ∀ x : ℝ, Real.logb 2 x * Real.log 2 = Real.log x := by
    intro x
    rw [Real.logb, div_mul_cancel₀ _ (ne_of_gt hlog2pos)]
  have hmul := mul_le_mul_of_nonneg_right selGrid.grid_log_near_tight (le_of_lt hlog2pos)
  rw [mul_assoc, hbridge (selGrid.gridAlpha : ℝ), add_mul, hbridge (n : ℝ)] at hmul
  exact hmul

/-! ### §9.6 scalar `Real.logb`/`Real.rpow` budget-min estimates

The Theorem 14 selector floors all have the shape `⌈(C/ε)^{1/e}⌉` (or `⌈num·(C/ε)^{1/e}⌉`, or the
prime-floor `⌈(1/ε)^m⌉`).  The lemmas below bound their base-2 logarithm in terms of `logb 2 (1/ε)`,
which the caller controls via `1/ε ≤ scale = ℓ^α` (`section96ParameterRange`).  They turn each
floor into a `loglog n`-shaped budget and carry no grid data. -/

/-- `logb 2 ⌈x⌉ ≤ 1 + logb 2 x` for `x ≥ 1`:  `⌈x⌉ ≤ x+1 ≤ 2x`, then `logb 2 (2x) = 1 + logb 2 x`. -/
theorem section96_logb_natCeil_le {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 ((⌈x⌉₊ : ℕ) : ℝ) ≤ 1 + Real.logb 2 x := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hceil_pos : (0 : ℝ) < ((⌈x⌉₊ : ℕ) : ℝ) := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
    exact_mod_cast this
  have hceil_le : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
    have h1 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hx0))
    nlinarith [hx]
  calc Real.logb 2 ((⌈x⌉₊ : ℕ) : ℝ)
      ≤ Real.logb 2 (2 * x) := Real.logb_le_logb_of_le (by norm_num) hceil_pos hceil_le
    _ = Real.logb 2 2 + Real.logb 2 x := Real.logb_mul (by norm_num) (ne_of_gt hx0)
    _ = 1 + Real.logb 2 x := by rw [Real.logb_self_eq_one (by norm_num)]

/-- `logb 2 (↑(max a b)) ≤ B` from `logb 2 a ≤ B` and `logb 2 b ≤ B` (the `max`-nesting reducer). -/
theorem section96_logb_natMax_le {a b : ℕ} {B : ℝ}
    (ha : Real.logb 2 (a : ℝ) ≤ B) (hb : Real.logb 2 (b : ℝ) ≤ B) :
    Real.logb 2 ((max a b : ℕ) : ℝ) ≤ B := by
  rcases le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

/-- **Base change `(logb 2 n)^e ≤ 2·(log n)^e`** for `n ≥ 2`, `0 ≤ e ≤ 1`.
`logb 2 n = log n · (log 2)⁻¹`; since `1 ≤ (log 2)⁻¹` and `e ≤ 1`,
`((log 2)⁻¹)^e ≤ (log 2)⁻¹ ≤ 2`, so `(logb 2 n)^e = (log n)^e·((log 2)⁻¹)^e ≤ 2·(log n)^e`.
Turns the §9.6 floor `m ≤ ℓ^{1-α}+6` (`ℓ = logb 2 n`) into a `(log n)^{1-α}` bound. -/
theorem section96_rpow_logb_two_le {e : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (he1 : e ≤ 1) :
    Real.rpow (Real.logb 2 (n : ℝ)) e ≤ 2 * Real.rpow (Real.log (n : ℝ)) e := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hnR)
  have hlogn_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) := le_of_lt hlogn_pos
  have hinv_nonneg : (0 : ℝ) ≤ (Real.log 2)⁻¹ := le_of_lt (inv_pos.mpr hlog2_pos)
  -- `logb 2 n = log n · (log 2)⁻¹`.
  have hlogb_eq : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) * (Real.log 2)⁻¹ := by
    rw [Real.logb, div_eq_mul_inv]
  -- `1 ≤ (log 2)⁻¹` (since `log 2 ≤ 1`) and `(log 2)⁻¹ ≤ 2` (since `log 2 ≥ 1/2`).
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hinv_ge_one : (1 : ℝ) ≤ (Real.log 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hlog2_pos]; simpa using hlog2_le_one
  have hinv_le_two : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlog2_pos (by norm_num)]
    have := Real.log_two_gt_d9; linarith
  -- `((log 2)⁻¹)^e ≤ (log 2)⁻¹ ≤ 2`.
  have hpow_inv_le : Real.rpow ((Real.log 2)⁻¹) e ≤ 2 := by
    have h1 : Real.rpow ((Real.log 2)⁻¹) e ≤ (Real.log 2)⁻¹ := by
      have hstep := Real.rpow_le_rpow_of_exponent_le hinv_ge_one he1
      rwa [Real.rpow_one] at hstep
    linarith [h1, hinv_le_two]
  have hrpow_nonneg : (0 : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) e := Real.rpow_nonneg hlogn_nonneg _
  calc Real.rpow (Real.logb 2 (n : ℝ)) e
      = Real.rpow (Real.log (n : ℝ) * (Real.log 2)⁻¹) e := by rw [hlogb_eq]
    _ = Real.rpow (Real.log (n : ℝ)) e * Real.rpow ((Real.log 2)⁻¹) e :=
          Real.mul_rpow hlogn_nonneg hinv_nonneg
    _ ≤ Real.rpow (Real.log (n : ℝ)) e * 2 :=
          mul_le_mul_of_nonneg_left hpow_inv_le hrpow_nonneg
    _ = 2 * Real.rpow (Real.log (n : ℝ)) e := by ring

/-- **`log 2 ≤ (log n)^e`** for `n ≥ 2`, `0 ≤ e ≤ 1`: a positive lower bound on the
`(log n)^{1-α}` factor, used to absorb the additive `+6` in the §9.6 bound on `m`.
`(log 2)^1 ≤ (log 2)^e ≤ (log n)^e` (`log 2 ≤ 1`, `e ≤ 1`; then base-monotone). -/
theorem section96_log_two_le_rpow_log {e : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Real.log 2 ≤ Real.rpow (Real.log (n : ℝ)) e := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hlog2_le_one : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  calc Real.log 2 = (Real.log 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (Real.log 2) ^ e :=
          Real.rpow_le_rpow_of_exponent_ge hlog2_pos hlog2_le_one he1
    _ ≤ Real.rpow (Real.log (n : ℝ)) e :=
          Real.rpow_le_rpow (le_of_lt hlog2_pos) hlogn_ge he0

/-- **Generic `⌈(C/ε)^{1/e}⌉` log-budget.**  For `0 < ε ≤ 1`, `1 ≤ C`, `0 < e` and `1/ε ≤ S`,
`logb 2 ⌈(C/ε)^{1/e}⌉ ≤ 1 + e⁻¹·(logb 2 C + logb 2 S)`.  Covers `theorem14RealRpowBudgetMin`. -/
theorem section96_rpowBudget_logb_le {ε C e S : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) (he : 0 < e) (hεS : 1 / ε ≤ S) :
    Real.logb 2 ((⌈Real.rpow (C / ε) e⁻¹⌉₊ : ℕ) : ℝ)
      ≤ 1 + e⁻¹ * (Real.logb 2 C + Real.logb 2 S) := by
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC
  have hCε : 1 ≤ C / ε := by
    rw [le_div_iff₀ hε]; linarith [hε1, hC]
  have hCε0 : (0 : ℝ) < C / ε := lt_of_lt_of_le one_pos hCε
  have he0 : (0 : ℝ) ≤ e⁻¹ := le_of_lt (inv_pos.mpr he)
  have hxge1 : (1 : ℝ) ≤ Real.rpow (C / ε) e⁻¹ := Real.one_le_rpow hCε he0
  -- `logb 2 (C/ε) = logb 2 C + logb 2 (1/ε) ≤ logb 2 C + logb 2 S`.
  have hdiv : Real.logb 2 (C / ε) = Real.logb 2 C + Real.logb 2 (1 / ε) := by
    rw [div_eq_mul_inv C ε, one_div]
    exact Real.logb_mul (ne_of_gt hCpos) (inv_ne_zero (ne_of_gt hε))
  have hinvε0 : (0 : ℝ) < 1 / ε := by positivity
  have hSstep : Real.logb 2 (1 / ε) ≤ Real.logb 2 S :=
    Real.logb_le_logb_of_le (by norm_num) hinvε0 hεS
  have hlx : Real.logb 2 (Real.rpow (C / ε) e⁻¹) = e⁻¹ * Real.logb 2 (C / ε) :=
    Real.logb_rpow_eq_mul_logb_of_pos hCε0
  calc Real.logb 2 ((⌈Real.rpow (C / ε) e⁻¹⌉₊ : ℕ) : ℝ)
      ≤ 1 + Real.logb 2 (Real.rpow (C / ε) e⁻¹) := section96_logb_natCeil_le hxge1
    _ = 1 + e⁻¹ * (Real.logb 2 C + Real.logb 2 (1 / ε)) := by rw [hlx, hdiv]
    _ ≤ 1 + e⁻¹ * (Real.logb 2 C + Real.logb 2 S) := by
          have := mul_le_mul_of_nonneg_left (by linarith [hSstep] :
            Real.logb 2 C + Real.logb 2 (1 / ε) ≤ Real.logb 2 C + Real.logb 2 S) he0
          linarith [this]

/-- **Generic `⌈num·(C/ε)^{1/e}⌉` log-budget.**  Adds the `logb 2 num` scaled-field term to
`section96_rpowBudget_logb_le`.  Covers `theorem14ScaledFieldRealRpowBudgetMin`. -/
theorem section96_scaledRpowBudget_logb_le {ε C e S : ℝ} {num : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) (he : 0 < e) (hεS : 1 / ε ≤ S) (hnum : 1 ≤ num) :
    Real.logb 2 ((⌈(num : ℝ) * Real.rpow (C / ε) e⁻¹⌉₊ : ℕ) : ℝ)
      ≤ 1 + Real.logb 2 (num : ℝ) + e⁻¹ * (Real.logb 2 C + Real.logb 2 S) := by
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC
  have hCε : 1 ≤ C / ε := by
    rw [le_div_iff₀ hε]; linarith [hε1, hC]
  have hCε0 : (0 : ℝ) < C / ε := lt_of_lt_of_le one_pos hCε
  have he0 : (0 : ℝ) ≤ e⁻¹ := le_of_lt (inv_pos.mpr he)
  have hxge1 : (1 : ℝ) ≤ Real.rpow (C / ε) e⁻¹ := Real.one_le_rpow hCε he0
  have hnumR : (1 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hnum0 : (0 : ℝ) < (num : ℝ) := lt_of_lt_of_le one_pos hnumR
  have hyge1 : (1 : ℝ) ≤ (num : ℝ) * Real.rpow (C / ε) e⁻¹ := by
    nlinarith [hxge1, hnumR]
  -- `logb 2 (num·x) = logb 2 num + logb 2 x`.
  have hmul : Real.logb 2 ((num : ℝ) * Real.rpow (C / ε) e⁻¹)
      = Real.logb 2 (num : ℝ) + Real.logb 2 (Real.rpow (C / ε) e⁻¹) :=
    Real.logb_mul (ne_of_gt hnum0) (ne_of_gt (Real.rpow_pos_of_pos hCε0 _))
  have hdiv : Real.logb 2 (C / ε) = Real.logb 2 C + Real.logb 2 (1 / ε) := by
    rw [div_eq_mul_inv C ε, one_div]
    exact Real.logb_mul (ne_of_gt hCpos) (inv_ne_zero (ne_of_gt hε))
  have hinvε0 : (0 : ℝ) < 1 / ε := by positivity
  have hSstep : Real.logb 2 (1 / ε) ≤ Real.logb 2 S :=
    Real.logb_le_logb_of_le (by norm_num) hinvε0 hεS
  have hlx : Real.logb 2 (Real.rpow (C / ε) e⁻¹) = e⁻¹ * Real.logb 2 (C / ε) :=
    Real.logb_rpow_eq_mul_logb_of_pos hCε0
  calc Real.logb 2 ((⌈(num : ℝ) * Real.rpow (C / ε) e⁻¹⌉₊ : ℕ) : ℝ)
      ≤ 1 + Real.logb 2 ((num : ℝ) * Real.rpow (C / ε) e⁻¹) := section96_logb_natCeil_le hyge1
    _ = 1 + Real.logb 2 (num : ℝ) + e⁻¹ * (Real.logb 2 C + Real.logb 2 (1 / ε)) := by
          rw [hmul, hlx, hdiv]; ring
    _ ≤ 1 + Real.logb 2 (num : ℝ) + e⁻¹ * (Real.logb 2 C + Real.logb 2 S) := by
          have := mul_le_mul_of_nonneg_left (by linarith [hSstep] :
            Real.logb 2 C + Real.logb 2 (1 / ε) ≤ Real.logb 2 C + Real.logb 2 S) he0
          linarith [this]

/-- **Prime-floor `⌈(1/ε)^m⌉` log-budget** (natural exponent `m`).  Covers `theorem14PrimeBudgetMin`
(`m = 787`): `logb 2 ⌈(1/ε)^m⌉ ≤ 1 + m·logb 2 S` for `0 < ε ≤ 1`, `1/ε ≤ S`. -/
theorem section96_primePowBudget_logb_le {ε S : ℝ} {m : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεS : 1 / ε ≤ S) :
    Real.logb 2 ((⌈Real.rpow (1 / ε) (m : ℕ)⌉₊ : ℕ) : ℝ)
      ≤ 1 + (m : ℝ) * Real.logb 2 S := by
  have hinvε1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith [hε1]
  have hinvε0 : (0 : ℝ) < 1 / ε := lt_of_lt_of_le one_pos hinvε1
  have hxge1 : (1 : ℝ) ≤ Real.rpow (1 / ε) (m : ℕ) := Real.one_le_rpow hinvε1 (by positivity)
  have hSstep : Real.logb 2 (1 / ε) ≤ Real.logb 2 S :=
    Real.logb_le_logb_of_le (by norm_num) hinvε0 hεS
  have hlx : Real.logb 2 (Real.rpow (1 / ε) (m : ℕ)) = (m : ℝ) * Real.logb 2 (1 / ε) := by
    have e : Real.log (Real.rpow (1 / ε) ((m : ℕ) : ℝ)) = ((m : ℕ) : ℝ) * Real.log (1 / ε) :=
      Real.log_rpow hinvε0 _
    show Real.log (Real.rpow (1 / ε) ((m : ℕ) : ℝ)) / Real.log 2
        = (m : ℝ) * (Real.log (1 / ε) / Real.log 2)
    rw [e]; ring
  calc Real.logb 2 ((⌈Real.rpow (1 / ε) (m : ℕ)⌉₊ : ℕ) : ℝ)
      ≤ 1 + Real.logb 2 (Real.rpow (1 / ε) (m : ℕ)) := section96_logb_natCeil_le hxge1
    _ = 1 + (m : ℝ) * Real.logb 2 (1 / ε) := by rw [hlx]
    _ ≤ 1 + (m : ℝ) * Real.logb 2 S := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hSstep hm0]

/-- **The `scale` log identity.**  `logb 2 (section96TupleScale α n) = α · logb 2 (logb 2 n)` for
`n ≥ 2` — i.e. `logb 2 scale = α·loglog n`, the `loglog n`-shaped RHS the four budget bounds need.
Here `logb 2 (logb 2 n) = loglog n`. -/
theorem section96_logb_scale_eq {α : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 (section96TupleScale α n) = α * Real.logb 2 (Real.logb 2 n) := by
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  have hℓdef : PCP.logInputSize n = Real.logb 2 n := by
    show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 n
    rw [hmax]; rfl
  have hℓ1 : (1 : ℝ) ≤ Real.logb 2 n := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 n :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hℓ0 : (0 : ℝ) < Real.logb 2 n := lt_of_lt_of_le one_pos hℓ1
  rw [section96TupleScale, hℓdef]
  have e : Real.log (Real.rpow (Real.logb 2 n) α) = α * Real.log (Real.logb 2 n) :=
    Real.log_rpow hℓ0 α
  show Real.log (Real.rpow (Real.logb 2 n) α) / Real.log 2
      = α * (Real.log (Real.logb 2 n) / Real.log 2)
  rw [e]; ring

/-- `loglog n = logb 2 (logb 2 n) ≥ 1` for `n ≥ 4` (since `logb 2 n ≥ 2`). -/
theorem section96_loglog_ge_one {n : ℕ} (hn : 4 ≤ n) :
    (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
  have hℓ2 : (2 : ℝ) ≤ Real.logb 2 n := by
    calc (2 : ℝ) = Real.logb 2 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 n :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (Real.logb 2 n) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hℓ2

/-! ### §9.6 `loglog n`-shaped budget-min corollaries (the four scalar `C·loglog n` bounds)

Combining the generic rpow/logb cores with `section96_logb_scale_eq` (`logb 2 scale = α·loglog n`)
and `1/ε ≤ scale` (`section96ParameterRange`), each selector floor's `log₂` is bounded by an
explicit constant times `loglog n`.  These are the scalar `log₂(pmin/subfieldMin/fieldBudget/
deltaMin) ≤ C·loglog n` bounds (the scaled-field ones carry the grid `num` term as a `Bnum·loglog n`
input, since `num = gridDim^c / d'·k` is itself `O(loglog n)`/`O(ℓ^α)` by the grid-shape bounds). -/

/-- `log₂ ⌈(C/ε)^{1/e}⌉ ≤ (1 + e⁻¹·log₂C + e⁻¹·α)·loglog n` for `n ≥ 4`, `1/ε ≤ ℓ^α`.
The `loglog n`-form of `section96_rpowBudget_logb_le` (covers `theorem14RealRpowBudgetMin`). -/
theorem section96_rpowBudget_logb_loglog_le {α ε C e : ℝ} {n : ℕ}
    (hn : 4 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) (he : 0 < e)
    (hεS : 1 / ε ≤ section96TupleScale α n) :
    Real.logb 2 ((⌈Real.rpow (C / ε) e⁻¹⌉₊ : ℕ) : ℝ)
      ≤ (1 + e⁻¹ * Real.logb 2 C + e⁻¹ * α) * Real.logb 2 (Real.logb 2 n) := by
  have hL1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := section96_loglog_ge_one hn
  have hscale : Real.logb 2 (section96TupleScale α n) = α * Real.logb 2 (Real.logb 2 n) :=
    section96_logb_scale_eq (by omega)
  have hcore := section96_rpowBudget_logb_le hε hε1 hC he hεS
  rw [hscale] at hcore
  have hlogC0 : (0 : ℝ) ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have he0 : (0 : ℝ) ≤ e⁻¹ := le_of_lt (inv_pos.mpr he)
  -- `1 + e⁻¹·logC + e⁻¹·α·L ≤ (1 + e⁻¹·logC + e⁻¹·α)·L` (using `L ≥ 1`, all coeffs `≥ 0`).
  nlinarith [hcore, hL1, hlogC0, he0, mul_nonneg he0 hlogC0,
    mul_nonneg (mul_nonneg he0 hlogC0) (by linarith [hL1] : (0:ℝ) ≤ Real.logb 2 (Real.logb 2 n) - 1)]

/-- `log₂ ⌈(1/ε)^m⌉ ≤ (1 + m·α)·loglog n` for `n ≥ 4`, `1/ε ≤ ℓ^α`.
The `loglog n`-form of `section96_primePowBudget_logb_le` (covers `theorem14PrimeBudgetMin`). -/
theorem section96_primePowBudget_logb_loglog_le {α ε : ℝ} {n m : ℕ}
    (hn : 4 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεS : 1 / ε ≤ section96TupleScale α n) :
    Real.logb 2 ((⌈Real.rpow (1 / ε) (m : ℕ)⌉₊ : ℕ) : ℝ)
      ≤ (1 + (m : ℝ) * α) * Real.logb 2 (Real.logb 2 n) := by
  have hL1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := section96_loglog_ge_one hn
  have hscale : Real.logb 2 (section96TupleScale α n) = α * Real.logb 2 (Real.logb 2 n) :=
    section96_logb_scale_eq (by omega)
  have hcore := section96_primePowBudget_logb_le (m := m) hε hε1 hεS
  rw [hscale] at hcore
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  nlinarith [hcore, hL1, hm0]

/-- `log₂ ⌈num·(C/ε)^{1/e}⌉ ≤ (1 + Bnum + e⁻¹·log₂C + e⁻¹·α)·loglog n` for `n ≥ 4`, `1/ε ≤ ℓ^α`,
given the grid-`num` bound `log₂ num ≤ Bnum·loglog n` (`Bnum ≥ 0`).  The `loglog n`-form of
`section96_scaledRpowBudget_logb_le` (covers `theorem14ScaledFieldRealRpowBudgetMin`). -/
theorem section96_scaledRpowBudget_logb_loglog_le {α ε C e Bnum : ℝ} {n num : ℕ}
    (hn : 4 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) (he : 0 < e)
    (hεS : 1 / ε ≤ section96TupleScale α n) (hnum : 1 ≤ num)
    (hnumBd : Real.logb 2 (num : ℝ) ≤ Bnum * Real.logb 2 (Real.logb 2 n)) :
    Real.logb 2 ((⌈(num : ℝ) * Real.rpow (C / ε) e⁻¹⌉₊ : ℕ) : ℝ)
      ≤ (1 + Bnum + e⁻¹ * Real.logb 2 C + e⁻¹ * α) * Real.logb 2 (Real.logb 2 n) := by
  have hL1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := section96_loglog_ge_one hn
  have hscale : Real.logb 2 (section96TupleScale α n) = α * Real.logb 2 (Real.logb 2 n) :=
    section96_logb_scale_eq (by omega)
  have hcore := section96_scaledRpowBudget_logb_le hε hε1 hC he hεS hnum
  rw [hscale] at hcore
  have hlogC0 : (0 : ℝ) ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have he0 : (0 : ℝ) ≤ e⁻¹ := le_of_lt (inv_pos.mpr he)
  nlinarith [hcore, hL1, hlogC0, he0, hnumBd, mul_nonneg he0 hlogC0,
    mul_nonneg (mul_nonneg he0 hlogC0) (by linarith [hL1] : (0:ℝ) ≤ Real.logb 2 (Real.logb 2 n) - 1)]

/-! ### §9.6 the asymptotic margin (`(loglog n)^p·(log n)^β = o(log n / loglog n)`)

The six budget lemmas all reduce, via the threshold lemmas above, to a numeric margin of the shape
`6·(cap · logBaseBd) ≤ ov · logR`, where `ov = theorem14Overhead n = 1/log(log n)` and `logR = log n`
(`n ≥ 3`).  The factor contributions `cap · logBaseBd` are `(loglog n)^p · (log n)^β`-shaped with the
"field-log" power `0 ≤ β < 1`; the room `(ov/6)·logR = log n / (6·log log n)` dominates them for
large `n`.  The two lemmas below are the asymptotic content: `(log x)^{p+1} = o(x^{1-β})`
(`isLittleO_log_rpow_rpow_atTop`), specialized at `x = log n`, yields the margin eventually. -/

open Filter Asymptotics in
/-- **Asymptotic core (real variable).**  `6K·(log x)^{p+1} ≤ x^{1-β}` eventually as `x → ∞`, for
`0 ≤ K` and `β < 1`.  Direct from `isLittleO_log_rpow_rpow_atTop` with `c = 1/(6K+1)`. -/
theorem section96_six_logPow_le_rpow_atTop {K β : ℝ} (p : ℕ) (hK : 0 ≤ K) (hβ1 : β < 1) :
    ∀ᶠ x : ℝ in Filter.atTop,
      6 * K * (Real.log x) ^ (p + 1) ≤ x ^ (1 - β) := by
  have hs : (0 : ℝ) < 1 - β := by linarith
  have ho := isLittleO_log_rpow_rpow_atTop (s := 1 - β) ((p + 1 : ℕ) : ℝ) hs
  have hcpos : (0 : ℝ) < 1 / (6 * K + 1) := by positivity
  have hbound := ho.def hcpos
  have h6Kc : 6 * K * (1 / (6 * K + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  filter_upwards [hbound, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hrpow_nonneg : 0 ≤ x ^ (1 - β) := Real.rpow_nonneg hxpos.le _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx ((p + 1 : ℕ) : ℝ)),
    Real.norm_of_nonneg hrpow_nonneg, Real.rpow_natCast] at hx
  -- `hx : (log x)^(p+1) ≤ (1/(6K+1)) · x^{1-β}`; scale by `6K` and use `6K·c ≤ 1`.
  nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 6 * K),
    mul_le_mul_of_nonneg_right h6Kc hrpow_nonneg]

/-- **Asymptotic margin (the large-`n` budget room).**  For `0 ≤ K`, `0 ≤ β < 1` and any
power `p`, there is a threshold `n₀` past which the `(loglog n)^p·(log n)^β` factor contribution
fits inside the available room `log n / (6·log log n)`, which is exactly `(ov/6)·log n` for
`ov = theorem14Overhead n = 1/log log n` (`n ≥ 3`; the caller substitutes):
`K·(loglog n)^p·(log n)^β ≤ log n / (6·loglog n)` for `n ≥ n₀`.  This is the single asymptotic
fact behind the six grid budgets, proved from `section96_six_logPow_le_rpow_atTop`.
Here `loglog n = Real.log (Real.log n)` (natural log). -/
theorem section96_margin_loglog {K β : ℝ} (p : ℕ) (hK : 0 ≤ K) (hβ1 : β < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      K * (Real.log (Real.log n)) ^ p * (Real.log n) ^ β
        ≤ Real.log (n : ℝ) / (6 * Real.log (Real.log (n : ℝ))) := by
  -- Eventual real-variable bound `6K·(log x)^{p+1} ≤ x^{1-β}`, specialised at `x = log n`.
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (section96_six_logPow_le_rpow_atTop p hK hβ1)
  have htend : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1
    (htend.eventually (Filter.eventually_ge_atTop a))
  refine ⟨max 3 n₁, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hloga : a ≤ Real.log (n : ℝ) := hn₁ n (le_trans (le_max_right _ _) hn)
  -- `log n > 1` and `log log n > 0` from `n ≥ 3`.
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hGpos : (1 : ℝ) < Real.log (n : ℝ) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _)
      (lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hn3R)
  have hG0 : (0 : ℝ) < Real.log (n : ℝ) := lt_trans one_pos hGpos
  have hL0 : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := Real.log_pos hGpos
  -- The real-variable bound at `x = log n`: `6K·(loglog n)^{p+1} ≤ (log n)^{1-β}`.
  have hkey := ha (Real.log (n : ℝ)) hloga
  -- Split `(log n)^{1-β} = (log n)^{1-β}·1`, recombine with `(log n)^β` to recover `log n`.
  have hBnn : 0 ≤ (Real.log (n : ℝ)) ^ β := Real.rpow_nonneg hG0.le β
  have hsplit : (Real.log (n : ℝ)) ^ (1 - β) * (Real.log (n : ℝ)) ^ β = Real.log (n : ℝ) := by
    rw [← Real.rpow_add hG0]; norm_num
  have hH : 6 * K * (Real.log (Real.log (n : ℝ))) ^ (p + 1) * (Real.log (n : ℝ)) ^ β
      ≤ Real.log (n : ℝ) := by
    calc 6 * K * (Real.log (Real.log (n : ℝ))) ^ (p + 1) * (Real.log (n : ℝ)) ^ β
        ≤ (Real.log (n : ℝ)) ^ (1 - β) * (Real.log (n : ℝ)) ^ β :=
          mul_le_mul_of_nonneg_right hkey hBnn
      _ = Real.log (n : ℝ) := hsplit
  -- Clear the denominator `log n / (6·loglog n)`.
  rw [le_div_iff₀ (by positivity)]
  -- Goal: `K·(loglog n)^p·(log n)^β · (6·loglog n) ≤ log n`, i.e. `6K·(loglog n)^{p+1}·(log n)^β`.
  have heq : K * (Real.log (Real.log (n : ℝ))) ^ p * (Real.log (n : ℝ)) ^ β
        * (6 * Real.log (Real.log (n : ℝ)))
      = 6 * K * (Real.log (Real.log (n : ℝ))) ^ (p + 1) * (Real.log (n : ℝ)) ^ β := by
    rw [pow_succ]; ring
  rw [heq]; exact hH

/-! ### §9.6 the six grid budget lemmas (`b0..b5`), built on the margin and threshold lemmas

Each `section96_bᵢ_budget_grid` is an eventual statement (`∃ n₀, ∀ n ≥ n₀, …`): given the §9.6
grid selector log-facts in their `loglog n`/`(log n)^α` single-term-dominated form (the grid
constants `Kw, KF, KK, Kd, …` supplied by the family) and the abstract size-room relation
`log n / loglog n ≤ ov · logR` (which the caller discharges at `theorem14Overhead n = 1/loglog n`,
`logR = log (max n 2) = log n`), the per-factor `log`-budget fed to `section96_sixFactorBudget`
closes.  The only asymptotic input is `section96_margin_loglog`; the rest is the threshold algebra
above. -/

/-- **Generic single-term non-`b0` budget reducer.**  From a single-term loglog domination of the
factor product `cap · logBase ≤ K·(loglog n)^P·(log n)^B` (`0 ≤ B < 1`) and the room relation
`log n / loglog n ≤ ov · logR`, the budget `exp · logBase ≤ (ov/6)·logR` closes for `n ≥ n₀`.
Discharges `b1`/`b2`/`b3`/`b4` (each supplying its own `cap`, `K`, `P`, `B` from the grid). -/
theorem section96_singleTerm_budget_grid {B : ℝ} (P : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hB1 : B < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {exp cap logBase ov logR : ℝ},
      0 ≤ exp → exp ≤ cap → 0 ≤ logBase →
      cap * logBase ≤ K * (Real.log (Real.log n)) ^ P * (Real.log n) ^ B →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      exp * logBase ≤ (ov / 6) * logR := by
  obtain ⟨n₀, hmargin⟩ := section96_margin_loglog (K := K) (β := B) P hK hB1
  refine ⟨n₀, fun n hn exp cap logBase ov logR hexp hcap hlogBase hdom hroom => ?_⟩
  have hmar := hmargin n hn
  have hexpcap : exp * logBase ≤ cap * logBase := mul_le_mul_of_nonneg_right hcap hlogBase
  have hstep : Real.log (n : ℝ) / (6 * Real.log (Real.log (n : ℝ))) ≤ (ov / 6) * logR := by
    have h6 : Real.log (n : ℝ) / (6 * Real.log (Real.log (n : ℝ)))
        = Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) / 6 := by
      rw [div_div, mul_comm 6 (Real.log (Real.log (n : ℝ)))]
    rw [h6, show (ov / 6) * logR = ov * logR / 6 from by ring]
    linarith [hroom]
  exact le_trans (le_trans hexpcap (le_trans hdom hmar)) hstep

/-- `1 ≤ log (log n)` for `n ≥ 16` (since `log n ≥ log 16 = 4·log 2 > e`, so `log log n ≥ log e = 1`).
The natural-log `loglog ≥ 1` floor used to fold additive grid constants into the leading term. -/
theorem section96_loglog_ge_one_nat {n : ℕ} (hn : 16 ≤ n) :
    (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog16 : Real.exp 1 ≤ Real.log (16 : ℝ) := by
    have e16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have h2 := Real.log_two_gt_d9
    have he := Real.exp_one_lt_d9
    rw [e16]; linarith
  have hlogn : Real.exp 1 ≤ Real.log (n : ℝ) :=
    le_trans hlog16 (Real.log_le_log (by norm_num) hnR)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (Real.exp_pos 1) hlogn

/-- **Natural-log/base-2-log identity** `log x = log 2 · logb 2 x`.  Converts a base-2 `logb`
budget into a natural-log one. -/
theorem section96_log_eq_log2_mul_logb2 (x : ℝ) :
    Real.log x = Real.log 2 * Real.logb 2 x := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.logb, mul_div_cancel₀ _ hlog2]

/-- **Base-2 → natural loglog bound.**  `logb 2 (logb 2 n) ≤ Cbridge · log(log n)` for `n ≥ 16`,
with `Cbridge = (1 − log(log 2))/log 2 > 0`.  Converts the base-2 `loglog` outputs of the budget
lemmas into the natural-log `loglog n` used in the Theorem 14 size bounds.  Proof:
`logb 2 (logb 2 n) = (log(log n) − log(log 2))/log 2`, `−log(log 2) > 0` (since `log 2 < 1`), and
`log(log n) ≥ 1` (`n ≥ 16`) folds the additive `−log(log 2)` into the leading term. -/
theorem section96_logb2_loglog_le_log_loglog {n : ℕ} (hn : 16 ≤ n) :
    Real.logb 2 (Real.logb 2 (n : ℝ))
      ≤ (1 - Real.log (Real.log 2)) / Real.log 2 * Real.log (Real.log (n : ℝ)) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hloglog2neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2pos hlog2lt1
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn1
  have hLL1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn
  have hlogbn : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hsplit : Real.log (Real.logb 2 (n : ℝ))
      = Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := by
    rw [hlogbn, Real.log_div (ne_of_gt hlogn_pos) (ne_of_gt hlog2pos)]
  have hnum : Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)
      ≤ (1 - Real.log (Real.log 2)) * Real.log (Real.log (n : ℝ)) := by
    nlinarith [hLL1, hloglog2neg]
  have hlhs : Real.logb 2 (Real.logb 2 (n : ℝ))
      = (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) / Real.log 2 := by
    rw [show Real.logb 2 (Real.logb 2 (n : ℝ))
        = Real.log (Real.logb 2 (n : ℝ)) / Real.log 2 from rfl, hsplit]
  rw [hlhs, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum hlog2pos.le

/-- **`logb 2 gridDim ≤ 2·loglog₂ n` (base 2)** from the §9.6 grid floor `gridDim ≤ ℓ^{1-α}+6`
(`ℓ = logb 2 n`), for `n ≥ 65536` and `0 < α ≤ 1/4`.  Since `1−α ≥ 3/4` and `ℓ ≥ 16`,
`ℓ^{1-α} ≥ ℓ^{3/4} ≥ 16^{3/4} = 8 ≥ 6`, so `gridDim ≤ 2ℓ^{1-α}` and
`logb 2 gridDim ≤ 1 + (1−α)·logb 2 ℓ ≤ 2·logb 2 ℓ` (using `logb 2 ℓ = loglog₂ n ≥ 1`). -/
theorem section96_logb2_gridDim_le {α : ℝ} {n gridDim : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hgrid : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6) :
    Real.logb 2 (gridDim : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  set ℓ : ℝ := Real.logb 2 (n : ℝ) with hℓ
  -- `ℓ ≥ 16` from `n ≥ 65536 = 2^16`.
  have hℓ16 : (16 : ℝ) ≤ ℓ := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by rw [show ((2 : ℝ) ^ (16 : ℕ)) = ((65536 : ℕ) : ℝ) by norm_num]; exact_mod_cast hn)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    simpa using h1
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  -- `ℓ^{1-α} ≥ ℓ^{3/4} ≥ 16^{3/4} = 8`.
  have hexp34 : (3 : ℝ) / 4 ≤ 1 - α := by linarith
  have hℓrpow34 : Real.rpow (16 : ℝ) (3 / 4) ≤ Real.rpow ℓ (3 / 4) :=
    Real.rpow_le_rpow (by norm_num) hℓ16 (by norm_num)
  have h16_34 : Real.rpow (16 : ℝ) (3 / 4) = 8 := by
    rw [show Real.rpow (16 : ℝ) (3 / 4) = (16 : ℝ) ^ (3 / 4 : ℝ) from rfl,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) from by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hℓ34_8 : (8 : ℝ) ≤ Real.rpow ℓ (3 / 4) := by rw [← h16_34]; exact hℓrpow34
  have hℓra : Real.rpow ℓ (3 / 4) ≤ Real.rpow ℓ (1 - α) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 hexp34
  have hℓa8 : (8 : ℝ) ≤ Real.rpow ℓ (1 - α) := le_trans hℓ34_8 hℓra
  -- `loglog₂ n = logb 2 ℓ ≥ 1`.
  have hLL1 : (1 : ℝ) ≤ Real.logb 2 ℓ := by
    rw [hℓ]; exact section96_loglog_ge_one (by omega)
  -- `gridDim ≤ 2·ℓ^{1-α}`.
  have hgrid2 : (gridDim : ℝ) ≤ 2 * Real.rpow ℓ (1 - α) := by
    rw [hℓ] at hgrid ⊢; linarith [hgrid, hℓa8]
  rcases Nat.eq_zero_or_pos gridDim with hg0 | hgpos
  · subst hg0
    simp only [Nat.cast_zero, Real.logb_zero]
    positivity
  · have hgposR : (0 : ℝ) < (gridDim : ℝ) := by exact_mod_cast hgpos
    have hra_pos : (0 : ℝ) < Real.rpow ℓ (1 - α) := by linarith [hℓa8]
    have hmono : Real.logb 2 (gridDim : ℝ) ≤ Real.logb 2 (2 * Real.rpow ℓ (1 - α)) :=
      Real.logb_le_logb_of_le (by norm_num) hgposR hgrid2
    have hlogrpow : Real.logb 2 (Real.rpow ℓ (1 - α)) = (1 - α) * Real.logb 2 ℓ := by
      rw [show Real.rpow ℓ (1 - α) = ℓ ^ (1 - α) from rfl, Real.logb, Real.logb,
        Real.log_rpow hℓpos]; ring
    have hsplit : Real.logb 2 (2 * Real.rpow ℓ (1 - α))
        = 1 + (1 - α) * Real.logb 2 ℓ := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt hra_pos), Real.logb_self_eq_one (by norm_num),
        hlogrpow]
    rw [hsplit] at hmono
    have hαle1 : 1 - α ≤ 1 := by linarith
    nlinarith [hmono, hLL1, Real.logb_nonneg (b := 2) (x := ℓ) (by norm_num) hℓ1]

/-- **`(log 2)^{1-α} < 1`** for `α < 1`.  This is the coefficient check for the §9.6 bound on
`log |F|`: its `(log n)^α` term carries coefficient exactly `(log 2)^{1-α}`, which is `< 1`
(since `0 < log 2 < 1` and `0 < 1-α` give `x^t < 1` for `0 < x < 1`, `t > 0`). -/
theorem section96_log2_rpow_one_sub_lt_one {α : ℝ} (hα1 : α < 1) :
    (Real.log 2) ^ (1 - α) < 1 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1mα : 0 < 1 - α := by linarith
  calc (Real.log 2) ^ (1 - α)
      < (1 : ℝ) ^ (1 - α) := Real.rpow_lt_rpow hlog2pos.le hlog2lt1 h1mα
    _ = 1 := Real.one_rpow _

/-- **§9.6 grid alphabet log bound** `log h ≤ (log 2)^{1-α}·(log n)^α + log 2`, from the selector
floor `logb 2 h ≤ ℓ^α + 1` (`ℓ = logb 2 n`, `hGridAlphaLogBound`), for `n ≥ 16`.  This is the only
source of the `(log n)^α` term in the bound on `log |F|`: `log h = log 2 · logb 2 h ≤
log 2·(ℓ^α + 1)`, and `log 2·ℓ^α = log 2·(log n / log 2)^α = (log 2)^{1-α}·(log n)^α`.  The
coefficient `(log 2)^{1-α}` is `< 1` (`section96_log2_rpow_one_sub_lt_one`). -/
theorem section96_log_gridAlpha_le {α : ℝ} {n gridAlpha : ℕ}
    (hn : 16 ≤ n)
    (hga : Real.logb 2 (gridAlpha : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ α + 1) :
    Real.log (gridAlpha : ℝ)
      ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + Real.log 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn1
  have hpa : (Real.log 2) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlog2pos α)
  have hconv : Real.log (gridAlpha : ℝ) = Real.log 2 * Real.logb 2 (gridAlpha : ℝ) :=
    section96_log_eq_log2_mul_logb2 _
  have hℓ : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hrpow_div : (Real.logb 2 (n : ℝ)) ^ α
      = (Real.log (n : ℝ)) ^ α / (Real.log 2) ^ α := by
    rw [hℓ, Real.div_rpow hlogn_pos.le hlog2pos.le]
  have hkey : Real.log 2 * (Real.logb 2 (n : ℝ)) ^ α
      = (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α := by
    rw [hrpow_div, Real.rpow_sub hlog2pos, Real.rpow_one]
    field_simp
  calc Real.log (gridAlpha : ℝ) = Real.log 2 * Real.logb 2 (gridAlpha : ℝ) := hconv
    _ ≤ Real.log 2 * ((Real.logb 2 (n : ℝ)) ^ α + 1) :=
        mul_le_mul_of_nonneg_left hga hlog2pos.le
    _ = Real.log 2 * (Real.logb 2 (n : ℝ)) ^ α + Real.log 2 := by ring
    _ = (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + Real.log 2 := by rw [hkey]

/-- **Base-2 → natural-log floor combinator.**  From a base-2 `logb` bound
`logb 2 M ≤ Kbase · loglog₂ n` (the shape every §9.6 budget lemma outputs) derive the natural-log
bound `log M ≤ Kbase · (1 − log(log 2)) · log(log n)` for `n ≥ 16`.  (Uses `log M = log 2 · logb 2 M`
and `section96_logb2_loglog_le_log_loglog`; `log 2 · ((1−log log2)/log 2) = 1 − log log2`.) -/
theorem section96_log_le_of_logb2_loglog {n M : ℕ} {Kbase : ℝ}
    (hn : 16 ≤ n) (hKbase : 0 ≤ Kbase)
    (hlogb : Real.logb 2 (M : ℝ) ≤ Kbase * Real.logb 2 (Real.logb 2 (n : ℝ))) :
    Real.log (M : ℝ)
      ≤ Kbase * (1 - Real.log (Real.log 2)) * Real.log (Real.log (n : ℝ)) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbridge := section96_logb2_loglog_le_log_loglog hn
  have hconv : Real.log (M : ℝ) = Real.log 2 * Real.logb 2 (M : ℝ) :=
    section96_log_eq_log2_mul_logb2 _
  have h3 : Real.log 2 * (Kbase * (((1 - Real.log (Real.log 2)) / Real.log 2)
        * Real.log (Real.log (n : ℝ))))
      = Kbase * (1 - Real.log (Real.log 2)) * Real.log (Real.log (n : ℝ)) := by
    have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  calc Real.log (M : ℝ) = Real.log 2 * Real.logb 2 (M : ℝ) := hconv
    _ ≤ Real.log 2 * (Kbase * Real.logb 2 (Real.logb 2 (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogb hlog2pos.le
    _ ≤ Real.log 2 * (Kbase * (((1 - Real.log (Real.log 2)) / Real.log 2)
          * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbridge hKbase) hlog2pos.le
    _ = Kbase * (1 - Real.log (Real.log 2)) * Real.log (Real.log (n : ℝ)) := h3

/-- **`max`-tree `+2` log split.**  `log(max a b + 2) ≤ log(a+2) + log(b+2)` for `a b : ℕ`
(`max a b + 2 ≤ a + b + 2 ≤ (a+2)(b+2)`). -/
theorem section96_log_max_add_two_le (a b : ℕ) :
    Real.log ((max a b + 2 : ℕ) : ℝ)
      ≤ Real.log ((a + 2 : ℕ) : ℝ) + Real.log ((b + 2 : ℕ) : ℝ) := by
  have hle : (max a b + 2 : ℕ) ≤ (a + 2) * (b + 2) := by
    have h1 : max a b ≤ a + b := by omega
    nlinarith [h1, Nat.zero_le (a * b)]
  have hpos : (0 : ℝ) < ((max a b + 2 : ℕ) : ℝ) := by positivity
  have ha2 : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) := by positivity
  have hb2 : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) := by positivity
  calc Real.log ((max a b + 2 : ℕ) : ℝ)
      ≤ Real.log (((a + 2) * (b + 2) : ℕ) : ℝ) :=
        Real.log_le_log hpos (by exact_mod_cast hle)
    _ = Real.log ((a + 2 : ℕ) : ℝ) + Real.log ((b + 2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (ne_of_gt ha2) (ne_of_gt hb2)]

/-- **Leaf `+2` log bound.**  `log(M+2) ≤ 2·log 2 + log M` for `M ≥ 1` (`M+2 ≤ 4M`). -/
theorem section96_log_add_two_le_of_one_le {M : ℕ} (hM : 1 ≤ M) :
    Real.log ((M + 2 : ℕ) : ℝ) ≤ 2 * Real.log 2 + Real.log (M : ℝ) := by
  have hle : (M + 2 : ℕ) ≤ 4 * M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc Real.log ((M + 2 : ℕ) : ℝ)
      ≤ Real.log ((4 * M : ℕ) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hle)
    _ = 2 * Real.log 2 + Real.log (M : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by norm_num) (ne_of_gt hMpos),
          show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring

/-- **`errorLogScale → loglog n`** (§9.6 parameter range).  In the §9.6 range
`1/ε ≤ section96TupleScale α n = (logb 2 n)^α`, the stabilized error scale `log(1/ε + 2)`
(`= errorLogScale ε`, since `inverseErrorScale ε = 1/ε`) is `O(loglog n)`: for `n ≥ 16`,
`0 < α`, `0 < ε`,
  `log(1/ε + 2) ≤ (log 3 + α·(1 - log(log 2)))·loglog n`,
with `1 - log(log 2) > 0` (since `log 2 < 1`, so `log(log 2) < 0`).  This converts the
`theorem14_section96DeltaChoice_log_le` and field-budget bounds in `errorLogScale ε` into the pure
`loglog n` form of the Theorem 14 grid facts.  The additive selector floor constants are absorbed
by `loglog n ≥ 1` (`n ≥ 16`). -/
theorem section96_errorLog_le_loglog {α ε : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hn : 16 ≤ n) (hε : 0 < ε)
    (hεS : 1 / ε ≤ section96TupleScale α n) :
    Real.log (1 / ε + 2) ≤
      (Real.log 3 + α * (1 - Real.log (Real.log 2))) * Real.log (Real.log (n : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- `logb 2 n = log n / log 2`, positive and `≥ 1`.
  have hℓ : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hℓpos : 0 < Real.logb 2 (n : ℝ) := by rw [hℓ]; positivity
  have hℓ1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
  -- `S = section96TupleScale α n = (logb 2 n)^α ≥ 1`, and its log.
  have hSdef : section96TupleScale α n = Real.rpow (Real.logb 2 (n : ℝ)) α := by
    rw [section96TupleScale]
    have hℓdef : PCP.logInputSize n = Real.logb 2 (n : ℝ) := by
      show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 (n : ℝ)
      rw [hmax]; rfl
    rw [hℓdef]
  have hSge1 : (1 : ℝ) ≤ section96TupleScale α n := by
    rw [hSdef]; exact Real.one_le_rpow hℓ1 (le_of_lt hα0)
  have hlogrpow : Real.log (Real.rpow (Real.logb 2 (n : ℝ)) α)
      = α * Real.log (Real.logb 2 (n : ℝ)) := Real.log_rpow hℓpos α
  have hlogS : Real.log (section96TupleScale α n)
      = α * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) := by
    rw [hSdef, hlogrpow, hℓ,
      Real.log_div (ne_of_gt hLpos) (ne_of_gt hlog2pos)]
  -- `1/ε + 2 ≤ 3·S`, then take logs.
  have hinvε : 0 < 1 / ε := by positivity
  have hstep : 1 / ε + 2 ≤ 3 * section96TupleScale α n := by nlinarith [hεS, hSge1]
  have hlogchain :
      Real.log (1 / ε + 2)
        ≤ Real.log 3 + α * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) := by
    have h := Real.log_le_log (by positivity) hstep
    rwa [Real.log_mul (by norm_num) (by positivity), hlogS] at h
  -- Close: `(log 3 - α·log(log 2))·(loglog n - 1) ≥ 0` (`loglog n ≥ 1`, `log(log 2) < 0`).
  have hLL1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hc : Real.log (Real.log 2) < 0 := Real.log_neg hlog2pos hlog2lt1
  nlinarith [hlogchain, mul_nonneg (sub_nonneg.mpr hLL1)
    (by nlinarith [hlog3, hα0, hc] :
      (0 : ℝ) ≤ Real.log 3 - α * Real.log (Real.log 2))]

/-- **`b3` grid budget (`4·log Δ ≤ (ov/6)·log R`).**  From the grid Δ-floor log-bound
`log Δ ≤ Kd·loglog n` (`Δ = 2^{O(loglog n)}`, `theorem14DeltaMinT14`) the `b3` budget closes for
`n ≥ n₀`.  Single-term (`P=1, B=0`). -/
theorem section96_b3_budget_grid (Kd : ℝ) (hKd : 0 ≤ Kd) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {Δ : ℕ} {ov logR : ℝ},
      1 ≤ Δ →
      Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log n) →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      ((4 : ℕ) : ℝ) * Real.log (Δ : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := 4 * Kd) (B := 0) 1
    (by linarith) (by norm_num)
  refine ⟨n₀, fun n hn Δ ov logR hΔ1 hΔ hroom => ?_⟩
  have hlogΔ_nonneg : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ1)
  refine h n hn (exp := ((4 : ℕ) : ℝ)) (cap := ((4 : ℕ) : ℝ)) (logBase := Real.log (Δ : ℝ))
    (by norm_num) le_rfl hlogΔ_nonneg ?_ hroom
  rw [pow_one, Real.rpow_zero, mul_one]
  push_cast
  nlinarith [hΔ]

/-- **`b2` grid budget (`2m·log|𝕂| ≤ (ov/6)·log R`).**  From the grid dimension bound
`m ≤ Km·(log n)^{1-α}` (`m = gridDim = Θ((log n)^{1-α})`) and the subfield log-bound
`log|𝕂| ≤ KK·loglog n`, the `b2` budget closes for `n ≥ n₀`.  Single-term (`P=1, B=1-α<1`). -/
theorem section96_b2_budget_grid (Km KK α : ℝ) (hKm : 0 ≤ Km) (hKK : 0 ≤ KK)
    (hα0 : 0 < α) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {m kK : ℕ} {ov logR : ℝ},
      1 ≤ kK →
      (m : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
      Real.log (kK : ℝ) ≤ KK * Real.log (Real.log n) →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      (2 * (m : ℝ)) * Real.log (kK : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := 2 * Km * KK) (B := 1 - α) 1
    (by positivity) (by linarith)
  refine ⟨n₀, fun n hn m kK ov logR hkK1 hm hK hroom => ?_⟩
  have hlogK_nonneg : 0 ≤ Real.log (kK : ℝ) := Real.log_nonneg (by exact_mod_cast hkK1)
  have hMb_nonneg : 0 ≤ Km * (Real.log n) ^ (1 - α) :=
    le_trans (by positivity : (0 : ℝ) ≤ (m : ℝ)) hm
  refine h n hn (exp := 2 * (m : ℝ)) (cap := 2 * (m : ℝ)) (logBase := Real.log (kK : ℝ))
    (by positivity) le_rfl hlogK_nonneg ?_ hroom
  -- domination: 2m·logK ≤ (2·Km·KK)·loglog^1·(logn)^{1-α}
  rw [pow_one]
  have hprod : (m : ℝ) * Real.log (kK : ℝ)
      ≤ (Km * (Real.log n) ^ (1 - α)) * (KK * Real.log (Real.log n)) :=
    mul_le_mul hm hK hlogK_nonneg hMb_nonneg
  nlinarith [hprod]

/-- `1 ≤ log n` for `n ≥ 16` (`log n ≥ log 16 = 4·log 2 > 1`). -/
theorem section96_logn_ge_one_nat {n : ℕ} (hn : 16 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have h16 : (1 : ℝ) ≤ Real.log (16 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9; push_cast; nlinarith [this]
  exact le_trans h16 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-- **`b1` grid budget (`cOuter·log|F| ≤ (ov/6)·log R`).**  From the §9.3 outer-exponent cap
`cOuter ≤ 6 + 6·(Kw·loglog n)` (`w = O(loglog n)`) and the field log-bound
`log|F| ≤ KF·loglog n + (log n)^α`, the `b1` budget closes for `n ≥ n₀`.  The two-term `log|F|` and
the additive `6` are folded into the leading term via `loglog n ≥ 1`, giving a single dominating
term `K·(loglog n)^2·(log n)^α` (`P=2, B=α<1`). -/
theorem section96_b1_budget_grid (Kw KF α : ℝ) (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {fF : ℕ} {cOuter ov logR : ℝ},
      0 ≤ cOuter →
      cOuter ≤ 6 + 6 * (Kw * Real.log (Real.log n)) →
      0 ≤ Real.log (fF : ℝ) →
      Real.log (fF : ℝ) ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      cOuter * Real.log (fF : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := (6 + 6 * Kw) * (KF + 1)) (B := α) 2
    (by positivity) hα1
  refine ⟨max 16 n₀, fun n hn fF cOuter ov logR hc0 hcB hlogF0 hlogFB hroom => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ Real.log (Real.log n) := section96_loglog_ge_one_nat hn16
  have hLα1 : 1 ≤ (Real.log n) ^ α := Real.one_le_rpow (section96_logn_ge_one_nat hn16) hα0.le
  have hLαnn : 0 ≤ (Real.log n) ^ α := by linarith
  have hLnn : 0 ≤ Real.log (Real.log n) := by linarith
  have hKFll : 0 ≤ KF * Real.log (Real.log n) := mul_nonneg hKF hLnn
  -- Fold the coefficient: `cOuter ≤ (6+6Kw)·loglog`.
  have hcoeff : cOuter ≤ (6 + 6 * Kw) * Real.log (Real.log n) := by
    have h6 : (6 : ℝ) ≤ 6 * Real.log (Real.log n) := by nlinarith [hL1]
    nlinarith [hcB, h6]
  -- Fold `log|F|`: `log|F| ≤ (KF+1)·loglog·(logn)^α`.
  have hlogF : Real.log (fF : ℝ) ≤ (KF + 1) * Real.log (Real.log n) * (Real.log n) ^ α := by
    have t1 : KF * Real.log (Real.log n)
        ≤ KF * Real.log (Real.log n) * (Real.log n) ^ α := by
      nlinarith [mul_le_mul_of_nonneg_left hLα1 hKFll]
    have t2 : (Real.log n) ^ α ≤ Real.log (Real.log n) * (Real.log n) ^ α := by
      nlinarith [mul_le_mul_of_nonneg_right hL1 hLαnn]
    nlinarith [hlogFB, t1, t2]
  refine h n hn₀ (exp := cOuter) (cap := cOuter) (logBase := Real.log (fF : ℝ))
    hc0 le_rfl hlogF0 ?_ hroom
  have hbig : cOuter * Real.log (fF : ℝ)
      ≤ ((6 + 6 * Kw) * Real.log (Real.log n))
        * ((KF + 1) * Real.log (Real.log n) * (Real.log n) ^ α) :=
    mul_le_mul hcoeff hlogF hlogF0 (le_trans hc0 hcoeff)
  nlinarith [hbig]

/-- **Poly `b1` grid budget (almost-linear §9.4 inner-arity variant).**  From the §9.4
inner-reader exponent cap `cOuter ≤ Kc·(log n)^{B1}` (`B1 = Q·α`: the §9.4 inner arity
`T(Δ)^4·k ≈ (log n)^{Q·α}` is polylogarithmic, not `O(loglog n)`) and the field log-bound
`log|F| ≤ KF·loglog n + (log n)^α`, the `b1` budget closes for `n ≥ n₀` provided the almost-linear
condition `B1 + α < 1` (i.e. `(Q+1)·α < 1`).  The product is a single dominating term
`K·(loglog n)·(log n)^{B1+α}` (`P=1, B=B1+α<1`).  This is the poly-cap counterpart of
`section96_b1_budget_grid` (whose loglog `cOuter` cap is too weak for the §16 inner reader). -/
theorem section96_b1_budget_grid_poly {Kc KF α B1 : ℝ} (hKc : 0 ≤ Kc) (hKF : 0 ≤ KF)
    (hα0 : 0 < α) (hB1 : 0 ≤ B1) (hsum : B1 + α < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {fF : ℕ} {cOuter ov logR : ℝ},
      0 ≤ cOuter →
      cOuter ≤ Kc * (Real.log n) ^ B1 →
      0 ≤ Real.log (fF : ℝ) →
      Real.log (fF : ℝ) ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      cOuter * Real.log (fF : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := Kc * (KF + 1)) (B := B1 + α) 1
    (by positivity) hsum
  refine ⟨max 16 n₀, fun n hn fF cOuter ov logR hc0 hcB hlogF0 hlogFB hroom => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ Real.log (Real.log n) := section96_loglog_ge_one_nat hn16
  have hLogn1 : 1 ≤ Real.log n := section96_logn_ge_one_nat hn16
  have hLα1 : 1 ≤ (Real.log n) ^ α := Real.one_le_rpow hLogn1 hα0.le
  have hLαnn : 0 ≤ (Real.log n) ^ α := by linarith
  have hLnn : 0 ≤ Real.log (Real.log n) := by linarith
  have hKFll : 0 ≤ KF * Real.log (Real.log n) := mul_nonneg hKF hLnn
  have hcap_nn : 0 ≤ Kc * (Real.log n) ^ B1 := by positivity
  -- Fold `log|F| ≤ (KF+1)·loglog·(logn)^α`.
  have hlogF : Real.log (fF : ℝ) ≤ (KF + 1) * Real.log (Real.log n) * (Real.log n) ^ α := by
    have t1 : KF * Real.log (Real.log n)
        ≤ KF * Real.log (Real.log n) * (Real.log n) ^ α := by
      nlinarith [mul_le_mul_of_nonneg_left hLα1 hKFll]
    have t2 : (Real.log n) ^ α ≤ Real.log (Real.log n) * (Real.log n) ^ α := by
      nlinarith [mul_le_mul_of_nonneg_right hL1 hLαnn]
    nlinarith [hlogFB, t1, t2]
  refine h n hn₀ (exp := cOuter) (cap := Kc * (Real.log n) ^ B1)
    (logBase := Real.log (fF : ℝ)) hc0 hcB hlogF0 ?_ hroom
  -- single-term domination: `cap·log|F| ≤ Kc·(KF+1)·loglog^1·(logn)^{B1+α}`.
  have hcomb : (Real.log n) ^ B1 * (Real.log n) ^ α = (Real.log n) ^ (B1 + α) := by
    rw [← Real.rpow_add (by linarith)]
  have hbig : (Kc * (Real.log n) ^ B1) * Real.log (fF : ℝ)
      ≤ (Kc * (Real.log n) ^ B1)
        * ((KF + 1) * Real.log (Real.log n) * (Real.log n) ^ α) :=
    mul_le_mul_of_nonneg_left hlogF hcap_nn
  rw [pow_one]
  calc (Kc * (Real.log n) ^ B1) * Real.log (fF : ℝ)
      ≤ (Kc * (Real.log n) ^ B1)
        * ((KF + 1) * Real.log (Real.log n) * (Real.log n) ^ α) := hbig
    _ = Kc * (KF + 1) * Real.log (Real.log n) * (Real.log n) ^ (B1 + α) := by
        rw [← hcomb]; ring

/-- **`b4` grid budget (`(w+1)·log|F| ≤ (ov/6)·log R`).**  From the inner tuple-dimension bound
`w ≤ Kw·loglog n` (`w = composition.outer.target.dimension = O(loglog n)`) and the field log-bound
`log|F| ≤ KF·loglog n + (log n)^α`, the `b4` budget closes for `n ≥ n₀`.  Same folding as `b1`,
single dominating term `K·(loglog n)^2·(log n)^α` (`P=2, B=α<1`). -/
theorem section96_b4_budget_grid (Kw KF α : ℝ) (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {fF wexp : ℕ} {ov logR : ℝ},
      (wexp : ℝ) ≤ Kw * Real.log (Real.log n) →
      0 ≤ Real.log (fF : ℝ) →
      Real.log (fF : ℝ) ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      ((wexp + 1 : ℕ) : ℝ) * Real.log (fF : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := (1 + Kw) * (KF + 1)) (B := α) 2
    (by positivity) hα1
  refine ⟨max 16 n₀, fun n hn fF wexp ov logR hw hlogF0 hlogFB hroom => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ Real.log (Real.log n) := section96_loglog_ge_one_nat hn16
  have hLα1 : 1 ≤ (Real.log n) ^ α := Real.one_le_rpow (section96_logn_ge_one_nat hn16) hα0.le
  have hLαnn : 0 ≤ (Real.log n) ^ α := by linarith
  have hLnn : 0 ≤ Real.log (Real.log n) := by linarith
  have hKFll : 0 ≤ KF * Real.log (Real.log n) := mul_nonneg hKF hLnn
  -- Fold the coefficient: `(w+1) ≤ (1+Kw)·loglog`.
  have hcoeff : ((wexp + 1 : ℕ) : ℝ) ≤ (1 + Kw) * Real.log (Real.log n) := by
    have hwcast : ((wexp + 1 : ℕ) : ℝ) = (wexp : ℝ) + 1 := by push_cast; ring
    rw [hwcast]; nlinarith [hw, hL1]
  -- Fold `log|F|`: `log|F| ≤ (KF+1)·loglog·(logn)^α`.
  have hlogF : Real.log (fF : ℝ) ≤ (KF + 1) * Real.log (Real.log n) * (Real.log n) ^ α := by
    have t1 : KF * Real.log (Real.log n)
        ≤ KF * Real.log (Real.log n) * (Real.log n) ^ α := by
      nlinarith [mul_le_mul_of_nonneg_left hLα1 hKFll]
    have t2 : (Real.log n) ^ α ≤ Real.log (Real.log n) * (Real.log n) ^ α := by
      nlinarith [mul_le_mul_of_nonneg_right hL1 hLαnn]
    nlinarith [hlogFB, t1, t2]
  have hc0 : 0 ≤ ((wexp + 1 : ℕ) : ℝ) := by positivity
  refine h n hn₀ (exp := ((wexp + 1 : ℕ) : ℝ)) (cap := ((wexp + 1 : ℕ) : ℝ))
    (logBase := Real.log (fF : ℝ)) hc0 le_rfl hlogF0 ?_ hroom
  have hbig : ((wexp + 1 : ℕ) : ℝ) * Real.log (fF : ℝ)
      ≤ ((1 + Kw) * Real.log (Real.log n))
        * ((KF + 1) * Real.log (Real.log n) * (Real.log n) ^ α) :=
    mul_le_mul hcoeff hlogF hlogF0 (le_trans hc0 hcoeff)
  nlinarith [hbig]

/-- The room conversion `log n / (6·loglog n) ≤ (ov/6)·logR` from the family room relation
`log n / loglog n ≤ ov·logR`. -/
theorem section96_room_le {ov logR : ℝ} {n : ℕ}
    (hroom : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR) :
    Real.log (n : ℝ) / (6 * Real.log (Real.log (n : ℝ))) ≤ (ov / 6) * logR := by
  have h6 : Real.log (n : ℝ) / (6 * Real.log (Real.log (n : ℝ)))
      = Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) / 6 := by
    rw [div_div, mul_comm 6 (Real.log (Real.log (n : ℝ)))]
  rw [h6, show (ov / 6) * logR = ov * logR / 6 from by ring]
  linarith [hroom]

/-- **`b0` grid budget (`m·log|F| ≤ log n + (ov/6)·log R`).**  From the grid near-tightness
`m·log h ≤ log n + tail` (`grid_log_near_tight`, natural-log form) and a single-term loglog
domination of the residual `tail + m·(log|F| − log h) ≤ K·(loglog n)^P·(log n)^B` (`0 ≤ B < 1`,
the excess `tail = O((log n)^{1-α})` and `m·Δ_F = O((log n)^{1-α}·loglog n)`), the dominant `b0`
budget closes for `n ≥ n₀`.  Combines `section96_b0_budget_threshold` with the margin core. -/
theorem section96_b0_budget_grid {B : ℝ} (P : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hB1 : B < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {m : ℕ} {logF logh tail ov logR : ℝ},
      (m : ℝ) * logh ≤ Real.log (n : ℝ) + tail →
      tail + (m : ℝ) * (logF - logh)
        ≤ K * (Real.log (Real.log n)) ^ P * (Real.log n) ^ B →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      (m : ℝ) * logF ≤ Real.log (n : ℝ) + (ov / 6) * logR := by
  obtain ⟨n₀, hmargin⟩ := section96_margin_loglog (K := K) (β := B) P hK hB1
  refine ⟨n₀, fun n hn m logF logh tail ov logR hnear hdom hroom => ?_⟩
  have hmar := hmargin n hn
  have hmarg2 : tail + (m : ℝ) * (logF - logh) ≤ (ov / 6) * logR :=
    le_trans hdom (le_trans hmar (section96_room_le hroom))
  exact section96_b0_budget_threshold hnear hmarg2

/-- **`b5` grid budget (`(cInner·binom(w+e,w))·log|F| + log Δ ≤ (ov/6)·log R`).**  From the bounds
`exp ≤ cap`, `log|F| ≤ logFBd`, `log Δ ≤ logΔBd` and a single-term loglog domination
`cap·logFBd + logΔBd ≤ K·(loglog n)^P·(log n)^B`, the `b5` budget closes for `n ≥ n₀`.

The hypothesis `B < 1` is a real condition here.  Unlike `b1`–`b4`, the `b5` factor carries
`binom(w+e,w) ≤ 2^{w+e} = (log n)^{O(1)}`, with the growth exponent `κ = limsup (w+e)/loglog n`
set by the constant in the §9.3 `target_dimension_bound` existential, which the statement does not
fix.  The consolidated exponent `B` combines `κ` and `α`, and `B < 1` amounts to the numeric
condition `κ + α < 1` (`κ < 3/4` at `α = 1/4`).  The lemma takes `B < 1` as a hypothesis; the
caller must establish it by bounding `κ`. -/
theorem section96_b5_budget_grid {B : ℝ} (P : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hB1 : B < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ {exp cap logF logFBd logΔ logΔBd ov logR : ℝ},
        0 ≤ exp → exp ≤ cap → 0 ≤ logF → logF ≤ logFBd → logΔ ≤ logΔBd →
        cap * logFBd + logΔBd ≤ K * (Real.log (Real.log n)) ^ P * (Real.log n) ^ B →
        Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
        exp * logF + logΔ ≤ (ov / 6) * logR := by
  obtain ⟨n₀, hmargin⟩ := section96_margin_loglog (K := K) (β := B) P hK hB1
  refine ⟨n₀, fun n hn exp cap logF logFBd logΔ logΔBd ov logR he0 hec hF0 hFbd hΔbd hdom hroom =>
    ?_⟩
  have hmar := hmargin n hn
  have hcc : cap * logFBd + logΔBd ≤ Real.log (n : ℝ) / (6 * Real.log (Real.log (n : ℝ))) :=
    le_trans hdom hmar
  have hmargin5 : 6 * (cap * logFBd + logΔBd) ≤ ov * logR := by
    have e6 : (6 : ℝ) * (Real.log (n : ℝ) / (6 * Real.log (Real.log (n : ℝ))))
        = Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      rw [mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (6 : ℝ) ≠ 0)]
    nlinarith [hcc, hroom, e6]
  exact section96_b5_budget_threshold he0 hec hF0 hFbd hΔbd hmargin5

/-- **b5 inner-monomial factor lower bound: the obstruction at `α = 1/4`.**

The §9.3 output has `e = w` (`Lemma93FinalRMRRConstructionOutput.target_dimension_eq_encodingDegree`),
so the b5 inner monomial count is `binom(w+e,w) = centralBinom w ≥ 2^w`
(`two_pow_le_centralBinom`).  With the exact power-reduction lower bound `w ≥ cw·L`
(`target_dimension_ge_powerReduction`, `L = loglog n`, and `cw ≈ 8·α` since the §9.3 dimension is
`4·clog₂((k_in+1)·4·clog₂((k+1)·d+1)+1) ≈ 8·α·loglog n` for the grid `k ≤ ℓ^α`, `d ≈ 2^{ℓ^α}·m`),
the binom is lower-bounded by `2^{cw·L}`.  Hence the b5 size factor `|F|^{cInner·binom}` carries an
exponent `≥ 2^{cw·loglog n} = (log₂ n)^{cw}`, i.e. the binom-growth exponent `κ ≥ cw ≈ 8·α`.

At `α = 1/4` this gives `κ ≥ 2 ≥ 3/4`, so the b5 condition `κ + α < 1` fails: the inner
monomial-count factor `|F|^{binom}` is `2^{(log n)^{≥2.25}}` (quasi-polynomial), not `n^{1+o(1)}`.
So b5 does not close at `α = 1/4`; the condition holds only for `α < 1/17` (where
`κ + α ≤ 16·α + α = 17·α < 1`).  The upper bound `binom ≤ 2^{w+e}` gives the matching
`κ ≤ 16·α`, so `κ ∈ [8·α, 16·α] = [2, 4]` at `α = 1/4`. -/
theorem section96_b5_binom_factor_lower {w binom : ℕ} {cw L : ℝ}
    (hwL : cw * L ≤ (w : ℝ)) (hbinom : 2 ^ w ≤ binom) :
    (2 : ℝ) ^ (cw * L) ≤ (binom : ℝ) := by
  have h1 : (2 : ℝ) ^ (cw * L) ≤ (2 : ℝ) ^ (w : ℝ) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hwL
  have h2 : (2 : ℝ) ^ (w : ℝ) = ((2 ^ w : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; ring
  have h3 : ((2 ^ w : ℕ) : ℝ) ≤ (binom : ℝ) := by exact_mod_cast hbinom
  rw [h2] at h1; linarith

/-- **The b5 condition fails at `α = 1/4` (binom-growth exponent `κ ≥ 2`).**

Numeric corollary of `section96_b5_binom_factor_lower`: once the binom-growth exponent
satisfies `κ ≥ 2` (forced by `κ ≥ 8·α = 2` at `α = 1/4`), the b5 condition `κ + α < 1` cannot
hold.  So the b5 (inner monomial-count) budget does not close at `α = 1/4`. -/
theorem section96_b5_gate_violated_quarter {κ : ℝ} (hκ : (2 : ℝ) ≤ κ) :
    ¬ (κ + (1 / 4 : ℝ) < 1) := by
  intro h; linarith

/-- **The family-dependent grid exponent `α := 1/(Cκ+2)` lies in `(0,1)` (and `≤ 1/2`).**

The b5-closing grid exponent is not a fixed rational: the binom-growth exponent upper bound
`κ ≤ Cκ·α` carries `Cκ = O(log₂(4·(Ct+1)))` with `Ct` the family's `T_theta_linear` upper
linear constant (the `12·(log₂(4(Ct+1))+2)·…` factor in `target_dimension_bound`).
Since `T_theta_linear : ∃ c C, …` is an existential per family, `Cκ` is family-dependent,
so `α` must be chosen per family.  This lemma records that the natural choice `α = 1/(Cκ+2)` is a
legal grid exponent (`0 < α < 1`); strict `α < 1/2` follows once `0 < Cκ` (true for the
concrete `Cκ ≥ 48·(log₂4+2) = 192 > 0`, see `section96_familyAlpha_lt_half`). -/
theorem section96_familyAlpha_mem {Cκ : ℝ} (hCκ : 0 ≤ Cκ) :
    0 < 1 / (Cκ + 2) ∧ 1 / (Cκ + 2) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

/-- **`α := 1/(Cκ+2) < 1/2` whenever `0 < Cκ`**, as required by the hypothesis `α < 1/2` of
the §9.6 parameter range. -/
theorem section96_familyAlpha_lt_half {Cκ : ℝ} (hCκ : 0 < Cκ) :
    1 / (Cκ + 2) < 1 / 2 := by
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- **The b5 condition `κ + α < 1` holds at the family exponent `α := 1/(Cκ+2)`.**

This is the affirmative counterpart of `section96_b5_gate_violated_quarter`.  Given the
binom-growth upper bound `κ ≤ Cκ·α` (from `binom(2w,w) ≤ 4^w`, `w ≤ Kw·loglog n`, so
`κ = 2w/loglog n ≤ 2·Kw ≤ Cκ·α` with `Cκ = O(log₂(4(Ct+1)))` family-dependent), choosing
`α = 1/(Cκ+2)` forces `κ + α ≤ (Cκ+1)·α = (Cκ+1)/(Cκ+2) < 1`.  So the §9.6 b5 size-monomial budget
`|F|^{cInner·binom(2w,w)}·Δ ≤ R^{b5}` closes, i.e. the size is almost-linear at this `α`: the
condition that fails at `α = 1/4` (`κ ≥ 8·(1/4) = 2`) is met once `α` is taken small enough,
depending on the family. -/
theorem section96_b5_gate_closes_familyAlpha {κ Cκ α : ℝ}
    (hCκ : 0 ≤ Cκ) (hα : α = 1 / (Cκ + 2)) (hκ : κ ≤ Cκ * α) :
    κ + α < 1 := by
  have hd : (0 : ℝ) < Cκ + 2 := by linarith
  have hαpos : 0 < α := by rw [hα]; positivity
  -- `α·(Cκ+2) = 1`, hence `Cκ·α = 1 - 2·α` and `(Cκ+1)·α = 1 - α`.
  have hαd : α * (Cκ + 2) = 1 := by rw [hα]; field_simp
  have hkey : (Cκ + 1) * α = 1 - α := by nlinarith [hαd]
  -- `κ + α ≤ (Cκ+1)·α = 1 - α < 1`.
  nlinarith [hκ, hkey, hαpos]

/-- **§9.6 six-budget grid assembly (`b0..b5` conjunction from the grid `log`-facts).**

Feeding the six grid budget lemmas (`section96_bᵢ_budget_grid`) into `section96_sixFactorBudget`,
this produces the `b0..b5` existential conjunction (with `∑bᵢ ≤ ov` and the six per-factor
`R`-power bounds) in the shape used by `theorem14_almostLinearSize_grid_residual`, taking only the
§9.6 grid `log`-facts as explicit hypotheses:

* the family grid constants `Kw, KF, KK, Kd, Km` (with `0 ≤ ·`), the alphabet-power exponent
  `0 < α < 1`, and the two residual-domination data `(P0,K0,B0)`, `(P5,K5,B5)` with `Bᵢ < 1`
  (for `b5`, `B5 < 1` is the condition `κ + α < 1`, taken as a hypothesis; see
  `section96_b5_budget_grid`);
* per-instance, the abstract base `R > 1` and overhead `ov ≥ 0`, the floor positivity
  `1 ≤ fF, kK, Δ` and exponent positivity `0 ≤ cOuter, cInner, binomExp`, the size-room relation
  `log n / loglog n ≤ ov · log R`, the grid near-tightness `m·logh ≤ log n + tail` with its residual
  domination, and the §9.6-selector `loglog n`/`(log n)^{·}` bounds on `log|F|, log|𝕂|, log Δ, m, w`
  and the `b5` cap/field/Δ bounds.

The only asymptotic fact (`section96_margin_loglog`) is used inside each `bᵢ` budget.  The
threshold `n₀` is the `max` of the six per-budget thresholds (and `1`).  To apply the lemma one
must supply the listed `loglog`-facts from `Section96SelectedGridParametersFor` and the `b5`
condition `B5 < 1`. -/
theorem section96_sixBudget_grid_assembled
    (Kw KF KK Kd Km α : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (hα0 : 0 < α) (hα1 : α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ {fF kK Δ m wexp : ℕ}
        {R ov cOuter cInner binomExp logh tail cap5 logFBd logΔBd : ℝ},
        1 < R → 0 ≤ ov →
        1 ≤ fF → 1 ≤ kK → 1 ≤ Δ →
        0 ≤ cOuter → 0 ≤ cInner → 0 ≤ binomExp →
        Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * Real.log R →
        (m : ℝ) * logh ≤ Real.log (n : ℝ) + tail →
        tail + (m : ℝ) * (Real.log (fF : ℝ) - logh)
          ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
        cOuter ≤ 6 + 6 * (Kw * Real.log (Real.log n)) →
        Real.log (fF : ℝ) ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
        (wexp : ℝ) ≤ Kw * Real.log (Real.log n) →
        (m : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
        Real.log (kK : ℝ) ≤ KK * Real.log (Real.log n) →
        Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log n) →
        cInner * binomExp ≤ cap5 →
        Real.log (fF : ℝ) ≤ logFBd →
        Real.log (Δ : ℝ) ≤ logΔBd →
        cap5 * logFBd + logΔBd ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
        ∃ b0 b1 b2 b3 b4 b5 : ℝ,
          b0 + b1 + b2 + b3 + b4 + b5 ≤ ov ∧
          ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow R b0 ∧
          Real.rpow (fF : ℝ) cOuter ≤ Real.rpow R b1 ∧
          Real.rpow (kK : ℝ) (2 * (m : ℝ)) ≤ Real.rpow R b2 ∧
          ((Δ : ℝ) ^ (4 : ℕ)) ≤ Real.rpow R b3 ∧
          ((fF : ℝ) ^ (wexp + 1)) ≤ Real.rpow R b4 ∧
          Real.rpow (fF : ℝ) (cInner * binomExp) * (Δ : ℝ) ≤ Real.rpow R b5 := by
  obtain ⟨nb0, h0⟩ := section96_b0_budget_grid P0 hK0 hB0
  obtain ⟨nb1, h1⟩ := section96_b1_budget_grid Kw KF α hKw hKF hα0 hα1
  obtain ⟨nb2, h2⟩ := section96_b2_budget_grid Km KK α hKm hKK hα0
  obtain ⟨nb3, h3⟩ := section96_b3_budget_grid Kd hKd
  obtain ⟨nb4, h4⟩ := section96_b4_budget_grid Kw KF α hKw hKF hα0 hα1
  obtain ⟨nb5, h5⟩ := section96_b5_budget_grid P5 hK5 hB5
  refine ⟨max nb0 (max nb1 (max nb2 (max nb3 (max nb4 (max nb5 1))))), fun n hn => ?_⟩
  intro fF kK Δ m wexp R ov cOuter cInner binomExp logh tail cap5 logFBd logΔBd
    hR hov hfF hkK hΔ hcO hcI hbinom hroom hnear hb0dom hcOcap hlogFB hw hm hlogK hlogΔ
    hcap5 hFbd hΔbd hb5dom
  obtain ⟨hn0, hr⟩ := Nat.max_le.mp hn
  obtain ⟨hn1, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn2, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn3, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn4, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn5, hn1le⟩ := Nat.max_le.mp hr
  have hlogF0 : 0 ≤ Real.log (fF : ℝ) := Real.log_nonneg (by exact_mod_cast hfF)
  have hlog0 := h0 n hn0 hnear hb0dom hroom
  have hlog1 := h1 n hn1 hcO hcOcap hlogF0 hlogFB hroom
  have hlog2 := h2 n hn2 hkK hm hlogK hroom
  have hlog3 := h3 n hn3 hΔ hlogΔ hroom
  have hlog4 := h4 n hn4 hw hlogF0 hlogFB hroom
  have hexp5nn : 0 ≤ cInner * binomExp := mul_nonneg hcI hbinom
  have hlog5 := h5 n hn5 hexp5nn hcap5 hlogF0 hFbd hΔbd hb5dom hroom
  exact section96_sixFactorBudget hfF hkK hΔ hR n hn1le hlog0 hlog1 hlog2 hlog3 hlog4 hlog5

/-- **Poly-`b1` six-factor grid assembler.**  Identical to `section96_sixBudget_grid_assembled`
except that the `b1` (outer field-power) cap has the almost-linear polylogarithmic form
`cOuter ≤ Kc·(log n)^{B1}` (via `section96_b1_budget_grid_poly`, under `B1 + α < 1`) instead of the
`loglog` form.  Used when the `b1` exponent `cOuter` is the §18 inner arity
`≈ T(Δ)^4·k ≈ (log n)^{Q·α}`, which is polylogarithmic rather than `O(loglog n)`. -/
theorem section96_sixBudget_grid_assembled_polyB1
    (Kw KF KK Kd Km α : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (hα0 : 0 < α) (hα1 : α < 1)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1 : 0 ≤ B1) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ {fF kK Δ m wexp : ℕ}
        {R ov cOuter cInner binomExp logh tail cap5 logFBd logΔBd : ℝ},
        1 < R → 0 ≤ ov →
        1 ≤ fF → 1 ≤ kK → 1 ≤ Δ →
        0 ≤ cOuter → 0 ≤ cInner → 0 ≤ binomExp →
        Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * Real.log R →
        (m : ℝ) * logh ≤ Real.log (n : ℝ) + tail →
        tail + (m : ℝ) * (Real.log (fF : ℝ) - logh)
          ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
        cOuter ≤ Kc * (Real.log n) ^ B1 →
        Real.log (fF : ℝ) ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
        (wexp : ℝ) ≤ Kw * Real.log (Real.log n) →
        (m : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
        Real.log (kK : ℝ) ≤ KK * Real.log (Real.log n) →
        Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log n) →
        cInner * binomExp ≤ cap5 →
        Real.log (fF : ℝ) ≤ logFBd →
        Real.log (Δ : ℝ) ≤ logΔBd →
        cap5 * logFBd + logΔBd ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
        ∃ b0 b1 b2 b3 b4 b5 : ℝ,
          b0 + b1 + b2 + b3 + b4 + b5 ≤ ov ∧
          ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow R b0 ∧
          Real.rpow (fF : ℝ) cOuter ≤ Real.rpow R b1 ∧
          Real.rpow (kK : ℝ) (2 * (m : ℝ)) ≤ Real.rpow R b2 ∧
          ((Δ : ℝ) ^ (4 : ℕ)) ≤ Real.rpow R b3 ∧
          ((fF : ℝ) ^ (wexp + 1)) ≤ Real.rpow R b4 ∧
          Real.rpow (fF : ℝ) (cInner * binomExp) * (Δ : ℝ) ≤ Real.rpow R b5 := by
  obtain ⟨nb0, h0⟩ := section96_b0_budget_grid P0 hK0 hB0
  obtain ⟨nb1, h1⟩ := section96_b1_budget_grid_poly hKc hKF hα0 hB1 hB1sum
  obtain ⟨nb2, h2⟩ := section96_b2_budget_grid Km KK α hKm hKK hα0
  obtain ⟨nb3, h3⟩ := section96_b3_budget_grid Kd hKd
  obtain ⟨nb4, h4⟩ := section96_b4_budget_grid Kw KF α hKw hKF hα0 hα1
  obtain ⟨nb5, h5⟩ := section96_b5_budget_grid P5 hK5 hB5
  refine ⟨max nb0 (max nb1 (max nb2 (max nb3 (max nb4 (max nb5 1))))), fun n hn => ?_⟩
  intro fF kK Δ m wexp R ov cOuter cInner binomExp logh tail cap5 logFBd logΔBd
    hR hov hfF hkK hΔ hcO hcI hbinom hroom hnear hb0dom hcOcap hlogFB hw hm hlogK hlogΔ
    hcap5 hFbd hΔbd hb5dom
  obtain ⟨hn0, hr⟩ := Nat.max_le.mp hn
  obtain ⟨hn1, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn2, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn3, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn4, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn5, hn1le⟩ := Nat.max_le.mp hr
  have hlogF0 : 0 ≤ Real.log (fF : ℝ) := Real.log_nonneg (by exact_mod_cast hfF)
  have hlog0 := h0 n hn0 hnear hb0dom hroom
  have hlog1 := h1 n hn1 hcO hcOcap hlogF0 hlogFB hroom
  have hlog2 := h2 n hn2 hkK hm hlogK hroom
  have hlog3 := h3 n hn3 hΔ hlogΔ hroom
  have hlog4 := h4 n hn4 hw hlogF0 hlogFB hroom
  have hexp5nn : 0 ≤ cInner * binomExp := mul_nonneg hcI hbinom
  have hlog5 := h5 n hn5 hexp5nn hcap5 hlogF0 hFbd hΔbd hb5dom hroom
  exact section96_sixFactorBudget hfF hkK hΔ hR n hn1le hlog0 hlog1 hlog2 hlog3 hlog4 hlog5

/-! ### §9.6 max-of-logs helpers for the bound on `log |F|`

The §9.6 `fieldBound` is a deep binary `max`-tree of leaves, each of degree `≤ 1` in the
decoding degree `d'` (hence carrying at most one `log d'`, the only `(log n)^α` source).  To keep
the final `(log n)^α` coefficient at `(log 2)^{1-α} < 1` (rather than summed across leaves), the
tree is reduced by max-of-logs, `log(max a b + c) ≤ B` from `log(a+c) ≤ B` and `log(b+c) ≤ B`, and
never by splitting the sum.  Since `Real.log` is monotone and `max a b` is `a` or `b`, each
combinator is a two-case split. -/

/-- **Max-of-logs (plain).**  `log(max a b) ≤ B` from `log a ≤ B` and `log b ≤ B`. -/
theorem section96_log_max_le {a b : ℕ} {B : ℝ}
    (ha : Real.log (a : ℝ) ≤ B) (hb : Real.log (b : ℝ) ≤ B) :
    Real.log ((max a b : ℕ) : ℝ) ≤ B := by
  rcases le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

/-- **Max-of-logs (`+2`).**  `log(max a b + 2) ≤ B` from `log(a+2) ≤ B` and `log(b+2) ≤ B`. -/
theorem section96_log_add_two_max_le {a b : ℕ} {B : ℝ}
    (ha : Real.log ((a + 2 : ℕ) : ℝ) ≤ B) (hb : Real.log ((b + 2 : ℕ) : ℝ) ≤ B) :
    Real.log ((max a b + 2 : ℕ) : ℝ) ≤ B := by
  rcases le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

/-- **`clog 2 X ≤ logb 2 X + 1`** (real) for `X ≥ 2`.  From `2^(clog 2 X - 1) < X`
(`Nat.pow_pred_clog_lt_self`): `clog 2 X - 1 < logb 2 X`, hence `clog 2 X ≤ logb 2 X + 1`. -/
theorem section96_clog_le_logb {X : ℕ} (hX : 2 ≤ X) :
    ((Nat.clog 2 X : ℕ) : ℝ) ≤ Real.logb 2 (X : ℝ) + 1 := by
  have hX1 : 1 < X := by omega
  have hc1 : 1 ≤ Nat.clog 2 X := Nat.clog_pos (by norm_num) hX1
  have hlt : 2 ^ (Nat.clog 2 X - 1) < X := Nat.pow_pred_clog_lt_self 2 hX1
  have hltR : (2 : ℝ) ^ (Nat.clog 2 X - 1) < (X : ℝ) := by exact_mod_cast hlt
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  -- `logb 2 (2^(c-1)) = c-1 < logb 2 X`.
  have hlogb : ((Nat.clog 2 X - 1 : ℕ) : ℝ) < Real.logb 2 (X : ℝ) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hltR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hcast : ((Nat.clog 2 X - 1 : ℕ) : ℝ) = (Nat.clog 2 X : ℝ) - 1 := by
    rw [Nat.cast_sub hc1]; norm_num
  rw [hcast] at hlogb; linarith

/-- **Atom `log`-budget from a linear-in-`log n` bound.**  If `1 ≤ x` and `(x:ℝ) ≤ C·log n` with
`1 ≤ C` and `n ≥ 16`, then `log x ≤ (log C + 1)·loglog n`.  Every polylogarithmic atom of the §9.6
`fieldBound` (`k+1`, `clog₂(...)`, `innerDim`, `logNatSize(...)`, `j+1`) is `≤ C·log n`, so its log
folds into the `loglog n` envelope (the `+1` absorbs `loglog n` itself via `loglog n ≥ 1`). -/
theorem section96_log_le_loglog_of_le_const_mul_log {n x : ℕ} {C : ℝ}
    (hn : 16 ≤ n) (hC : 1 ≤ C) (hx1 : 1 ≤ x)
    (hx : (x : ℝ) ≤ C * Real.log (n : ℝ)) :
    Real.log (x : ℝ) ≤ (Real.log C + 1) * Real.log (Real.log (n : ℝ)) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hx1
  have hLpos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC
  have hlogC : (0 : ℝ) ≤ Real.log C := Real.log_nonneg hC
  have hLL1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn
  calc Real.log (x : ℝ)
      ≤ Real.log (C * Real.log (n : ℝ)) := Real.log_le_log hxpos hx
    _ = Real.log C + Real.log (Real.log (n : ℝ)) :=
        Real.log_mul (ne_of_gt hCpos) (ne_of_gt hLpos)
    _ ≤ (Real.log C + 1) * Real.log (Real.log (n : ℝ)) := by nlinarith [hlogC, hLL1]

set_option maxHeartbeats 800000 in
/-- **§9.6 grid decoding degree log bound.**  `log(section96GridDecodingDegree k j d Δ)`
(`d = gridEncDeg = m·(h−1)`, `j = k + T Δ`) is bounded by the same `(log 2)^{1-α}·(log n)^α` term as
`log d` (the only `(log n)^α` source: every one of the six `max`-leaves is degree-`1` in `d`, hence
carries at most one `log d`) plus an `O(loglog n)` tail.  The `(log n)^α` term enters only through
the supplied `hlogd` bound on `log d`; all polylog atoms (`k+1`, `Δ+1`, `j+1`, `clog₂(d+2)`,
`innerDim`, `clog₂((j+1)innerDim+1)`, `logNatSize` factors) fold into `loglog n` via the uniform
atom budget `Ca`.  The six leaves are reduced by max-of-logs (`section96_log_max_le`), so the
`(log 2)^{1-α}` coefficient is not summed across leaves. -/
theorem section96_log_decodingDegree_le_scaled {α Cdim Ca S : ℝ} {n k j d Δ : ℕ}
    (hS1 : 1 ≤ S) (hd1 : 1 ≤ d) (hCa : 0 ≤ Ca)
    (hlogd : Real.log (d : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + Cdim * S)
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA2 : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA3 : Real.log ((j + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA4 : Real.log ((Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA5 : Real.log ((section96GridInnerDim k d : ℕ) : ℝ) ≤ Ca * S)
    (hA6 : Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1 : ℕ) : ℝ)
        ≤ Ca * S)
    (hA7 : Real.log (PCP.logNatSize ((k + 1) * d)) ≤ Ca * S)
    (hA8 : Real.log (PCP.logNatSize ((j + 1) * section96GridInnerDim k d))
        ≤ Ca * S) :
    Real.log ((section96GridDecodingDegree k j d Δ : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (Cdim + 12 * Ca + Real.log 24) * S := by
  have hLL1 : (1 : ℝ) ≤ S := hS1
  have hLL0 : (0 : ℝ) ≤ S := le_trans (by norm_num) hLL1
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
  have hPd1 : 1 ≤ (k + 1) * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPdpos : (0 : ℝ) < (((k + 1) * d : ℕ) : ℝ) := by exact_mod_cast hPd1
  have hlog24nn : (0 : ℝ) ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have hlog4_24 : Real.log 4 ≤ Real.log 24 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog24LL : Real.log 24 ≤ Real.log 24 * S :=
    le_mul_of_one_le_right hlog24nn hLL1
  have h2_12 : Real.log 2 + Real.log 12 = Real.log 24 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  -- The shared `(log 2)^{1-α}·(log n)^α` head and its expanded tail (for `linarith`).
  have hCdexp : (Cdim + 12 * Ca + Real.log 24) * S
      = Cdim * S + 12 * (Ca * S)
        + Real.log 24 * S := by ring
  -- `1 ≤ logNatSize` is false in general, but `log2 ≤ logNatSize` (stabilized at 2).
  have hlnsPd_pos : (0 : ℝ) < PCP.logNatSize ((k + 1) * d) := by
    unfold PCP.logNatSize
    apply Real.log_pos
    have h2 : (2 : ℕ) ≤ Nat.max ((k + 1) * d) 2 := le_max_right _ _
    have : (2 : ℝ) ≤ ((Nat.max ((k + 1) * d) 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hlnsJI_pos : (0 : ℝ) < PCP.logNatSize ((j + 1) * section96GridInnerDim k d) := by
    unfold PCP.logNatSize
    apply Real.log_pos
    have h2 : (2 : ℕ) ≤ Nat.max ((j + 1) * section96GridInnerDim k d) 2 := le_max_right _ _
    have : (2 : ℝ) ≤ ((Nat.max ((j + 1) * section96GridInnerDim k d) 2 : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hlnsPd_ge : Real.log 2 ≤ PCP.logNatSize ((k + 1) * d) := by
    unfold PCP.logNatSize
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (le_max_right _ _))
  have hlnsJI_ge : Real.log 2 ≤ PCP.logNatSize ((j + 1) * section96GridInnerDim k d) := by
    unfold PCP.logNatSize
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (le_max_right _ _))
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hCaLL0 : (0 : ℝ) ≤ Ca * S := mul_nonneg hCa hLL0
  have h24LL0 : (0 : ℝ) ≤ Real.log 24 * S := mul_nonneg hlog24nn hLL0
  have hID1 : 1 ≤ section96GridInnerDim k d := by
    unfold section96GridInnerDim
    have : 1 ≤ Nat.clog 2 ((k + 1) * d + 1) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hIDpos : (0 : ℝ) < ((section96GridInnerDim k d : ℕ) : ℝ) := by exact_mod_cast hID1
  -- Shared `log`-of-product splits (kept in nat-cast form for the atom hypotheses).
  have hsplitPd : Real.log (((k + 1) * d : ℕ) : ℝ)
      = Real.log ((k + 1 : ℕ) : ℝ) + Real.log (d : ℝ) := by
    rw [Nat.cast_mul]; exact Real.log_mul (by positivity) (ne_of_gt hdR)
  have hsplitJI : Real.log (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
      = Real.log ((j + 1 : ℕ) : ℝ) + Real.log ((section96GridInnerDim k d : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact Real.log_mul (by positivity) (ne_of_gt hIDpos)
  -- ===== Leaf T1: d·(1+k+clog₂(d+2)+Δ)^4 =====
  have hT1 : Real.log ((d * (1 + k + Nat.clog 2 (d + 2) + Δ) ^ 4 : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (Cdim + 12 * Ca + Real.log 24) * S := by
    have hbase : 1 + k + Nat.clog 2 (d + 2) + Δ ≤
        (k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) := by
      nlinarith [Nat.zero_le (k * Nat.clog 2 (d + 2)), Nat.zero_le (k * Δ),
        Nat.zero_le (Nat.clog 2 (d + 2) * Δ), Nat.zero_le (k * Nat.clog 2 (d + 2) * Δ)]
    have hbpos : (0 : ℝ) < ((1 + k + Nat.clog 2 (d + 2) + Δ : ℕ) : ℝ) := by
      have : 0 < 1 + k + Nat.clog 2 (d + 2) + Δ := by omega
      exact_mod_cast this
    have hbR : ((1 + k + Nat.clog 2 (d + 2) + Δ : ℕ) : ℝ) ≤
        (((k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) : ℕ) : ℝ) := by exact_mod_cast hbase
    have hinner_eq :
        Real.log (((k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) : ℕ) : ℝ)
          = Real.log ((k + 1 : ℕ) : ℝ) + Real.log ((Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ)
            + Real.log ((Δ + 1 : ℕ) : ℝ) := by
      have hcast : (((k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) : ℕ) : ℝ)
          = ((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ) * ((Δ + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hinner : Real.log ((1 + k + Nat.clog 2 (d + 2) + Δ : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) + Real.log ((Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ)
          + Real.log ((Δ + 1 : ℕ) : ℝ) :=
      le_trans (Real.log_le_log hbpos hbR) (le_of_eq hinner_eq)
    have h1cast : ((d * (1 + k + Nat.clog 2 (d + 2) + Δ) ^ 4 : ℕ) : ℝ)
        = (d : ℝ) * ((1 + k + Nat.clog 2 (d + 2) + Δ : ℕ) : ℝ) ^ 4 := by push_cast; ring
    rw [h1cast, Real.log_mul (ne_of_gt hdR) (pow_pos hbpos 4).ne', Real.log_pow]
    simp only [Nat.cast_ofNat]
    rw [hCdexp]
    linarith [hlogd, hinner, hA1, hA4, hA2, hCaLL0, h24LL0]
  -- ===== Leaf T2: (k+1)·d =====
  have hT2 : Real.log (((k + 1) * d : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (Cdim + 12 * Ca + Real.log 24) * S := by
    rw [hsplitPd, hCdexp]
    linarith [hlogd, hA1, hCaLL0, h24LL0]
  -- ===== Leaf T3: innerDim·(k+1)·d =====
  have hT3 : Real.log (((4 * Nat.clog 2 ((k + 1) * d + 1)) * ((k + 1) * d) : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (Cdim + 12 * Ca + Real.log 24) * S := by
    have hID : 4 * Nat.clog 2 ((k + 1) * d + 1) = section96GridInnerDim k d := rfl
    rw [hID, Nat.cast_mul, Real.log_mul (ne_of_gt hIDpos) (ne_of_gt hPdpos), hsplitPd, hCdexp]
    linarith [hlogd, hA5, hA1, hCaLL0, h24LL0]
  -- ===== Leaf T4: ⌈12·(k+1)d·logNatSize((k+1)d)⌉ =====
  have hT4 : Real.log ((Nat.ceil ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) *
        PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (Cdim + 12 * Ca + Real.log 24) * S := by
    set x4 : ℝ := (12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d) with hx4
    have hPdR : (1 : ℝ) ≤ (((k + 1) * d : ℕ) : ℝ) := by exact_mod_cast hPd1
    have hx4_1 : (1 : ℝ) ≤ x4 := by
      rw [hx4]
      nlinarith [hPdR, hlnsPd_ge, hlog2gt, hlnsPd_pos,
        mul_nonneg (sub_nonneg.mpr hPdR) hlnsPd_pos.le]
    have hx4_pos : (0 : ℝ) < x4 := lt_of_lt_of_le one_pos hx4_1
    have hceil_lt : ((⌈x4⌉₊ : ℕ) : ℝ) < x4 + 1 := Nat.ceil_lt_add_one (le_of_lt hx4_pos)
    have hceil_le : ((⌈x4⌉₊ : ℕ) : ℝ) ≤ 2 * x4 := by linarith [hceil_lt, hx4_1]
    have hceil_pos : (0 : ℝ) < ((⌈x4⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈x4⌉₊ := Nat.ceil_pos.mpr hx4_pos
      exact_mod_cast this
    have hlogx4 : Real.log x4 = Real.log 12 + (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (d : ℝ))
        + Real.log (PCP.logNatSize ((k + 1) * d)) := by
      rw [hx4, Real.log_mul (mul_pos (by norm_num) hPdpos).ne' (ne_of_gt hlnsPd_pos),
        Real.log_mul (by norm_num) (ne_of_gt hPdpos), hsplitPd]
    have hstep : Real.log ((⌈x4⌉₊ : ℕ) : ℝ) ≤ Real.log 2 + Real.log x4 := by
      calc Real.log ((⌈x4⌉₊ : ℕ) : ℝ)
          ≤ Real.log (2 * x4) := Real.log_le_log hceil_pos hceil_le
        _ = Real.log 2 + Real.log x4 := Real.log_mul (by norm_num) (ne_of_gt hx4_pos)
    rw [hCdexp]
    linarith [hstep, hlogx4, hlogd, hA1, hA7, hlog24LL, h2_12, hCaLL0]
  -- ===== Leaf T5: (k+1)d·⌈12·(j+1)innerDim·logNatSize((j+1)innerDim)⌉ =====
  have hT5 : Real.log (((k + 1) * d * Nat.ceil ((12 : ℝ) *
        (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) *
        PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (Cdim + 12 * Ca + Real.log 24) * S := by
    set y : ℝ := (12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) *
        PCP.logNatSize ((j + 1) * section96GridInnerDim k d) with hy
    have hJI1 : 1 ≤ (j + 1) * section96GridInnerDim k d := Nat.mul_pos (Nat.succ_pos j) hID1
    have hJIpos : (0 : ℝ) < (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) := by
      exact_mod_cast hJI1
    have hJIR : (1 : ℝ) ≤ (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) := by
      exact_mod_cast hJI1
    have hy1 : (1 : ℝ) ≤ y := by
      rw [hy]
      nlinarith [hJIR, hlnsJI_ge, hlog2gt, hlnsJI_pos,
        mul_nonneg (sub_nonneg.mpr hJIR) hlnsJI_pos.le]
    have hy_pos : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy1
    have hceil_lt : ((⌈y⌉₊ : ℕ) : ℝ) < y + 1 := Nat.ceil_lt_add_one (le_of_lt hy_pos)
    have hceil_le : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by linarith [hceil_lt, hy1]
    have hceil_pos : (0 : ℝ) < ((⌈y⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy_pos
      exact_mod_cast this
    have hlogy : Real.log y = Real.log 12
        + (Real.log ((j + 1 : ℕ) : ℝ) + Real.log ((section96GridInnerDim k d : ℕ) : ℝ))
        + Real.log (PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) := by
      rw [hy, Real.log_mul (mul_pos (by norm_num) hJIpos).ne' (ne_of_gt hlnsJI_pos),
        Real.log_mul (by norm_num) (ne_of_gt hJIpos), hsplitJI]
    have hstep : Real.log ((⌈y⌉₊ : ℕ) : ℝ) ≤ Real.log 2 + Real.log y := by
      calc Real.log ((⌈y⌉₊ : ℕ) : ℝ)
          ≤ Real.log (2 * y) := Real.log_le_log hceil_pos hceil_le
        _ = Real.log 2 + Real.log y := Real.log_mul (by norm_num) (ne_of_gt hy_pos)
    clear_value y
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hPdpos) (ne_of_gt hceil_pos), hsplitPd, hCdexp]
    set IDlog : ℝ := Real.log ((section96GridInnerDim k d : ℕ) : ℝ)
    set LNSlog : ℝ := Real.log (PCP.logNatSize ((j + 1) * section96GridInnerDim k d))
    clear_value IDlog LNSlog
    linarith [hstep, hlogy, hlogd, hA1, hA3, hA5, hA8, hlog24LL, h2_12, hCaLL0]
  -- ===== Leaf T6: (k+1)d·(4·clog₂((j+1)innerDim+1))·((j+1)innerDim) =====
  have hT6 : Real.log (((k + 1) * d *
        ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
          ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (Cdim + 12 * Ca + Real.log 24) * S := by
    have hJI1 : 1 ≤ (j + 1) * section96GridInnerDim k d := Nat.mul_pos (Nat.succ_pos j) hID1
    have hJIpos : (0 : ℝ) < (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) := by
      exact_mod_cast hJI1
    have hclogJI1 : 1 ≤ Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) :=
      Nat.clog_pos (by norm_num) (by omega)
    have hclogpos : (0 : ℝ) < ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ) := by
      exact_mod_cast hclogJI1
    have hApos : (0 : ℝ) < ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ) := by
      have : 0 < 4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) := by
        have := hclogJI1; omega
      exact_mod_cast this
    have hABnat : 0 < (4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
        ((j + 1) * section96GridInnerDim k d) :=
      Nat.mul_pos (by have := hclogJI1; omega) hJI1
    have hABpos : (0 : ℝ) < (((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
        ((j + 1) * section96GridInnerDim k d) : ℕ) : ℝ) := by exact_mod_cast hABnat
    -- log(4·clog) ≤ log4 + log(clog+1)  (clog ≤ clog+1, log monotone)
    have hlog4clog : Real.log ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ)
        ≤ Real.log 4
          + Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) (ne_of_gt hclogpos),
        show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num]
      have : Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ)
          ≤ Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1 : ℕ) : ℝ) :=
        Real.log_le_log hclogpos (by exact_mod_cast (by omega :
          Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) ≤
            Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1))
      linarith
    have hsplit6 : Real.log (((k + 1) * d *
          ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
            ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ)
        = (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (d : ℝ))
          + (Real.log ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ)
            + (Real.log ((j + 1 : ℕ) : ℝ)
              + Real.log ((section96GridInnerDim k d : ℕ) : ℝ))) := by
      rw [Nat.cast_mul ((k + 1) * d) _, Real.log_mul (ne_of_gt hPdpos) (ne_of_gt hABpos),
        hsplitPd, Nat.cast_mul (4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) _,
        Real.log_mul (ne_of_gt hApos) (ne_of_gt hJIpos), hsplitJI]
    rw [hsplit6, hCdexp]
    set IDlog : ℝ := Real.log ((section96GridInnerDim k d : ℕ) : ℝ)
    set Alog : ℝ := Real.log ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ)
    set Clog1 : ℝ :=
      Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1 : ℕ) : ℝ)
    clear_value IDlog Alog Clog1
    linarith [hlogd, hA1, hA3, hA5, hlog4clog, hA6, hlog4_24, hlog24LL, hCaLL0]
  -- ===== Combine the six leaves by MAX-OF-LOGS. =====
  unfold section96GridDecodingDegree
  exact section96_log_max_le hT1
    (section96_log_max_le hT2
      (section96_log_max_le hT3
        (section96_log_max_le hT4
          (section96_log_max_le hT5 hT6))))

/-- **§9.6 grid encoding-degree log bound** `log(gridDim·(gridAlpha−1))`: the `hlogd` input to
`section96_log_decodingDegree_le_scaled`.  The `(log n)^α` term is carried by `log gridAlpha` (its
only source, via `section96_log_gridAlpha_le`), with coefficient `(log 2)^{1-α} < 1`;
`log gridDim ≤ 2·loglog n` (via `section96_logb2_gridDim_le`) and `log(gridAlpha−1) ≤ log gridAlpha`
fold into the `loglog n` tail.  `Cdim = 2·(1 − log(log 2)) + log 2`. -/
theorem section96_log_gridEncDeg_le {α : ℝ} {n gridDim gridAlpha : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound :
      Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    Real.log ((gridDim * (gridAlpha - 1) : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) * Real.log (Real.log (n : ℝ)) := by
  have hn16 : 16 ≤ n := by omega
  have hgdR : (0 : ℝ) < (gridDim : ℝ) := by exact_mod_cast hgd1
  have hgam1pos : (0 : ℝ) < ((gridAlpha - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < gridAlpha - 1)
  have hLogGrid : Real.log (gridDim : ℝ) ≤
      2 * (1 - Real.log (Real.log 2)) * Real.log (Real.log (n : ℝ)) := by
    have hlogb := section96_logb2_gridDim_le hn hα0 hα4 hGridDimBound
    have := section96_log_le_of_logb2_loglog (M := gridDim) (Kbase := 2) hn16 (by norm_num) hlogb
    simpa using this
  have hga_le : Real.log ((gridAlpha - 1 : ℕ) : ℝ) ≤ Real.log (gridAlpha : ℝ) :=
    Real.log_le_log hgam1pos (by exact_mod_cast (by omega : gridAlpha - 1 ≤ gridAlpha))
  have hlogGA := section96_log_gridAlpha_le (n := n) (gridAlpha := gridAlpha) hn16 hGridAlphaLogBound
  have hsplit : Real.log ((gridDim * (gridAlpha - 1) : ℕ) : ℝ)
      = Real.log (gridDim : ℝ) + Real.log ((gridAlpha - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact Real.log_mul (ne_of_gt hgdR) (ne_of_gt hgam1pos)
  have hLL1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog2ll : Real.log 2 ≤ Real.log 2 * Real.log (Real.log (n : ℝ)) :=
    le_mul_of_one_le_right hlog2nn hLL1
  have hexp : (2 * (1 - Real.log (Real.log 2)) + Real.log 2) * Real.log (Real.log (n : ℝ))
      = 2 * (1 - Real.log (Real.log 2)) * Real.log (Real.log (n : ℝ))
        + Real.log 2 * Real.log (Real.log (n : ℝ)) := by ring
  rw [hsplit, hexp]
  linarith [hLogGrid, hga_le, hlogGA, hlog2ll]

set_option maxHeartbeats 2000000 in
/-- **`innerDec` is `O(loglog n)` in log.**  The §16 inner decoding degree
`innerDec = section96GridDecodingDegree k j d Δ / ((k+1)·d)` divides out the degree-1-in-`d`
growth, so `log innerDec` carries no `(log n)^α` head: it is `O(loglog n)`.  This keeps the
degree-10/degree-6 `innerDec` leaves of `theorem14FieldBudgetCoreT14` from contributing a
`(log n)^α` term: each of the six `max`-leaves of `section96GridDecodingDegree`, divided by
`(k+1)d`, is polylogarithmic (a bounded power/product of `(log n)^α`-sized atoms), hence its log
is `O(loglog n)`.  The atom hypotheses are the same as in `section96_log_decodingDegree_le_scaled`
(no `hlogd` head is needed). -/
theorem section96_log_innerDec_le_scaled {Ca S : ℝ} {k j d Δ : ℕ}
    (hS1 : 1 ≤ S) (hd1 : 1 ≤ d) (hCa : 0 ≤ Ca)
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA2 : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA3 : Real.log ((j + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA4 : Real.log ((Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA5 : Real.log ((section96GridInnerDim k d : ℕ) : ℝ) ≤ Ca * S)
    (hA6 : Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1 : ℕ) : ℝ)
        ≤ Ca * S)
    (hA7 : Real.log (PCP.logNatSize ((k + 1) * d)) ≤ Ca * S)
    (hA8 : Real.log (PCP.logNatSize ((j + 1) * section96GridInnerDim k d))
        ≤ Ca * S) :
    Real.log ((section96GridDecodingDegree k j d Δ / ((k + 1) * d) : ℕ) : ℝ) ≤
      (12 * Ca + Real.log 24 + Real.log 15) * S := by
  set LL : ℝ := S with hLLdef
  have hLL1 : (1 : ℝ) ≤ LL := by rw [hLLdef]; exact hS1
  have hLL0 : (0 : ℝ) ≤ LL := le_trans (by norm_num) hLL1
  have hcpos : 0 < (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd1
  have hcR1 : (1 : ℝ) ≤ (((k + 1) * d : ℕ) : ℝ) := by exact_mod_cast hcpos
  have hc0 : (0 : ℝ) ≤ (((k + 1) * d : ℕ) : ℝ) := le_trans zero_le_one hcR1
  -- constants
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog24nn : (0 : ℝ) ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have hlog15nn : (0 : ℝ) ≤ Real.log 15 := Real.log_nonneg (by norm_num)
  have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4_24 : Real.log 4 ≤ Real.log 24 := Real.log_le_log (by norm_num) (by norm_num)
  have hCaLL : (0 : ℝ) ≤ Ca * LL := mul_nonneg hCa hLL0
  have hCnn : (0 : ℝ) ≤ 12 * Ca + Real.log 24 + Real.log 15 := by positivity
  have hCaC : Ca ≤ 12 * Ca + Real.log 24 + Real.log 15 := by nlinarith [hCa, hlog24nn, hlog15nn]
  -- innerDim positivity
  have hID1 : 1 ≤ section96GridInnerDim k d := by
    unfold section96GridInnerDim
    have : 1 ≤ Nat.clog 2 ((k + 1) * d + 1) := Nat.clog_pos (by norm_num) (by omega)
    omega
  -- logNatSize floors
  have hLge2 : Real.log 2 ≤ PCP.logNatSize ((k + 1) * d) := by
    unfold PCP.logNatSize
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (le_max_right _ _))
  have hLpos : 0 < PCP.logNatSize ((k + 1) * d) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) hLge2
  have hL'ge2 : Real.log 2 ≤ PCP.logNatSize ((j + 1) * section96GridInnerDim k d) := by
    unfold PCP.logNatSize
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (le_max_right _ _))
  have hL'pos : 0 < PCP.logNatSize ((j + 1) * section96GridInnerDim k d) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) hL'ge2
  -- M = (j+1)·innerDim positivity
  have hM1 : 1 ≤ (j + 1) * section96GridInnerDim k d := Nat.mul_pos (Nat.succ_pos j) hID1
  have hMR : (1 : ℝ) ≤ (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) :=
    lt_of_lt_of_le one_pos hMR
  -- ===== nat division bound: D ≤ ((k+1)d)·Bmax =====
  -- Leaf-4 real argument: ⌈12·c·L⌉ ≤ c·(⌈12·L⌉+1).
  have hL4 :
      Nat.ceil ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d)) ≤
        ((k + 1) * d) * (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1) := by
    have e1 : ((Nat.ceil ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ)
          * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ)
        ≤ (12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have e2 : (12 : ℝ) * PCP.logNatSize ((k + 1) * d)
        ≤ ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) := Nat.le_ceil _
    have e3 : (((k + 1) * d : ℕ) : ℝ) * ((12 : ℝ) * PCP.logNatSize ((k + 1) * d))
        ≤ (((k + 1) * d : ℕ) : ℝ)
            * ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left e2 hc0
    have hcastR : ((((k + 1) * d) * (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
            : ℕ) : ℝ)
        = (((k + 1) * d : ℕ) : ℝ)
            * (((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) + 1) := by
      push_cast; ring
    have hreal : ((Nat.ceil ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ)
          * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ)
        ≤ ((((k + 1) * d) * (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
            : ℕ) : ℝ) := by
      rw [hcastR]; nlinarith [e1, e3, hcR1]
    exact_mod_cast hreal
  have hDcB : section96GridDecodingDegree k j d Δ ≤
      ((k + 1) * d) *
        (max ((1 + k + Nat.clog 2 (d + 2) + Δ) ^ 4)
          (max 1
            (max (section96GridInnerDim k d)
              (max (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
                (max (Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
                        * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)))
                  ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
                    ((j + 1) * section96GridInnerDim k d))))))) := by
    unfold section96GridDecodingDegree
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
    · -- L1 = d·A^4 ≤ c·A^4
      exact le_trans
        (Nat.mul_le_mul (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) (le_refl _))
        (Nat.mul_le_mul (le_refl _) (le_max_left _ _))
    · -- L2 = (k+1)d ≤ c·1
      refine le_trans (le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul (le_refl _) (le_max_of_le_right (le_max_left _ _)))
    · -- L3 = (4·clog)·c ≤ c·innerDim
      refine le_trans (le_of_eq ?_)
        (Nat.mul_le_mul (le_refl _)
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      unfold section96GridInnerDim; ring
    · -- L4 ≤ c·(⌈12L⌉+1)
      exact le_trans hL4
        (Nat.mul_le_mul (le_refl _)
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
    · -- L5 = c·B5 ≤ c·B5
      exact Nat.mul_le_mul (le_refl _)
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_left _ _)))))
    · -- L6 = c·B6 ≤ c·B6
      exact Nat.mul_le_mul (le_refl _)
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_right _ _)))))
  -- innerDec ≤ Bmax
  have hdiv : section96GridDecodingDegree k j d Δ / ((k + 1) * d) ≤
      (max ((1 + k + Nat.clog 2 (d + 2) + Δ) ^ 4)
        (max 1
          (max (section96GridInnerDim k d)
            (max (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
              (max (Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
                      * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)))
                ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
                  ((j + 1) * section96GridInnerDim k d))))))) := by
    refine le_trans (Nat.div_le_div_right hDcB) ?_
    rw [Nat.mul_div_cancel_left _ hcpos]
  -- innerDec ≥ 1
  have hinnerge1 : 1 ≤ section96GridDecodingDegree k j d Δ / ((k + 1) * d) :=
    (Nat.one_le_div_iff hcpos).mpr (section96GridDecodingDegree_encoding_gap k j d Δ)
  -- log monotonicity onto Bmax
  have hlogmono : Real.log ((section96GridDecodingDegree k j d Δ / ((k + 1) * d) : ℕ) : ℝ) ≤
      Real.log
        ((max ((1 + k + Nat.clog 2 (d + 2) + Δ) ^ 4)
          (max 1
            (max (section96GridInnerDim k d)
              (max (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
                (max (Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
                        * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)))
                  ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
                    ((j + 1) * section96GridInnerDim k d)))))) : ℕ) : ℝ) :=
    Real.log_le_log
      (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hinnerge1)
      (by exact_mod_cast hdiv)
  refine le_trans hlogmono ?_
  -- ===== per-leaf log bounds (all ≤ C·LL) =====
  -- Leaf 1: log(A^4) = 4 log A ≤ 12·Ca·LL.
  have hlogB1 : Real.log (((1 + k + Nat.clog 2 (d + 2) + Δ) ^ 4 : ℕ) : ℝ)
      ≤ (12 * Ca + Real.log 24 + Real.log 15) * LL := by
    have hA : 0 < 1 + k + Nat.clog 2 (d + 2) + Δ := by omega
    have hAR : (0 : ℝ) < ((1 + k + Nat.clog 2 (d + 2) + Δ : ℕ) : ℝ) := by exact_mod_cast hA
    have hbase : 1 + k + Nat.clog 2 (d + 2) + Δ ≤
        (k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) := by
      nlinarith [Nat.zero_le (k * Nat.clog 2 (d + 2)), Nat.zero_le (k * Δ),
        Nat.zero_le (Nat.clog 2 (d + 2) * Δ), Nat.zero_le (k * Nat.clog 2 (d + 2) * Δ)]
    have hbR : ((1 + k + Nat.clog 2 (d + 2) + Δ : ℕ) : ℝ) ≤
        (((k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) : ℕ) : ℝ) := by exact_mod_cast hbase
    have hinner_eq :
        Real.log (((k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) : ℕ) : ℝ)
          = Real.log ((k + 1 : ℕ) : ℝ) + Real.log ((Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ)
            + Real.log ((Δ + 1 : ℕ) : ℝ) := by
      have hcast : (((k + 1) * (Nat.clog 2 (d + 2) + 1) * (Δ + 1) : ℕ) : ℝ)
          = ((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 (d + 2) + 1 : ℕ) : ℝ) * ((Δ + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hlogA : Real.log ((1 + k + Nat.clog 2 (d + 2) + Δ : ℕ) : ℝ) ≤ 3 * (Ca * LL) := by
      have h := le_trans (Real.log_le_log hAR hbR) (le_of_eq hinner_eq)
      linarith [h, hA1, hA4, hA2]
    rw [Nat.cast_pow, Real.log_pow, show ((4 : ℕ) : ℝ) = 4 by norm_num]
    nlinarith [hlogA, hLL1, hCaLL, hlog24nn, hlog15nn, mul_nonneg hlog24nn hLL0,
      mul_nonneg hlog15nn hLL0]
  -- Leaf 2: log 1 = 0.
  have hlogB2 : Real.log ((1 : ℕ) : ℝ) ≤ (12 * Ca + Real.log 24 + Real.log 15) * LL := by
    rw [Nat.cast_one, Real.log_one]; exact mul_nonneg hCnn hLL0
  -- Leaf 3: log innerDim ≤ Ca·LL.
  have hlogB3 : Real.log ((section96GridInnerDim k d : ℕ) : ℝ)
      ≤ (12 * Ca + Real.log 24 + Real.log 15) * LL :=
    le_trans hA5 (mul_le_mul_of_nonneg_right hCaC hLL0)
  -- Leaf 4: log(⌈12L⌉+1) ≤ log 15 + log L.
  have hlogB4 : Real.log ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1 : ℕ) : ℝ)
      ≤ (12 * Ca + Real.log 24 + Real.log 15) * LL := by
    have hceil4 : ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ)
        ≤ 12 * PCP.logNatSize ((k + 1) * d) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hLpos.le))
    have hB4cast : ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1 : ℕ) : ℝ)
        ≤ 15 * PCP.logNatSize ((k + 1) * d) := by
      have heq : ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1 : ℕ) : ℝ)
          = ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [heq]; linarith [hceil4, hLge2, hlog2gt]
    have hB4pos : (0 : ℝ) < ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1 : ℕ) : ℝ) := by
      have : (0 : ℕ) < Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1 := by omega
      exact_mod_cast this
    have hstep := Real.log_le_log hB4pos hB4cast
    rw [Real.log_mul (by norm_num) (ne_of_gt hLpos)] at hstep
    nlinarith [hstep, hA7, hLL1, hCaLL, hlog15nn, hlog24nn, hCa,
      mul_nonneg hlog15nn hLL0, mul_nonneg hlog24nn hLL0,
      mul_nonneg hlog15nn (sub_nonneg.mpr hLL1)]
  -- Leaf 5: log(⌈12·M·L'⌉) ≤ log 24 + log M + log L'.
  have hlogB5 :
      Real.log ((Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
          * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ)
        ≤ (12 * Ca + Real.log 24 + Real.log 15) * LL := by
    have hpos : (0 : ℝ) ≤ (12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
        * PCP.logNatSize ((j + 1) * section96GridInnerDim k d) := by positivity
    have hge1 : (1 : ℝ) ≤ (12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
        * PCP.logNatSize ((j + 1) * section96GridInnerDim k d) := by
      nlinarith [hMR, hL'ge2, hlog2gt, hMpos]
    have hceil5 : ((Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
          * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ)
        ≤ (12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
            * PCP.logNatSize ((j + 1) * section96GridInnerDim k d) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one hpos)
    have hB5le : ((Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
          * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ)
        ≤ (24 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
            * PCP.logNatSize ((j + 1) * section96GridInnerDim k d) := by
      nlinarith [hceil5, hge1]
    have hB5pos : (0 : ℝ) < ((Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
          * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
          * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) : ℕ) : ℝ) :=
        le_trans hge1 (Nat.le_ceil _)
      linarith
    have hstep := Real.log_le_log hB5pos hB5le
    have h24Mpos : (0 : ℝ) < (24 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) :=
      mul_pos (by norm_num) hMpos
    rw [Real.log_mul (ne_of_gt h24Mpos) (ne_of_gt hL'pos),
      Real.log_mul (by norm_num) (ne_of_gt hMpos)] at hstep
    have hlogM : Real.log (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) ≤ Ca * LL + Ca * LL := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith [hA3, hA5]
    nlinarith [hstep, hlogM, hA8, hLL1, hCaLL, hlog24nn, hlog15nn, hCa,
      mul_nonneg hlog24nn hLL0, mul_nonneg hlog15nn hLL0,
      mul_nonneg hlog24nn (sub_nonneg.mpr hLL1)]
  -- Leaf 6: log((4·clog)·M) ≤ log 4 + log(clog+1) + log M.
  have hlogB6 : Real.log (((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
        ((j + 1) * section96GridInnerDim k d) : ℕ) : ℝ)
      ≤ (12 * Ca + Real.log 24 + Real.log 15) * LL := by
    have hclog1 : 1 ≤ Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) :=
      Nat.clog_pos (by norm_num) (by omega)
    have hclogpos : (0 : ℝ) < ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ) := by
      exact_mod_cast hclog1
    have hApos : (0 : ℝ) < ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ) := by
      have : 0 < 4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) := by omega
      exact_mod_cast this
    have hlog4clog : Real.log ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ)
        ≤ Real.log 4
          + Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) (ne_of_gt hclogpos),
        show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num]
      have : Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ)
          ≤ Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1 : ℕ) : ℝ) :=
        Real.log_le_log hclogpos (by exact_mod_cast (by omega :
          Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) ≤
            Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) + 1))
      linarith
    have hsplit : Real.log (((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
          ((j + 1) * section96GridInnerDim k d) : ℕ) : ℝ)
        = Real.log ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ)
          + Real.log (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (ne_of_gt hApos) (ne_of_gt hMpos)]
    have hlogM : Real.log (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) ≤ Ca * LL + Ca * LL := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith [hA3, hA5]
    rw [hsplit]
    nlinarith [hlog4clog, hA6, hlogM, hlog4_24, hLL1, hCaLL, hlog24nn, hlog15nn, hCa,
      mul_nonneg hlog24nn hLL0, mul_nonneg hlog15nn hLL0,
      mul_nonneg hlog24nn (sub_nonneg.mpr hLL1)]
  -- Combine the six leaves by MAX-OF-LOGS.
  exact section96_log_max_le hlogB1
    (section96_log_max_le hlogB2
      (section96_log_max_le hlogB3
        (section96_log_max_le hlogB4
          (section96_log_max_le hlogB5 hlogB6))))

/-- **Leaf `+1` log bound.**  `log(A+1) ≤ log 2 + log A` for `A ≥ 1` (`A+1 ≤ 2A`). -/
theorem section96_log_succ_le {A : ℕ} (hA : 1 ≤ A) :
    Real.log ((A + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (A : ℝ) := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hle : (A + 1 : ℕ) ≤ 2 * A := by omega
  calc Real.log ((A + 1 : ℕ) : ℝ)
      ≤ Real.log ((2 * A : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hle)
    _ = Real.log 2 + Real.log (A : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by norm_num) (ne_of_gt hApos)]; norm_num

/-- **Envelope constant** `C₁` for `log(section96GridFieldBound … + 2)` (the `log |F|` bound).
The `(log 2)^{1-α}·(log n)^α` head appears with coefficient `≤ 1` (max of the 8 leaves, not
summed); this `C₁` is the `loglog n` tail, dominating every leaf's polylog atoms (`Cd` from
`log d'`, `8·Ca` from the inner-dim atoms, and the `section96AbsorbBase` constants). -/
noncomputable def section96GridFieldBoundLogConstant (Cd Ca : ℝ) : ℝ :=
  Cd + 8 * Ca
    + (3 * Real.log 2
        + Real.log ((4 * section96AbsorbBase ^ 4 : ℕ) : ℝ)
        + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ)
        + Real.log ((16 * section96AbsorbBase ^ 32 : ℕ) : ℝ))

set_option maxHeartbeats 2000000 in
/-- **§9.6 grid full-field-size lower-bound log.**  `log(B_F + 2)` is bounded by
the same `(log 2)^{1-α}·(log n)^α` term as `log d'` (the only `(log n)^α` source, here entering via
`hlogd'`/`hloginnerDec` and the gridAlpha logb floor), plus an `O(loglog n)` tail.  Each of the 8
`max`-leaves of `section96GridFieldBound` is degree-`≤ 1` in `d'`/`innerDec`/`gridAlpha`, hence
carries at most one head term; the max-of-logs reduction (`section96_log_add_two_max_le`) keeps the
`(log 2)^{1-α}` coefficient at `1` (not summed). -/
theorem section96_log_gridFieldBound_le_scaled {α Cd Ca S : ℝ}
    {n gridAlpha k j gridDim d' innerDim innerDec : ℕ}
    (hS1 : 1 ≤ S) (hn : 16 ≤ n) (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd)
    (hd'1 : 1 ≤ d') (hgd1 : 1 ≤ gridDim) (hid1 : 1 ≤ innerDim)
    (hga1 : 1 ≤ gridAlpha) (hidec1 : 1 ≤ innerDec)
    (hGridAlphaLog : Real.logb 2 (gridAlpha : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ α + 1)
    (hlogd' : Real.log (d' : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + Cd * S)
    (hloginnerDec : Real.log (innerDec : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + Cd * S)
    (hA_k1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA_j1 : Real.log ((j + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hA_gridDim : Real.log (gridDim : ℝ) ≤ Ca * S)
    (hA_innerDim : Real.log (innerDim : ℝ) ≤ Ca * S) :
    Real.log ((section96GridFieldBound gridAlpha k j gridDim d' innerDim innerDec + 2 : ℕ) : ℝ)
      ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + section96GridFieldBoundLogConstant Cd Ca * S := by
  unfold section96GridFieldBoundLogConstant
  set LL : ℝ := S with hLLdef
  set H : ℝ := (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α with hHdef
  set LB4 : ℝ := Real.log ((4 * section96AbsorbBase ^ 4 : ℕ) : ℝ) with hLB4def
  set LB2 : ℝ := Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) with hLB2def
  set LB32 : ℝ := Real.log ((16 * section96AbsorbBase ^ 32 : ℕ) : ℝ) with hLB32def
  -- basic positivity
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := hlog2pos.le
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL1 : (1 : ℝ) ≤ LL := by rw [hLLdef]; exact hS1
  have hLL0 : (0 : ℝ) ≤ LL := le_trans (by norm_num) hLL1
  have hHnn : (0 : ℝ) ≤ H := by
    rw [hHdef]
    exact le_of_lt (mul_pos (Real.rpow_pos_of_pos hlog2pos _)
      (Real.rpow_pos_of_pos hlognpos _))
  have hBpos : 0 < section96AbsorbBase := by have := four_le_section96AbsorbBase; omega
  have hd'posN : 0 < d' := hd'1
  have hgdposN : 0 < gridDim := hgd1
  have hidposN : 0 < innerDim := hid1
  have hidecposN : 0 < innerDec := hidec1
  -- nat positivity of constant blocks
  have h4B4_1 : 1 ≤ 4 * section96AbsorbBase ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4B2_1 : 1 ≤ 32 * section96AbsorbBase ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h16B32_1 : 1 ≤ 16 * section96AbsorbBase ^ 32 :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- real casts / nonzero of factors
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'1
  have hd'ne : (d' : ℝ) ≠ 0 := ne_of_gt hd'R
  have hgdR : (0 : ℝ) < (gridDim : ℝ) := by exact_mod_cast hgd1
  have hgdne : (gridDim : ℝ) ≠ 0 := ne_of_gt hgdR
  have hidR : (0 : ℝ) < (innerDim : ℝ) := by exact_mod_cast hid1
  have hidne : (innerDim : ℝ) ≠ 0 := ne_of_gt hidR
  have hidecR : (0 : ℝ) < (innerDec : ℝ) := by exact_mod_cast hidec1
  have hidecne : (innerDec : ℝ) ≠ 0 := ne_of_gt hidecR
  have hLB4nn : 0 ≤ LB4 := by rw [hLB4def]; exact Real.log_nonneg (by exact_mod_cast h4B4_1)
  have hLB2nn : 0 ≤ LB2 := by rw [hLB2def]; exact Real.log_nonneg (by exact_mod_cast h4B2_1)
  have hLB32nn : 0 ≤ LB32 := by rw [hLB32def]; exact Real.log_nonneg (by exact_mod_cast h16B32_1)
  have h4B4ne : ((4 * section96AbsorbBase ^ 4 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((4 * section96AbsorbBase ^ 4 : ℕ) : ℝ) := by exact_mod_cast h4B4_1
    exact ne_of_gt this
  have h4B2ne : ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4B2_1
    exact ne_of_gt this
  have h16B32ne : ((16 * section96AbsorbBase ^ 32 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((16 * section96AbsorbBase ^ 32 : ℕ) : ℝ) := by exact_mod_cast h16B32_1
    exact ne_of_gt this
  -- shared fold hints (`c ≤ c·LL` and `c·(LL-1) ≥ 0`) for absorbing constants into `·LL`.
  have f1 : (0 : ℝ) ≤ LL - 1 := by linarith
  have fCdL := mul_nonneg hCd hLL0
  have fCaL := mul_nonneg hCa hLL0
  have fCd1 := mul_nonneg hCd f1
  have fCa1 := mul_nonneg hCa f1
  have f2_1 := mul_nonneg hlog2nn f1
  have fB4_1 := mul_nonneg hLB4nn f1
  have fB2_1 := mul_nonneg hLB2nn f1
  have fB32_1 := mul_nonneg hLB32nn f1
  -- LEAF 1: gridAlpha
  have hgridA : Real.log (gridAlpha : ℝ) ≤ H + Real.log 2 := by
    have h := section96_log_gridAlpha_le (n := n) (gridAlpha := gridAlpha) hn hGridAlphaLog
    rw [← hHdef] at h; exact h
  have hT1 : Real.log ((gridAlpha + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le hga1
    nlinarith [a2, hgridA, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- LEAF 2: 2*j+2
  have hlogL2 : Real.log ((2 * j + 2 : ℕ) : ℝ) ≤ Real.log 2 + Ca * LL := by
    have e : ((2 * j + 2 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    linarith [hA_j1]
  have hT2 : Real.log ((2 * j + 2 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le (M := 2 * j + 2) (by omega)
    nlinarith [a2, hlogL2, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- LEAF 3: 4·B⁴·(d'·(k+1)) + k + 1 = (4·B⁴·d'+1)·(k+1)
  have e3 : (4 * section96AbsorbBase ^ 4 * (d' * (k + 1)) + k + 1 : ℕ)
      = (4 * section96AbsorbBase ^ 4 * d' + 1) * (k + 1) := by ring
  have hlogL3 : Real.log ((4 * section96AbsorbBase ^ 4 * (d' * (k + 1)) + k + 1 : ℕ) : ℝ)
      ≤ Real.log 2 + LB4 + (H + Cd * LL) + Ca * LL := by
    rw [e3, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hsucc := section96_log_succ_le (A := 4 * section96AbsorbBase ^ 4 * d')
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hlogA : Real.log ((4 * section96AbsorbBase ^ 4 * d' : ℕ) : ℝ) = LB4 + Real.log (d' : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul h4B4ne hd'ne]
    rw [hlogA] at hsucc
    linarith [hsucc, hlogd', hA_k1]
  have hT3 : Real.log ((4 * section96AbsorbBase ^ 4 * (d' * (k + 1)) + k + 1 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le
      (M := 4 * section96AbsorbBase ^ 4 * (d' * (k + 1)) + k + 1) (by omega)
    nlinarith [a2, hlogL3, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- LEAF 4: gridDim·d'·(4·B²·gridDim)⁴
  have hlogL4 :
      Real.log ((gridDim * d' * (32 * section96AbsorbBase ^ 2 * gridDim) ^ 4 : ℕ) : ℝ)
      ≤ (H + Cd * LL) + 5 * (Ca * LL) + 4 * LB2 := by
    have hcast : ((gridDim * d' * (32 * section96AbsorbBase ^ 2 * gridDim) ^ 4 : ℕ) : ℝ)
        = ((gridDim : ℝ) * (d' : ℝ)) * (((32 * section96AbsorbBase ^ 2 * gridDim : ℕ) : ℝ)) ^ 4 := by
      push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hgdne hd'ne]
    have hLB2g : Real.log ((32 * section96AbsorbBase ^ 2 * gridDim : ℕ) : ℝ)
        = LB2 + Real.log (gridDim : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul h4B2ne hgdne]
    rw [hLB2g]; push_cast
    linarith [hlogd', hA_gridDim]
  have hT4 : Real.log
        ((gridDim * d' * (32 * section96AbsorbBase ^ 2 * gridDim) ^ 4 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le
      (M := gridDim * d' * (32 * section96AbsorbBase ^ 2 * gridDim) ^ 4)
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    nlinarith [a2, hlogL4, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- LEAF 5: 4·B⁴·(innerDec·(j+1)) + j + 1 = (4·B⁴·innerDec+1)·(j+1)
  have e5 : (4 * section96AbsorbBase ^ 4 * (innerDec * (j + 1)) + j + 1 : ℕ)
      = (4 * section96AbsorbBase ^ 4 * innerDec + 1) * (j + 1) := by ring
  have hlogL5 : Real.log ((4 * section96AbsorbBase ^ 4 * (innerDec * (j + 1)) + j + 1 : ℕ) : ℝ)
      ≤ Real.log 2 + LB4 + (H + Cd * LL) + Ca * LL := by
    rw [e5, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hsucc := section96_log_succ_le (A := 4 * section96AbsorbBase ^ 4 * innerDec)
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hlogA : Real.log ((4 * section96AbsorbBase ^ 4 * innerDec : ℕ) : ℝ)
        = LB4 + Real.log (innerDec : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul h4B4ne hidecne]
    rw [hlogA] at hsucc
    linarith [hsucc, hloginnerDec, hA_j1]
  have hT5 : Real.log ((4 * section96AbsorbBase ^ 4 * (innerDec * (j + 1)) + j + 1 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le
      (M := 4 * section96AbsorbBase ^ 4 * (innerDec * (j + 1)) + j + 1) (by omega)
    nlinarith [a2, hlogL5, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- LEAF 6: (4·B²·innerDim)⁸
  have hlogL6 : Real.log (((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8 : ℕ) : ℝ)
      ≤ 8 * LB2 + 8 * (Ca * LL) := by
    have hcast : (((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8 : ℕ) : ℝ)
        = (((32 * section96AbsorbBase ^ 2 * innerDim : ℕ) : ℝ)) ^ 8 := by push_cast; ring
    rw [hcast, Real.log_pow]
    have hLB2i : Real.log ((32 * section96AbsorbBase ^ 2 * innerDim : ℕ) : ℝ)
        = LB2 + Real.log (innerDim : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul h4B2ne hidne]
    rw [hLB2i]; push_cast; linarith [hA_innerDim]
  have hT6 : Real.log (((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le
      (M := (32 * section96AbsorbBase ^ 2 * innerDim) ^ 8)
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    nlinarith [a2, hlogL6, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- LEAF 7: innerDim·innerDec·(4·B²·innerDim)⁴
  have hlogL7 :
      Real.log ((innerDim * innerDec * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4 : ℕ) : ℝ)
      ≤ (H + Cd * LL) + 5 * (Ca * LL) + 4 * LB2 := by
    have hcast : ((innerDim * innerDec * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4 : ℕ) : ℝ)
        = ((innerDim : ℝ) * (innerDec : ℝ)) *
          (((32 * section96AbsorbBase ^ 2 * innerDim : ℕ) : ℝ)) ^ 4 := by push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hidne hidecne]
    have hLB2i : Real.log ((32 * section96AbsorbBase ^ 2 * innerDim : ℕ) : ℝ)
        = LB2 + Real.log (innerDim : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul h4B2ne hidne]
    rw [hLB2i]; push_cast
    linarith [hloginnerDec, hA_innerDim]
  have hT7 : Real.log
        ((innerDim * innerDec * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le
      (M := innerDim * innerDec * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4)
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    nlinarith [a2, hlogL7, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- LEAF 8: 16·B³²·d' + 1
  have hlogL8 : Real.log ((16 * section96AbsorbBase ^ 32 * d' + 1 : ℕ) : ℝ)
      ≤ Real.log 2 + LB32 + (H + Cd * LL) := by
    have hsucc := section96_log_succ_le (A := 16 * section96AbsorbBase ^ 32 * d')
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hlogA : Real.log ((16 * section96AbsorbBase ^ 32 * d' : ℕ) : ℝ)
        = LB32 + Real.log (d' : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul h16B32ne hd'ne]
    rw [hlogA] at hsucc
    linarith [hsucc, hlogd']
  have hT8 : Real.log ((16 * section96AbsorbBase ^ 32 * d' + 1 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have a2 := section96_log_add_two_le_of_one_le
      (M := 16 * section96AbsorbBase ^ 32 * d' + 1) (by omega)
    nlinarith [a2, hlogL8, hHnn, hLL1, fCdL, fCaL, fCd1, fCa1, f2_1, fB4_1, fB2_1, fB32_1,
      hCd, hCa, hlog2nn, hLB4nn, hLB2nn, hLB32nn]
  -- The distance leaf `262144·d'+1` of the paper is `≤` the leaf `16·B^32·d'+1` (since
  -- `262144 ≤ 16·B^32`, `section96AbsorbBase_ge_innerCodeScale`), so the same envelope (with the
  -- `LB32` constant) bounds its `log` by monotonicity.
  have hT8' : Real.log ((262144 * d' + 1 + 2 : ℕ) : ℝ)
      ≤ H + (Cd + 8 * Ca + (3 * Real.log 2 + LB4 + 8 * LB2 + LB32)) * LL := by
    have hprod : 262144 * d' ≤ 16 * section96AbsorbBase ^ 32 * d' :=
      Nat.mul_le_mul_right d' section96AbsorbBase_ge_innerCodeScale
    have hle : (262144 * d' + 1 + 2 : ℕ) ≤ (16 * section96AbsorbBase ^ 32 * d' + 1 + 2 : ℕ) := by
      omega
    refine le_trans (Real.log_le_log (by positivity) ?_) hT8
    exact_mod_cast hle
  unfold section96GridFieldBound
  exact section96_log_add_two_max_le hT1
    (section96_log_add_two_max_le hT2
      (section96_log_add_two_max_le hT3
        (section96_log_add_two_max_le hT4
          (section96_log_add_two_max_le hT5
            (section96_log_add_two_max_le hT6
              (section96_log_add_two_max_le hT7 hT8'))))))

/-! ### Reusable §9.6 polylog atom `loglog`-bounds.

Each grid `decodingDegree`/`fieldBound` atom whose argument is polynomial in `n`
(`clog₂`, `4·clog₂`, `logNatSize`) has a `log` that folds into `O(loglog n)`.  These three helpers
turn a polynomial bound `arg ≤ n^p` into the atom shape `log ≤ Ca·loglog n` used by
`section96_log_decodingDegree_le_scaled`, `section96_log_innerDec_le_scaled`, and
`section96_log_gridFieldBound_le_scaled`. -/

/-- **`log(clog₂ X + 1)` atom.**  If `2 ≤ X ≤ n^p` (`p ≥ 1`, `n ≥ 16`) then
`clog₂ X + 1 ≤ (p/log2 + 2)·log n`, so its log is `O(loglog n)`. -/
theorem section96_log_clog_add_one_le {n X : ℕ} {p : ℝ}
    (hn : 16 ≤ n) (hX2 : 2 ≤ X) (hp1 : 1 ≤ p)
    (hXp : (X : ℝ) ≤ (n : ℝ) ^ p) :
    Real.log ((Nat.clog 2 X + 1 : ℕ) : ℝ) ≤
      (Real.log (p / Real.log 2 + 2) + 1) * Real.log (Real.log (n : ℝ)) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := section96_logn_ge_one_nat hn
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  -- `log X ≤ p·log n`.
  have hlogX : Real.log (X : ℝ) ≤ p * Real.log (n : ℝ) :=
    le_trans (Real.log_le_log hXR hXp) (le_of_eq (Real.log_rpow hnR p))
  -- `clog₂ X ≤ logb 2 X + 1 = log X / log 2 + 1`.
  have hclog := section96_clog_le_logb hX2
  have hlogbX : Real.logb 2 (X : ℝ) ≤ p * Real.log (n : ℝ) / Real.log 2 := by
    rw [Real.logb]
    gcongr
  set C : ℝ := p / Real.log 2 + 2 with hCdef
  have hC1 : (1 : ℝ) ≤ C := by
    have : (0 : ℝ) ≤ p / Real.log 2 := div_nonneg (by linarith) hlog2pos.le
    rw [hCdef]; linarith
  have hx1 : 1 ≤ Nat.clog 2 X + 1 := by omega
  have hxle : ((Nat.clog 2 X + 1 : ℕ) : ℝ) ≤ C * Real.log (n : ℝ) := by
    have hcast : ((Nat.clog 2 X + 1 : ℕ) : ℝ) = ((Nat.clog 2 X : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, hCdef, add_mul]
    have h2le : (2 : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith [hLL1]
    have hstep : ((Nat.clog 2 X : ℕ) : ℝ) ≤ p * Real.log (n : ℝ) / Real.log 2 + 1 := by
      linarith [hclog, hlogbX]
    have hdiv : p * Real.log (n : ℝ) / Real.log 2 = p / Real.log 2 * Real.log (n : ℝ) := by
      ring
    rw [hdiv] at hstep
    linarith [hstep, h2le]
  exact section96_log_le_loglog_of_le_const_mul_log hn hC1 hx1 hxle

/-- **`log(4·clog₂(M+1))` atom** (the grid inner dimension `section96GridInnerDim k d`).  If
`1 ≤ M ≤ n^p` then `4·clog₂(M+1) ≤ (8 + 4p/log2)·log n`. -/
theorem section96_log_four_clog_le {n M : ℕ} {p : ℝ}
    (hn : 16 ≤ n) (hM1 : 1 ≤ M) (hp1 : 1 ≤ p)
    (hMp : (M : ℝ) ≤ (n : ℝ) ^ p) :
    Real.log ((4 * Nat.clog 2 (M + 1) : ℕ) : ℝ) ≤
      (Real.log (8 + 4 * p / Real.log 2) + 1) * Real.log (Real.log (n : ℝ)) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := section96_logn_ge_one_nat hn
  have hM1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnp1 : (1 : ℝ) ≤ (n : ℝ) ^ p := by
    calc (1 : ℝ) = (n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (n : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hM1R (by linarith)
  -- `M + 1 ≤ 2·n^p`, so `clog₂(M+1) ≤ logb 2 (M+1) + 1 ≤ 1 + p·log n/log2 + 1`.
  have hX2 : 2 ≤ M + 1 := by omega
  have hX1R : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1)
  have hMp1 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ p := by
    have : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [this]; nlinarith [hMp, hnp1]
  have hclog := section96_clog_le_logb hX2
  have hlogX1 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log 2 + p * Real.log (n : ℝ) := by
    refine le_trans (Real.log_le_log hX1R hMp1) (le_of_eq ?_)
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hnR p)), Real.log_rpow hnR]
  have hlogbX1 : Real.logb 2 ((M + 1 : ℕ) : ℝ) ≤ 1 + p * Real.log (n : ℝ) / Real.log 2 := by
    rw [Real.logb, div_le_iff₀ hlog2pos]
    calc Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log 2 + p * Real.log (n : ℝ) := hlogX1
      _ = (1 + p * Real.log (n : ℝ) / Real.log 2) * Real.log 2 := by field_simp
  set C : ℝ := 8 + 4 * p / Real.log 2 with hCdef
  have hC1 : (1 : ℝ) ≤ C := by
    have : (0 : ℝ) ≤ 4 * p / Real.log 2 := div_nonneg (by linarith) hlog2pos.le
    rw [hCdef]; linarith
  have hx1 : 1 ≤ 4 * Nat.clog 2 (M + 1) := by
    have : 1 ≤ Nat.clog 2 (M + 1) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hxle : ((4 * Nat.clog 2 (M + 1) : ℕ) : ℝ) ≤ C * Real.log (n : ℝ) := by
    have hcast : ((4 * Nat.clog 2 (M + 1) : ℕ) : ℝ) = 4 * ((Nat.clog 2 (M + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have hclog2 : ((Nat.clog 2 (M + 1) : ℕ) : ℝ) ≤ 2 + p * Real.log (n : ℝ) / Real.log 2 := by
      linarith [hclog, hlogbX1]
    rw [hcast, hCdef, add_mul]
    have hdiv : 4 * p / Real.log 2 * Real.log (n : ℝ)
        = 4 * (p * Real.log (n : ℝ) / Real.log 2) := by ring
    have h8 : (8 : ℝ) ≤ 8 * Real.log (n : ℝ) := by nlinarith [hLL1]
    rw [hdiv]
    nlinarith [hclog2, h8, hLL1]
  exact section96_log_le_loglog_of_le_const_mul_log hn hC1 hx1 hxle

/-- **`log(logNatSize M)` atom.**  If `1 ≤ M ≤ n^p` (`p ≥ 1`, `n ≥ 16`) then
`logNatSize M = log(max M 2) ≤ p·log n`, so `log(logNatSize M) ≤ (log p + 1)·loglog n`. -/
theorem section96_log_logNatSize_le {n M : ℕ} {p : ℝ}
    (hn : 16 ≤ n) (hp1 : 1 ≤ p)
    (hMp : (M : ℝ) ≤ (n : ℝ) ^ p) :
    Real.log (PCP.logNatSize M) ≤ (Real.log p + 1) * Real.log (Real.log (n : ℝ)) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn
  have hLL0 : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := le_trans (by norm_num) hLL1
  have hlogp0 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg hp1
  -- `max M 2 ≤ n^p`.
  have h2np : (2 : ℝ) ≤ (n : ℝ) ^ p := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hstep : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hn1R hp1
    rw [Real.rpow_one] at hstep
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hmaxle : ((Nat.max M 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ p := by
    rw [Nat.cast_max]
    exact max_le hMp (by exact_mod_cast h2np)
  have hmaxpos : (0 : ℝ) < ((Nat.max M 2 : ℕ) : ℝ) := by
    have : (2 : ℕ) ≤ Nat.max M 2 := le_max_right _ _
    have : (2 : ℝ) ≤ ((Nat.max M 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- `logNatSize M = log(max M 2) ≤ p·log n`, and `> 0`.
  have hlnsle : PCP.logNatSize M ≤ p * Real.log (n : ℝ) := by
    unfold PCP.logNatSize
    exact le_trans (Real.log_le_log hmaxpos hmaxle) (le_of_eq (Real.log_rpow hnR p))
  have hlnspos : (0 : ℝ) < PCP.logNatSize M := by
    unfold PCP.logNatSize
    apply Real.log_pos
    have h2 : (2 : ℕ) ≤ Nat.max M 2 := le_max_right _ _
    have : (2 : ℝ) ≤ ((Nat.max M 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  -- `log(logNatSize M) ≤ log(p·log n) = log p + loglog n`.
  have hppos : (0 : ℝ) < p := by linarith
  calc Real.log (PCP.logNatSize M)
      ≤ Real.log (p * Real.log (n : ℝ)) := Real.log_le_log hlnspos hlnsle
    _ = Real.log p + Real.log (Real.log (n : ℝ)) :=
        Real.log_mul (ne_of_gt hppos) (ne_of_gt hlognpos)
    _ ≤ (Real.log p + 1) * Real.log (Real.log (n : ℝ)) := by nlinarith [hlogp0, hLL1]

/-- **The bound on `log |F|`.**  The final §9.6 combination for `log |F|`.  From the field
decomposition `log |F| ≤ 3·log|𝕂| + max A B` (with `Bᵟ = 0`, so the field-size exponent is `3`),
the subfield-card bound `log|𝕂| ≤ KK·loglog n`, and the two `(log 2)^{1-α}·(log n)^α + C·loglog n`
envelopes `A` (`log(section96GridFieldBound+2)`) and `B` (`log(theorem14FieldBudgetT14+2)`),
derive the Theorem 14 size envelope `log|F| ≤ (3·KK + max C₁ C₂)·loglog n + (log n)^α`.  The
`(log n)^α` head is carried with coefficient `(log 2)^{1-α} < 1`
(`section96_log2_rpow_one_sub_lt_one`), so since `(log n)^α ≥ 0` it folds into a bare `(log n)^α`
with coefficient `≤ 1`; taking the max (not the sum) over the two leaves keeps a single head
term. -/
theorem section96_log_fieldCard_combine_scaled {α : ℝ} {n : ℕ}
    {Kcard A B KK C₁ C₂ logF S : ℝ}
    (hα1 : α < 1) (hn : 16 ≤ n) (hS0 : 0 ≤ S)
    (hKcard : Kcard ≤ KK * S)
    (hA : A ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + C₁ * S)
    (hB : B ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + C₂ * S)
    (hF : logF ≤ 3 * Kcard + max A B) :
    logF ≤ (3 * KK + max C₁ C₂) * S + (Real.log (n : ℝ)) ^ α := by
  set LL : ℝ := S with hLLdef
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL0 : (0 : ℝ) ≤ LL := by rw [hLLdef]; exact hS0
  have hpow_nn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ α := Real.rpow_nonneg hlognpos.le α
  have hcoef : (Real.log 2) ^ (1 - α) ≤ 1 := le_of_lt (section96_log2_rpow_one_sub_lt_one hα1)
  -- The `(log n)^α` head folds in with coefficient `≤ 1`.
  have hhead : (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α ≤ (Real.log (n : ℝ)) ^ α :=
    mul_le_of_le_one_left hpow_nn hcoef
  -- MAX (not sum) over the two leaves keeps a single head term.
  have hAB : max A B ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + max C₁ C₂ * LL := by
    apply max_le
    · refine hA.trans ?_
      have := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hLL0
      linarith
    · refine hB.trans ?_
      have := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hLL0
      linarith
  have h3 : 3 * Kcard ≤ 3 * (KK * LL) := by linarith [hKcard]
  calc logF ≤ 3 * Kcard + max A B := hF
    _ ≤ 3 * (KK * LL)
          + ((Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + max C₁ C₂ * LL) := by
        linarith [h3, hAB]
    _ ≤ 3 * (KK * LL) + ((Real.log (n : ℝ)) ^ α + max C₁ C₂ * LL) := by linarith [hhead]
    _ = (3 * KK + max C₁ C₂) * LL + (Real.log (n : ℝ)) ^ α := by ring

/-! ### Polynomial bounds `X ≤ n^p` from `log`-bounds, for the atom helpers -/


/-- The `S := loglog n` instance of `section96_log_fieldCard_combine_scaled`. -/
theorem section96_log_fieldCard_combine {α : ℝ} {n : ℕ}
    {Kcard A B KK C₁ C₂ logF : ℝ}
    (hα1 : α < 1) (hn : 16 ≤ n)
    (hKcard : Kcard ≤ KK * Real.log (Real.log (n : ℝ)))
    (hA : A ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + C₁ * Real.log (Real.log (n : ℝ)))
    (hB : B ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + C₂ * Real.log (Real.log (n : ℝ)))
    (hF : logF ≤ 3 * Kcard + max A B) :
    logF ≤ (3 * KK + max C₁ C₂) * Real.log (Real.log (n : ℝ)) + (Real.log (n : ℝ)) ^ α :=
  section96_log_fieldCard_combine_scaled hα1 hn
    (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (section96_loglog_ge_one_nat hn)) hKcard hA hB hF
/-- `loglog n ≤ log n` for `n ≥ 2` (since `log x ≤ x - 1 < x` at `x = log n > 0`). -/
theorem section96_loglog_le_logn {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have := Real.log_le_sub_one_of_pos hlogn_pos
  linarith

/-- **`X ≤ n^p` from a log bound.**  From `1 ≤ Q`, `1 ≤ n`, and `log Q ≤ p·log n`, conclude
`(Q:ℝ) ≤ n^p` (`Q = exp(log Q) ≤ exp(p·log n) = n^p`). -/
theorem section96_le_rpow_of_log_le {n Q : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (hQ : 1 ≤ Q) (h : Real.log (Q : ℝ) ≤ p * Real.log (n : ℝ)) :
    (Q : ℝ) ≤ (n : ℝ) ^ p := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  rw [Real.rpow_def_of_pos hnpos, ← Real.exp_log hQpos]
  apply Real.exp_le_exp.mpr
  rw [mul_comm]
  exact h

/-- **Head-bound ⟹ `p·log n` bound.**  A `(log 2)^{1-α}(log n)^α + C·loglog n` bound collapses to
`(1+C)·log n` (head `≤ (log n)^α ≤ log n`; `loglog n ≤ log n`).  Used with
`section96_le_rpow_of_log_le` at `p = 1 + C`. -/
theorem section96_log_le_mul_logn_of_head {α C : ℝ} {n Q : ℕ}
    (hn : 16 ≤ n) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (h : Real.log (Q : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + C * Real.log (Real.log (n : ℝ))) :
    Real.log (Q : ℝ) ≤ (1 + C) * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hlogn1 : 1 ≤ Real.log (n : ℝ) := section96_logn_ge_one_nat hn
  have hlognpos : 0 < Real.log (n : ℝ) := by linarith
  have hcoef : (Real.log 2) ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one (Real.log_nonneg (by norm_num))
      (by have := Real.log_two_lt_d9; linarith) (by linarith)
  have hpow_nn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ α := Real.rpow_nonneg hlognpos.le α
  have hhead : (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α ≤ (Real.log (n : ℝ)) ^ α :=
    mul_le_of_le_one_left hpow_nn hcoef
  have hpowα : (Real.log (n : ℝ)) ^ α ≤ Real.log (n : ℝ) := by
    calc (Real.log (n : ℝ)) ^ α
        ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogn1 hα1
      _ = Real.log (n : ℝ) := Real.rpow_one _
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := section96_loglog_le_logn hn2
  have hCloglog : C * Real.log (Real.log (n : ℝ)) ≤ C * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hloglog hC
  rw [show (1 + C) * Real.log (n : ℝ) = Real.log (n : ℝ) + C * Real.log (n : ℝ) from by ring]
  linarith [h, hhead, hpowα, hCloglog]

/-- **Loglog-bound ⟹ `C·log n` bound** (`loglog n ≤ log n`). -/
theorem section96_log_le_mul_logn_of_loglog {C : ℝ} {n Q : ℕ}
    (hn : 16 ≤ n) (hC : 0 ≤ C)
    (h : Real.log (Q : ℝ) ≤ C * Real.log (Real.log (n : ℝ))) :
    Real.log (Q : ℝ) ≤ C * Real.log (n : ℝ) := by
  have hloglog := section96_loglog_le_logn (by omega : 2 ≤ n)
  have := mul_le_mul_of_nonneg_left hloglog hC
  linarith [h, this]

/-- **`gridAlpha ≤ 2n`** from `logb 2 gridAlpha ≤ (logb 2 n)^α + 1` (`(logb 2 n)^α ≤ logb 2 n`,
then `logb 2 gridAlpha ≤ logb 2 (2n)` and base-2 `logb` monotonicity). -/
theorem section96_gridAlpha_le_two_mul {α : ℝ} {n gridAlpha : ℕ}
    (hn : 2 ≤ n) (hα1 : α ≤ 1) (hga1 : 1 ≤ gridAlpha)
    (h : Real.logb 2 (gridAlpha : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ α + 1) :
    (gridAlpha : ℝ) ≤ 2 * (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hgapos : (0 : ℝ) < (gridAlpha : ℝ) := by exact_mod_cast (by omega : 0 < gridAlpha)
  have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hlogbn1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hpowα : (Real.logb 2 (n : ℝ)) ^ α ≤ Real.logb 2 (n : ℝ) := by
    calc (Real.logb 2 (n : ℝ)) ^ α
        ≤ (Real.logb 2 (n : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogbn1 hα1
      _ = Real.logb 2 (n : ℝ) := Real.rpow_one _
  have h2 : Real.logb 2 (gridAlpha : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) := by
    have hlogb2n : Real.logb 2 (2 * (n : ℝ)) = 1 + Real.logb 2 (n : ℝ) := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt hnpos), Real.logb_self_eq_one (by norm_num)]
    rw [hlogb2n]; linarith [h, hpowα]
  exact (Real.logb_le_logb (b := 2) (by norm_num) hgapos h2npos).mp h2

/-! ### Grid atom-budget constants and the consolidated atom bounds -/

/-- `Cge` = the `loglog n` tail of `section96_log_gridEncDeg_le`. -/
noncomputable def section96GridEncConst : ℝ := 2 * (1 - Real.log (Real.log 2)) + Real.log 2

theorem section96GridEncConst_nonneg : 0 ≤ section96GridEncConst := by
  unfold section96GridEncConst
  have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h3 : Real.log (Real.log 2) < 0 := Real.log_neg h1 h2
  nlinarith [h1, h3]

/-- `Ld` = the `log d`-to-`log n` ratio for `d = gridEncDeg` (`log d ≤ Ld·log n`). -/
noncomputable def section96GridLdConst : ℝ := 1 + section96GridEncConst

/-- Polynomial exponent for `d + 2 ≤ n^P4`. -/
noncomputable def section96GridP4 : ℝ := Real.log 3 + section96GridLdConst

/-- Polynomial exponent for `(k+1)·d ≤ n^Pkd`. -/
noncomputable def section96GridPkd : ℝ := Real.log 3 + 1 + section96GridLdConst

/-- The `c3`-derived `(j+1)·innerDim` polynomial exponent (`Cupper`/`Kd` are the `T`-linear and
`Δ`-envelope constants). -/
noncomputable def section96GridPji (Kd Cupper : ℝ) : ℝ :=
  ((Real.log 3 + 1) + Real.log (Cupper + 1) + Kd) + (Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1)
/-- `log 2 + section96GridPji Kd Cupper`, the polynomial exponent for
`(j+1)·innerDim + 1 ≤ n^Pji1`. -/
noncomputable def section96GridPji1 (Kd Cupper : ℝ) : ℝ := Real.log 2 + section96GridPji Kd Cupper

/-- The uniform atom budget `Ca = Σ cᵢ` for the grid decoding/field atoms (inlined: `c1 + c2 + c3 +
c4 + c5 + c6 + c7 + c8 + cgd`). -/
noncomputable def section96GridAtomBudget (Kd Cupper : ℝ) : ℝ :=
  (Real.log 3 + 1)
    + (Real.log 2 + Kd)
    + ((Real.log 3 + 1) + Real.log (Cupper + 1) + Kd)
    + (Real.log (section96GridP4 / Real.log 2 + 2) + 1)
    + (Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1)
    + (Real.log (section96GridPji1 Kd Cupper / Real.log 2 + 2) + 1)
    + (Real.log section96GridPkd + 1)
    + (Real.log (section96GridPji Kd Cupper) + 1)
    + (Real.log 8 + 1)

/-- Positivity of the exponent/atom constants used by `section96_grid_atoms`. -/
theorem section96GridP4_ge_one : 1 ≤ section96GridP4 := by
  unfold section96GridP4 section96GridLdConst
  have h := section96GridEncConst_nonneg
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

theorem section96GridPkd_ge_one : 1 ≤ section96GridPkd := by
  unfold section96GridPkd section96GridLdConst
  have h := section96GridEncConst_nonneg
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

theorem section96GridPji_ge_one {Kd Cupper : ℝ} (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) :
    1 ≤ section96GridPji Kd Cupper := by
  unfold section96GridPji
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hCu : (0 : ℝ) ≤ Real.log (Cupper + 1) := Real.log_nonneg (by linarith)
  have hPkd : (0 : ℝ) ≤ Real.log (8 + 4 * section96GridPkd / Real.log 2) := by
    apply Real.log_nonneg
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have : (0 : ℝ) ≤ 4 * section96GridPkd / Real.log 2 :=
      div_nonneg (by linarith [section96GridPkd_ge_one]) hlog2.le
    linarith
  linarith

theorem section96GridPji1_ge_one {Kd Cupper : ℝ} (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) :
    1 ≤ section96GridPji1 Kd Cupper := by
  unfold section96GridPji1
  have := section96GridPji_ge_one hKd hCupper
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  linarith

theorem section96GridAtomBudget_nonneg {Kd Cupper : ℝ} (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) :
    0 ≤ section96GridAtomBudget Kd Cupper := by
  unfold section96GridAtomBudget
  have h2 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h8 : (0 : ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hCu : (0 : ℝ) ≤ Real.log (Cupper + 1) := Real.log_nonneg (by linarith)
  have hP4 : (0 : ℝ) ≤ Real.log (section96GridP4 / Real.log 2 + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ section96GridP4 / Real.log 2 :=
      div_nonneg (by linarith [section96GridP4_ge_one]) h2
    linarith
  have hPkd : (0 : ℝ) ≤ Real.log (8 + 4 * section96GridPkd / Real.log 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 4 * section96GridPkd / Real.log 2 :=
      div_nonneg (by linarith [section96GridPkd_ge_one]) h2
    linarith
  have hPkd2 : (0 : ℝ) ≤ Real.log section96GridPkd := Real.log_nonneg section96GridPkd_ge_one
  have hPji1 : (0 : ℝ) ≤ Real.log (section96GridPji1 Kd Cupper / Real.log 2 + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ section96GridPji1 Kd Cupper / Real.log 2 :=
      div_nonneg (by linarith [section96GridPji1_ge_one hKd hCupper]) h2
    linarith
  have hPji2 : (0 : ℝ) ≤ Real.log (section96GridPji Kd Cupper) :=
    Real.log_nonneg (section96GridPji_ge_one hKd hCupper)
  linarith

set_option maxHeartbeats 4000000 in
/-- **Consolidated grid atom bounds, at an abstract scale `S`.**  All nine grid
decoding/field-bound polylog atoms are `≤ section96GridAtomBudget Kd Cupper · S`, for any scale
`S` with `1 ≤ S` and `loglog n ≤ S ≤ log n`, given the `Δ`-envelope `log Δ ≤ Kd · S`.

`S := loglog n` gives `section96_grid_atoms` below; the Theorem 5 low-regime band H uses
`S := (log n) ^ Bs`, where the error scale (and hence `log Δ`) is `(log n) ^ Bs` rather than
`O(loglog n)`.  Only the `Δ`-driven atoms (`log (Δ+1)`, `log (j+1)`) need the larger scale; the
rest are proved at `loglog n` and lifted by `loglog n ≤ S`. -/
theorem section96_grid_atoms_scaled {α Kd Cupper S : ℝ} {n k j TΔ gridDim gridAlpha Δ : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) (hj : j = k + TΔ)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hS1 : 1 ≤ S) (hLLS : Real.log (Real.log (n : ℝ)) ≤ S) (hSL : S ≤ Real.log (n : ℝ))
    (hlogΔ : Real.log (Δ : ℝ) ≤ Kd * S)
    (hTΔ : (TΔ : ℝ) ≤ Cupper * (Δ : ℝ))
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound : Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    Real.log ((k + 1 : ℕ) : ℝ) ≤ section96GridAtomBudget Kd Cupper * S ∧
    Real.log ((Δ + 1 : ℕ) : ℝ) ≤ section96GridAtomBudget Kd Cupper * S ∧
    Real.log ((j + 1 : ℕ) : ℝ) ≤ section96GridAtomBudget Kd Cupper * S ∧
    Real.log ((Nat.clog 2 (gridDim * (gridAlpha - 1) + 2) + 1 : ℕ) : ℝ) ≤
      section96GridAtomBudget Kd Cupper * S ∧
    Real.log ((section96GridInnerDim k (gridDim * (gridAlpha - 1)) : ℕ) : ℝ) ≤
      section96GridAtomBudget Kd Cupper * S ∧
    Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k (gridDim * (gridAlpha - 1)) + 1) + 1 : ℕ)
        : ℝ) ≤ section96GridAtomBudget Kd Cupper * S ∧
    Real.log (PCP.logNatSize ((k + 1) * (gridDim * (gridAlpha - 1)))) ≤
      section96GridAtomBudget Kd Cupper * S ∧
    Real.log (PCP.logNatSize ((j + 1) * section96GridInnerDim k (gridDim * (gridAlpha - 1)))) ≤
      section96GridAtomBudget Kd Cupper * S ∧
    Real.log (gridDim : ℝ) ≤ section96GridAtomBudget Kd Cupper * S := by
  have hn16 : 16 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hα1 : α ≤ 1 := le_trans hα4 (by norm_num)
  set L : ℝ := Real.log (n : ℝ) with hLdef
  set LL : ℝ := Real.log L with hLLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; exact section96_logn_ge_one_nat hn16
  have hLpos : 0 < L := by linarith
  have hLL1 : 1 ≤ LL := by rw [hLLdef, hLdef]; exact section96_loglog_ge_one_nat hn16
  have hLL0 : 0 ≤ LL := by linarith
  have hLLleL : LL ≤ L := by rw [hLLdef, hLdef]; exact section96_loglog_le_logn hn2
  have hS0 : (0 : ℝ) ≤ S := le_trans zero_le_one hS1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3nn : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hCge : 0 ≤ section96GridEncConst := section96GridEncConst_nonneg
  set dN : ℕ := gridDim * (gridAlpha - 1) with hdN
  have hdN1 : 1 ≤ dN := by
    rw [hdN]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hdR1 : (1 : ℝ) ≤ (dN : ℝ) := by exact_mod_cast hdN1
  have hdRpos : (0 : ℝ) < (dN : ℝ) := by linarith
  have hΔR1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have hΔRpos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hkdN1 : 1 ≤ (k + 1) * dN :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hidPos : 0 < section96GridInnerDim k dN := by
    rw [section96GridInnerDim]
    have : 1 ≤ Nat.clog 2 ((k + 1) * dN + 1) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hidR : (0 : ℝ) < ((section96GridInnerDim k dN : ℕ) : ℝ) := by exact_mod_cast hidPos
  -- `log d ≤ (1+Cge)·L`.
  have hlogd_head := section96_log_gridEncDeg_le (n := n) (gridDim := gridDim) (gridAlpha := gridAlpha)
    hn hα0 hα4 hgd1 hga2 hGridDimBound hGridAlphaLogBound
  rw [← hdN, ← hLdef, ← hLLdef] at hlogd_head
  have hLd : Real.log (dN : ℝ) ≤ (1 + section96GridEncConst) * L := by
    have := section96_log_le_mul_logn_of_head (α := α) (C := section96GridEncConst) (n := n) (Q := dN)
      hn16 hα1 hCge (by rw [← hLdef, ← hLLdef]; exact hlogd_head)
    rwa [← hLdef] at this
  -- `k + 1 ≤ 3 L` and the `c1` atom.
  have hk1R : ((k + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [e]; linarith [hk_logn, hL1]
  have hA1raw : Real.log ((k + 1 : ℕ) : ℝ) ≤ (Real.log 3 + 1) * LL := by
    have := section96_log_le_loglog_of_le_const_mul_log (n := n) (x := k + 1) (C := 3)
      hn16 (by norm_num) (by omega) (by rw [← hLdef]; exact hk1R)
    rwa [← hLLdef] at this
  -- `k+1 ≤ 3L` in `log` form for `(k+1)·d` poly.
  have hk1log : Real.log ((k + 1 : ℕ) : ℝ) ≤ (Real.log 3 + 1) * L := by
    calc Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (3 * L) := Real.log_le_log (by positivity) hk1R
      _ = Real.log 3 + Real.log L := Real.log_mul (by norm_num) (by positivity)
      _ ≤ (Real.log 3 + 1) * L := by
          have h3 : Real.log 3 ≤ Real.log 3 * L := le_mul_of_one_le_right hlog3nn hL1
          nlinarith [hLLleL, h3, hLLdef]
  -- `c2` atom (Δ).
  have hA2raw : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ (Real.log 2 + Kd) * S := by
    have hle : ((Δ + 1 : ℕ) : ℝ) ≤ 2 * (Δ : ℝ) := by push_cast; linarith
    calc Real.log ((Δ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (Δ : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (Δ : ℝ) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ (Real.log 2 + Kd) * S := by
          have h2 : Real.log 2 ≤ Real.log 2 * S := le_mul_of_one_le_right hlog2pos.le hS1
          nlinarith [hlogΔ, h2]
  -- `c3` atom (j = k + TΔ).
  have hTΔ1R : ((TΔ + 1 : ℕ) : ℝ) ≤ (Cupper + 1) * (Δ : ℝ) := by
    push_cast; nlinarith [hTΔ, hΔR1, hCupper]
  have hCu1pos : (0 : ℝ) < Cupper + 1 := by linarith
  have hlogTΔ : Real.log ((TΔ + 1 : ℕ) : ℝ) ≤ Real.log (Cupper + 1) + Kd * S := by
    calc Real.log ((TΔ + 1 : ℕ) : ℝ) ≤ Real.log ((Cupper + 1) * (Δ : ℝ)) :=
          Real.log_le_log (by positivity) hTΔ1R
      _ = Real.log (Cupper + 1) + Real.log (Δ : ℝ) := Real.log_mul (ne_of_gt hCu1pos) (by positivity)
      _ ≤ Real.log (Cupper + 1) + Kd * S := by linarith [hlogΔ]
  have hjeq : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((TΔ + 1 : ℕ) : ℝ) := by
    rw [hj]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) TΔ]
  have hCunn : (0 : ℝ) ≤ Real.log (Cupper + 1) := Real.log_nonneg (by linarith)
  have hA1rawS : Real.log ((k + 1 : ℕ) : ℝ) ≤ (Real.log 3 + 1) * S :=
    le_trans hA1raw (mul_le_mul_of_nonneg_left hLLS (by linarith))
  have hA3raw : Real.log ((j + 1 : ℕ) : ℝ) ≤
      ((Real.log 3 + 1) + Real.log (Cupper + 1) + Kd) * S := by
    have hlogj : Real.log ((j + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) + Real.log ((TΔ + 1 : ℕ) : ℝ) := by
      calc Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) * ((TΔ + 1 : ℕ) : ℝ)) :=
            Real.log_le_log (by positivity) hjeq
        _ = Real.log ((k + 1 : ℕ) : ℝ) + Real.log ((TΔ + 1 : ℕ) : ℝ) :=
            Real.log_mul (by positivity) (by positivity)
    have hCuLL : Real.log (Cupper + 1) ≤ Real.log (Cupper + 1) * S :=
      le_mul_of_one_le_right hCunn hS1
    nlinarith [hlogj, hA1rawS, hlogTΔ, hCuLL]
  -- poly bounds.
  have hd2_log : Real.log ((dN + 2 : ℕ) : ℝ) ≤ section96GridP4 * L := by
    have e : ((dN + 2 : ℕ) : ℝ) = (dN : ℝ) + 2 := by push_cast; ring
    have hle : (dN : ℝ) + 2 ≤ 3 * (dN : ℝ) := by linarith
    rw [e]
    have hexp : section96GridP4 * L = Real.log 3 * L + (1 + section96GridEncConst) * L := by
      unfold section96GridP4 section96GridLdConst; ring
    calc Real.log ((dN : ℝ) + 2) ≤ Real.log (3 * (dN : ℝ)) := Real.log_le_log (by linarith) hle
      _ = Real.log 3 + Real.log (dN : ℝ) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ section96GridP4 * L := by
          rw [hexp]
          have h3 : Real.log 3 ≤ Real.log 3 * L := le_mul_of_one_le_right hlog3nn hL1
          linarith [hLd, h3]
  have hd2_poly : ((dN + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ section96GridP4 :=
    section96_le_rpow_of_log_le (by omega) (by omega) (by rw [← hLdef]; exact hd2_log)
  have hkd_log : Real.log (((k + 1) * dN : ℕ) : ℝ) ≤ section96GridPkd * L := by
    have e : (((k + 1) * dN : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (dN : ℝ) := by push_cast; ring
    have hexp : section96GridPkd * L = (Real.log 3 + 1) * L + (1 + section96GridEncConst) * L := by
      unfold section96GridPkd section96GridLdConst; ring
    rw [e, Real.log_mul (by positivity) (by positivity), hexp]
    linarith [hk1log, hLd]
  have hkd_poly : (((k + 1) * dN : ℕ) : ℝ) ≤ (n : ℝ) ^ section96GridPkd :=
    section96_le_rpow_of_log_le (by omega) hkdN1 (by rw [← hLdef]; exact hkd_log)
  -- `c4` atom.
  have hA4raw : Real.log ((Nat.clog 2 (dN + 2) + 1 : ℕ) : ℝ) ≤
      (Real.log (section96GridP4 / Real.log 2 + 2) + 1) * LL := by
    have := section96_log_clog_add_one_le (n := n) (X := dN + 2) (p := section96GridP4)
      hn16 (by omega) section96GridP4_ge_one hd2_poly
    rwa [← hLLdef] at this
  -- `c5` atom (innerDim).
  have hA5raw : Real.log ((section96GridInnerDim k dN : ℕ) : ℝ) ≤
      (Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1) * LL := by
    have := section96_log_four_clog_le (n := n) (M := (k + 1) * dN) (p := section96GridPkd)
      hn16 hkdN1 section96GridPkd_ge_one hkd_poly
    rw [← hLLdef] at this
    simpa [section96GridInnerDim] using this
  -- innerDim `log`-form for the `(j+1)·innerDim` poly.
  have hID_logL : Real.log ((section96GridInnerDim k dN : ℕ) : ℝ) ≤
      (Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1) * L := by
    have hc5nn : (0 : ℝ) ≤ Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1 := by
      have : (0 : ℝ) ≤ Real.log (8 + 4 * section96GridPkd / Real.log 2) := by
        apply Real.log_nonneg
        have : (0 : ℝ) ≤ 4 * section96GridPkd / Real.log 2 :=
          div_nonneg (by linarith [section96GridPkd_ge_one]) hlog2pos.le
        linarith
      linarith
    have := section96_log_le_mul_logn_of_loglog (n := n) (Q := section96GridInnerDim k dN)
      hn16 hc5nn (by rw [← hLLdef]; exact hA5raw)
    rwa [← hLdef] at this
  -- `c7` atom.
  have hA7raw : Real.log (PCP.logNatSize ((k + 1) * dN)) ≤
      (Real.log section96GridPkd + 1) * LL := by
    have := section96_log_logNatSize_le (n := n) (M := (k + 1) * dN) (p := section96GridPkd)
      hn16 section96GridPkd_ge_one hkd_poly
    rwa [← hLLdef] at this
  -- `j+1` and innerDim `log`-forms for the `(j+1)·innerDim` poly.
  have hc3nn : (0 : ℝ) ≤ (Real.log 3 + 1) + Real.log (Cupper + 1) + Kd := by linarith [hCunn]
  have hj_logL : Real.log ((j + 1 : ℕ) : ℝ) ≤
      ((Real.log 3 + 1) + Real.log (Cupper + 1) + Kd) * L :=
    le_trans hA3raw (mul_le_mul_of_nonneg_left hSL hc3nn)
  have hji_log : Real.log (((j + 1) * section96GridInnerDim k dN : ℕ) : ℝ) ≤
      section96GridPji Kd Cupper * L := by
    have e : (((j + 1) * section96GridInnerDim k dN : ℕ) : ℝ)
        = ((j + 1 : ℕ) : ℝ) * ((section96GridInnerDim k dN : ℕ) : ℝ) := by push_cast; ring
    have hexp : section96GridPji Kd Cupper * L
        = ((Real.log 3 + 1) + Real.log (Cupper + 1) + Kd) * L
          + (Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1) * L := by
      unfold section96GridPji; ring
    rw [e, Real.log_mul (by positivity) hidR.ne', hexp]
    linarith [hj_logL, hID_logL]
  have hji_poly : (((j + 1) * section96GridInnerDim k dN : ℕ) : ℝ) ≤
      (n : ℝ) ^ section96GridPji Kd Cupper :=
    section96_le_rpow_of_log_le (by omega)
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (ne_of_gt hidPos)))
      (by rw [← hLdef]; exact hji_log)
  have hji1_log : Real.log (((j + 1) * section96GridInnerDim k dN + 1 : ℕ) : ℝ) ≤
      section96GridPji1 Kd Cupper * L := by
    set M : ℕ := (j + 1) * section96GridInnerDim k dN with hM
    have hMpos : 0 < M := by
      rw [hM]; exact Nat.mul_pos (by omega) hidPos
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    have hle : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by push_cast; linarith
    have hexp : section96GridPji1 Kd Cupper * L
        = Real.log 2 * L + section96GridPji Kd Cupper * L := by
      unfold section96GridPji1; ring
    calc Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (M : ℝ) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ section96GridPji1 Kd Cupper * L := by
          rw [hexp]
          have h2 : Real.log 2 ≤ Real.log 2 * L := le_mul_of_one_le_right hlog2pos.le hL1
          have hMlog : Real.log (M : ℝ) ≤ section96GridPji Kd Cupper * L := by
            rw [hM]; exact hji_log
          linarith [h2, hMlog]
  have hji1_poly : (((j + 1) * section96GridInnerDim k dN + 1 : ℕ) : ℝ) ≤
      (n : ℝ) ^ section96GridPji1 Kd Cupper :=
    section96_le_rpow_of_log_le (by omega) (by omega) (by rw [← hLdef]; exact hji1_log)
  -- `c6` atom.
  have hA6raw : Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k dN + 1) + 1 : ℕ) : ℝ) ≤
      (Real.log (section96GridPji1 Kd Cupper / Real.log 2 + 2) + 1) * LL := by
    have := section96_log_clog_add_one_le (n := n) (X := (j + 1) * section96GridInnerDim k dN + 1)
      (p := section96GridPji1 Kd Cupper) hn16
      (by have : 1 ≤ (j + 1) * section96GridInnerDim k dN := Nat.mul_pos (by omega) hidPos; omega)
      (section96GridPji1_ge_one hKd hCupper) hji1_poly
    rwa [← hLLdef] at this
  -- `c8` atom.
  have hA8raw : Real.log (PCP.logNatSize ((j + 1) * section96GridInnerDim k dN)) ≤
      (Real.log (section96GridPji Kd Cupper) + 1) * LL := by
    have := section96_log_logNatSize_le (n := n) (M := (j + 1) * section96GridInnerDim k dN)
      (p := section96GridPji Kd Cupper) hn16 (section96GridPji_ge_one hKd hCupper) hji_poly
    rwa [← hLLdef] at this
  -- `cgd` atom (gridDim).
  have hgd_le : (gridDim : ℝ) ≤ 8 * L := by
    have hlogb1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hn2)
    have hrp : Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) ≤ Real.logb 2 (n : ℝ) := by
      calc Real.rpow (Real.logb 2 (n : ℝ)) (1 - α)
          ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogb1 (by linarith)
        _ = Real.logb 2 (n : ℝ) := Real.rpow_one _
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ 2 * L := by
      rw [Real.logb, hLdef]
      rw [div_le_iff₀ hlog2pos]
      have hlog2ge : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      nlinarith [Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ) by exact_mod_cast (by omega : 1 ≤ n)), hlog2ge]
    linarith [hGridDimBound, hrp, hlogb_le, hL1]
  have hAgdraw : Real.log (gridDim : ℝ) ≤ (Real.log 8 + 1) * LL := by
    have := section96_log_le_loglog_of_le_const_mul_log (n := n) (x := gridDim) (C := 8)
      hn16 (by norm_num) hgd1 (by rw [← hLdef]; exact hgd_le)
    rwa [← hLLdef] at this
  -- Assemble: each `cᵢ ≤ Ca`, weaken by `mul_le_mul_of_nonneg_right`.
  have hCa : 0 ≤ section96GridAtomBudget Kd Cupper := section96GridAtomBudget_nonneg hKd hCupper
  -- nonnegativity of each summand for the `≤ Ca` weakenings.
  have n1 : (0 : ℝ) ≤ Real.log 3 + 1 := by linarith
  have n2 : (0 : ℝ) ≤ Real.log 2 + Kd := by linarith [hlog2pos]
  have n3 : (0 : ℝ) ≤ (Real.log 3 + 1) + Real.log (Cupper + 1) + Kd := hc3nn
  have n4 : (0 : ℝ) ≤ Real.log (section96GridP4 / Real.log 2 + 2) + 1 := by
    have : (0 : ℝ) ≤ Real.log (section96GridP4 / Real.log 2 + 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ section96GridP4 / Real.log 2 :=
        div_nonneg (by linarith [section96GridP4_ge_one]) hlog2pos.le
      linarith
    linarith
  have n5 : (0 : ℝ) ≤ Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1 := by
    have : (0 : ℝ) ≤ Real.log (8 + 4 * section96GridPkd / Real.log 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ 4 * section96GridPkd / Real.log 2 :=
        div_nonneg (by linarith [section96GridPkd_ge_one]) hlog2pos.le
      linarith
    linarith
  have n6 : (0 : ℝ) ≤ Real.log (section96GridPji1 Kd Cupper / Real.log 2 + 2) + 1 := by
    have : (0 : ℝ) ≤ Real.log (section96GridPji1 Kd Cupper / Real.log 2 + 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ section96GridPji1 Kd Cupper / Real.log 2 :=
        div_nonneg (by linarith [section96GridPji1_ge_one hKd hCupper]) hlog2pos.le
      linarith
    linarith
  have n7 : (0 : ℝ) ≤ Real.log section96GridPkd + 1 := by
    have := Real.log_nonneg section96GridPkd_ge_one; linarith
  have n8 : (0 : ℝ) ≤ Real.log (section96GridPji Kd Cupper) + 1 := by
    have := Real.log_nonneg (section96GridPji_ge_one hKd hCupper); linarith
  have ngd : (0 : ℝ) ≤ Real.log 8 + 1 := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)]
  -- the weakening lemmas `cᵢ ≤ Ca`.
  have le1 : Real.log 3 + 1 ≤ section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n2, n3, n4, n5, n6, n7, n8, ngd]
  have le2 : Real.log 2 + Kd ≤ section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n3, n4, n5, n6, n7, n8, ngd]
  have le3 : (Real.log 3 + 1) + Real.log (Cupper + 1) + Kd ≤ section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n2, n4, n5, n6, n7, n8, ngd]
  have le4 : Real.log (section96GridP4 / Real.log 2 + 2) + 1 ≤ section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n2, n3, n5, n6, n7, n8, ngd]
  have le5 : Real.log (8 + 4 * section96GridPkd / Real.log 2) + 1 ≤
      section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n2, n3, n4, n6, n7, n8, ngd]
  have le6 : Real.log (section96GridPji1 Kd Cupper / Real.log 2 + 2) + 1 ≤
      section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n2, n3, n4, n5, n7, n8, ngd]
  have le7 : Real.log section96GridPkd + 1 ≤ section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n2, n3, n4, n5, n6, n8, ngd]
  have le8 : Real.log (section96GridPji Kd Cupper) + 1 ≤ section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n2, n3, n4, n5, n6, n7, ngd]
  have legd : Real.log 8 + 1 ≤ section96GridAtomBudget Kd Cupper := by
    unfold section96GridAtomBudget; linarith [n1, n2, n3, n4, n5, n6, n7, n8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_trans hA1raw (mul_le_mul_of_nonneg_right le1 hLL0))
      (mul_le_mul_of_nonneg_left hLLS hCa)
  · exact le_trans hA2raw (mul_le_mul_of_nonneg_right le2 hS0)
  · exact le_trans hA3raw (mul_le_mul_of_nonneg_right le3 hS0)
  · exact le_trans (le_trans hA4raw (mul_le_mul_of_nonneg_right le4 hLL0))
      (mul_le_mul_of_nonneg_left hLLS hCa)
  · exact le_trans (le_trans hA5raw (mul_le_mul_of_nonneg_right le5 hLL0))
      (mul_le_mul_of_nonneg_left hLLS hCa)
  · exact le_trans (le_trans hA6raw (mul_le_mul_of_nonneg_right le6 hLL0))
      (mul_le_mul_of_nonneg_left hLLS hCa)
  · exact le_trans (le_trans hA7raw (mul_le_mul_of_nonneg_right le7 hLL0))
      (mul_le_mul_of_nonneg_left hLLS hCa)
  · exact le_trans (le_trans hA8raw (mul_le_mul_of_nonneg_right le8 hLL0))
      (mul_le_mul_of_nonneg_left hLLS hCa)
  · exact le_trans (le_trans hAgdraw (mul_le_mul_of_nonneg_right legd hLL0))
      (mul_le_mul_of_nonneg_left hLLS hCa)

/-- **Consolidated grid atom bounds.**  All nine grid decoding/field-bound polylog atoms are
`≤ section96GridAtomBudget Kd Cupper · loglog n`, where `Kd` is the `Δ`-envelope
(`log Δ ≤ Kd·loglog`) and `Cupper` the `T`-linear constant (`T Δ ≤ Cupper·Δ`).  Used by
`section96_log_decodingDegree_le_scaled`, `section96_log_innerDec_le_scaled`, and
`section96_log_gridFieldBound_le_scaled`.

The `S := loglog n` instance of `section96_grid_atoms_scaled`. -/
theorem section96_grid_atoms {α Kd Cupper : ℝ} {n k j TΔ gridDim gridAlpha Δ : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) (hj : j = k + TΔ)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hlogΔ : Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log (n : ℝ)))
    (hTΔ : (TΔ : ℝ) ≤ Cupper * (Δ : ℝ))
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound : Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    Real.log ((k + 1 : ℕ) : ℝ) ≤ section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log ((Δ + 1 : ℕ) : ℝ) ≤ section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log ((j + 1 : ℕ) : ℝ) ≤ section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log ((Nat.clog 2 (gridDim * (gridAlpha - 1) + 2) + 1 : ℕ) : ℝ) ≤
      section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log ((section96GridInnerDim k (gridDim * (gridAlpha - 1)) : ℕ) : ℝ) ≤
      section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log ((Nat.clog 2 ((j + 1) * section96GridInnerDim k (gridDim * (gridAlpha - 1)) + 1) + 1 : ℕ)
        : ℝ) ≤ section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log (PCP.logNatSize ((k + 1) * (gridDim * (gridAlpha - 1)))) ≤
      section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log (PCP.logNatSize ((j + 1) * section96GridInnerDim k (gridDim * (gridAlpha - 1)))) ≤
      section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log (gridDim : ℝ) ≤ section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) := by
  have hn16 : 16 ≤ n := by omega
  exact section96_grid_atoms_scaled hn hα0 hα4 hk1 hΔ1 hgd1 hga2 hKd hCupper hj hk_logn
    (section96_loglog_ge_one_nat hn16) le_rfl (section96_loglog_le_logn (by omega))
    hlogΔ hTΔ hGridDimBound hGridAlphaLogBound

/-- The `loglog n` envelope for `log(decodingDegree)`. -/
noncomputable def section96GridDecodeEnvelope (Kd Cupper : ℝ) : ℝ :=
  section96GridEncConst + 12 * section96GridAtomBudget Kd Cupper + Real.log 24

/-- The pure-`loglog` envelope for `log(innerDec)` (see `section96_log_innerDec_le_scaled`). -/
noncomputable def section96GridInnerDecEnvelope (Kd Cupper : ℝ) : ℝ :=
  12 * section96GridAtomBudget Kd Cupper + Real.log 24 + Real.log 15

/-- The `loglog n` tail of `log(section96GridFieldBound … + 2)` (the envelope `A` of
`section96_log_fieldCard_combine_scaled`). -/
noncomputable def section96GridFieldAEnvelope (Kd Cupper : ℝ) : ℝ :=
  section96GridFieldBoundLogConstant (section96GridDecodeEnvelope Kd Cupper + Real.log 15)
    (section96GridAtomBudget Kd Cupper)

theorem section96GridDecodeEnvelope_nonneg {Kd Cupper : ℝ} (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) :
    0 ≤ section96GridDecodeEnvelope Kd Cupper := by
  unfold section96GridDecodeEnvelope
  have := section96GridEncConst_nonneg
  have := section96GridAtomBudget_nonneg hKd hCupper
  have h24 : (0 : ℝ) ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  linarith

theorem section96GridInnerDecEnvelope_nonneg {Kd Cupper : ℝ} (hKd : 0 ≤ Kd)
    (hCupper : 0 ≤ Cupper) : 0 ≤ section96GridInnerDecEnvelope Kd Cupper := by
  unfold section96GridInnerDecEnvelope
  have := section96GridAtomBudget_nonneg hKd hCupper
  have h24 : (0 : ℝ) ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have h15 : (0 : ℝ) ≤ Real.log 15 := Real.log_nonneg (by norm_num)
  linarith

set_option maxHeartbeats 4000000 in
/-- **Grid field-data log bounds, at an abstract scale `S`.**  Assembles
`section96_grid_atoms_scaled` through `section96_log_decodingDegree_le_scaled`,
`section96_log_innerDec_le_scaled`, and `section96_log_gridFieldBound_le_scaled` into the three
bounds the size argument needs: `log decodingDegree`, the pure-loglog `log innerDec`, and
`log(section96GridFieldBound … + 2)`. -/
theorem section96_log_gridFieldData_scaled {α Kd Cupper S : ℝ} {n k j TΔ gridDim gridAlpha Δ : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) (hj : j = k + TΔ)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hS1 : 1 ≤ S) (hLLS : Real.log (Real.log (n : ℝ)) ≤ S) (hSL : S ≤ Real.log (n : ℝ))
    (hlogΔ : Real.log (Δ : ℝ) ≤ Kd * S)
    (hTΔ : (TΔ : ℝ) ≤ Cupper * (Δ : ℝ))
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound : Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
          + section96GridDecodeEnvelope Kd Cupper * S ∧
    Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
          / ((k + 1) * (gridDim * (gridAlpha - 1))) : ℕ) : ℝ) ≤
        section96GridInnerDecEnvelope Kd Cupper * S ∧
    Real.log ((section96GridFieldBound gridAlpha k j gridDim
          (section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ)
          (section96GridInnerDim k (gridDim * (gridAlpha - 1)))
          (section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
            / ((k + 1) * (gridDim * (gridAlpha - 1)))) + 2 : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
          + section96GridFieldAEnvelope Kd Cupper * S := by
  have hn16 : 16 ≤ n := by omega
  have hLL0 : 0 ≤ S :=
    le_trans zero_le_one (hS1)
  have hHnn : (0 : ℝ) ≤ (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α := by
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlognpos : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact le_of_lt (mul_pos (Real.rpow_pos_of_pos hlog2pos _) (Real.rpow_pos_of_pos hlognpos _))
  have hCa : 0 ≤ section96GridAtomBudget Kd Cupper := section96GridAtomBudget_nonneg hKd hCupper
  -- atoms
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hAgd⟩ :=
    section96_grid_atoms_scaled (α := α) (n := n) (k := k) (j := j) (TΔ := TΔ)
      (gridDim := gridDim) (gridAlpha := gridAlpha) (Δ := Δ) hn hα0 hα4 hk1 hΔ1 hgd1 hga2 hKd
      hCupper hj hk_logn hS1 hLLS hSL hlogΔ hTΔ hGridDimBound hGridAlphaLogBound
  -- gridEncDeg head bound + positivity.
  have hd1 : 1 ≤ gridDim * (gridAlpha - 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hlogd_head0 := section96_log_gridEncDeg_le (n := n) (gridDim := gridDim)
    (gridAlpha := gridAlpha) hn hα0 hα4 hgd1 hga2 hGridDimBound hGridAlphaLogBound
  -- Lift the `gridEncDeg` head from `loglog n` to the scale `S` (its coefficient is
  -- `section96GridEncConst ≥ 0`, and `loglog n ≤ S`).
  have hlogd_head : Real.log ((gridDim * (gridAlpha - 1) : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) * S := by
    refine le_trans hlogd_head0 (by
      have hc : (0 : ℝ) ≤ 2 * (1 - Real.log (Real.log 2)) + Real.log 2 := by
        have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h2 : Real.log (Real.log 2) < 0 :=
          Real.log_neg (Real.log_pos (by norm_num)) h1
        have h3 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left hLLS hc
      linarith)
  -- decodingDegree ≥ (k+1)·d ≥ 1.
  have hkd_le_dd : (k + 1) * (gridDim * (gridAlpha - 1)) ≤
      section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ := by
    unfold section96GridDecodingDegree
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hkdN1 : 1 ≤ (k + 1) * (gridDim * (gridAlpha - 1)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hd'1 : 1 ≤ section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ :=
    le_trans hkdN1 hkd_le_dd
  have hid1 : 1 ≤ section96GridInnerDim k (gridDim * (gridAlpha - 1)) := by
    rw [section96GridInnerDim]
    have : 1 ≤ Nat.clog 2 ((k + 1) * (gridDim * (gridAlpha - 1)) + 1) :=
      Nat.clog_pos (by norm_num) (by omega)
    omega
  have hidec1 : 1 ≤ section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
      / ((k + 1) * (gridDim * (gridAlpha - 1))) :=
    (Nat.one_le_div_iff (by omega)).mpr hkd_le_dd
  -- log decodingDegree.
  have hlogD : Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + section96GridDecodeEnvelope Kd Cupper * S := by
    have h := section96_log_decodingDegree_le_scaled (α := α) (n := n) (k := k) (j := j)
      (d := gridDim * (gridAlpha - 1)) (Δ := Δ) (hS1) hd1 hCa
      hlogd_head hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8
    unfold section96GridDecodeEnvelope section96GridEncConst
    exact h
  -- pure-loglog log innerDec.
  have hlogID : Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
        / ((k + 1) * (gridDim * (gridAlpha - 1))) : ℕ) : ℝ) ≤
      section96GridInnerDecEnvelope Kd Cupper * S := by
    have h := section96_log_innerDec_le_scaled (k := k) (j := j)
      (d := gridDim * (gridAlpha - 1)) (Δ := Δ) (hS1) hd1 hCa
      hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8
    unfold section96GridInnerDecEnvelope
    exact h
  refine ⟨hlogD, hlogID, ?_⟩
  -- field bound.
  have hCdf : 0 ≤ section96GridDecodeEnvelope Kd Cupper + Real.log 15 := by
    have := section96GridDecodeEnvelope_nonneg hKd hCupper
    have h15 : (0 : ℝ) ≤ Real.log 15 := Real.log_nonneg (by norm_num)
    linarith
  have hlogd' : Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (section96GridDecodeEnvelope Kd Cupper + Real.log 15) * S := by
    have h15 : (0 : ℝ) ≤ Real.log 15 * S :=
      mul_nonneg (Real.log_nonneg (by norm_num)) hLL0
    have hexp : (section96GridDecodeEnvelope Kd Cupper + Real.log 15) * S
        = section96GridDecodeEnvelope Kd Cupper * S
          + Real.log 15 * S := by ring
    rw [hexp]; linarith [hlogD]
  have hloginnerDec : Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
        / ((k + 1) * (gridDim * (gridAlpha - 1))) : ℕ) : ℝ) ≤
      (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
        + (section96GridDecodeEnvelope Kd Cupper + Real.log 15) * S := by
    have hIle : section96GridInnerDecEnvelope Kd Cupper ≤
        section96GridDecodeEnvelope Kd Cupper + Real.log 15 := by
      unfold section96GridInnerDecEnvelope section96GridDecodeEnvelope
      have := section96GridEncConst_nonneg
      linarith
    have := mul_le_mul_of_nonneg_right hIle hLL0
    linarith [hlogID, hHnn]
  have h := section96_log_gridFieldBound_le_scaled (α := α) (n := n) (gridAlpha := gridAlpha)
    (k := k) (j := j) (gridDim := gridDim)
    (d' := section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ)
    (innerDim := section96GridInnerDim k (gridDim * (gridAlpha - 1)))
    (innerDec := section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
      / ((k + 1) * (gridDim * (gridAlpha - 1))))
    (hS1) hn16 hCa hCdf hd'1 hgd1 hid1 (by omega) hidec1
    hGridAlphaLogBound hlogd' hloginnerDec hA1 hA3 hAgd hA5
  exact h


set_option maxHeartbeats 400000 in
/-- **Grid field-data log bounds.**  Assembles the grid atoms through
`section96_log_decodingDegree_le_scaled`, `section96_log_innerDec_le_scaled` and
`section96_log_gridFieldBound_le_scaled` into the three bounds the size argument needs:
`log decodingDegree`, the pure-loglog `log innerDec`, and `log (section96GridFieldBound … + 2)`.

The `S := loglog n` instance of `section96_log_gridFieldData_scaled`. -/
theorem section96_log_gridFieldData {α Kd Cupper : ℝ} {n k j TΔ gridDim gridAlpha Δ : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) (hj : j = k + TΔ)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hlogΔ : Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log (n : ℝ)))
    (hTΔ : (TΔ : ℝ) ≤ Cupper * (Δ : ℝ))
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound : Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
          + section96GridDecodeEnvelope Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log ((section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
          / ((k + 1) * (gridDim * (gridAlpha - 1))) : ℕ) : ℝ) ≤
        section96GridInnerDecEnvelope Kd Cupper * Real.log (Real.log (n : ℝ)) ∧
    Real.log ((section96GridFieldBound gridAlpha k j gridDim
          (section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ)
          (section96GridInnerDim k (gridDim * (gridAlpha - 1)))
          (section96GridDecodingDegree k j (gridDim * (gridAlpha - 1)) Δ
            / ((k + 1) * (gridDim * (gridAlpha - 1)))) + 2 : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α
          + section96GridFieldAEnvelope Kd Cupper * Real.log (Real.log (n : ℝ)) := by
  have hn16 : 16 ≤ n := by omega
  exact section96_log_gridFieldData_scaled hn hα0 hα4 hk1 hΔ1 hgd1 hga2 hKd hCupper hj
    hk_logn (section96_loglog_ge_one_nat hn16) le_rfl (section96_loglog_le_logn (by omega))
    hlogΔ hTΔ hGridDimBound hGridAlphaLogBound
/-- **`k`-scale ≤ `2·log n`.**  `section96TupleScale α n = (logb 2 n)^α ≤ logb 2 n ≤ 2·log n` for
`n ≥ 16`, `α ≤ 1`.  Converts the `k ≤ scale` parameter-range bound into the `k ≤ 2·log n` atom input. -/
theorem section96_tupleScale_le_two_logn {α : ℝ} {n : ℕ} (hn : 16 ≤ n) (hα1 : α ≤ 1) :
    section96TupleScale α n ≤ 2 * Real.log (n : ℝ) := by
  unfold section96TupleScale PCP.logInputSize
  have hmax : Nat.max n 2 = n := Nat.max_eq_left (by omega)
  rw [hmax]
  set L : ℝ := Real.log (n : ℝ) with hL
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : 1 ≤ L := by rw [hL]; exact section96_logn_ge_one_nat hn
  have hlogb1 : 1 ≤ L / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]; nlinarith [hL1, Real.log_two_lt_d9]
  have hrp : Real.rpow (L / Real.log 2) α ≤ L / Real.log 2 := by
    calc Real.rpow (L / Real.log 2) α
        ≤ Real.rpow (L / Real.log 2) (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogb1 hα1
      _ = L / Real.log 2 := Real.rpow_one _
  have hdiv : L / Real.log 2 ≤ 2 * L := by
    rw [div_le_iff₀ hlog2pos]; nlinarith [hL1, Real.log_two_gt_d9]
  linarith [hrp, hdiv]

/-! ### Log toolkit for the aligned selector

Small `Real.log` helpers plus the `section96FieldScale` log envelope, used for the field and
subfield log bounds behind `theorem14InstanceData_of_chain`.  All are stated over the grid
formulas themselves, so they apply through the `rfl` lemmas of
`PCP.MRTwoQuery.Theorem14.AlignedSelector` that expose the aligned definitions. -/

/-- **`+2` log monotonicity** (Nat).  `log(a+2) ≤ log(b+2)` for `a ≤ b`. -/
theorem section96_log_add_two_mono {a b : ℕ} (h : a ≤ b) :
    Real.log ((a + 2 : ℕ) : ℝ) ≤ Real.log ((b + 2 : ℕ) : ℝ) :=
  Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))

/-- **`x·y + 2` log split.**  `log(x·y+2) ≤ log 3 + log x + log y` for `x, y ≥ 1`
(`x·y+2 ≤ 3·x·y`). -/
theorem section96_log_mul_add_two_le {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.log ((x * y + 2 : ℕ) : ℝ) ≤ Real.log 3 + Real.log (x : ℝ) + Real.log (y : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hle : (x * y + 2 : ℕ) ≤ 3 * (x * y) := by nlinarith [hx, hy]
  calc Real.log ((x * y + 2 : ℕ) : ℝ)
      ≤ Real.log ((3 * (x * y) : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hle)
    _ = Real.log 3 + Real.log (x : ℝ) + Real.log (y : ℝ) := by
        push_cast
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (ne_of_gt hxR) (ne_of_gt hyR)]
        ring

/-- **`x + 1` log bound.**  `log(x+1) ≤ log 2 + log x` for `x ≥ 1` (`x+1 ≤ 2x`). -/
theorem section96_log_add_one_le {x : ℕ} (hx : 1 ≤ x) :
    Real.log ((x + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hle : (x + 1 : ℕ) ≤ 2 * x := by omega
  calc Real.log ((x + 1 : ℕ) : ℝ)
      ≤ Real.log ((2 * x : ℕ) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hle)
    _ = Real.log 2 + Real.log (x : ℝ) := by
        push_cast
        rw [Real.log_mul (by norm_num) (ne_of_gt hxR)]

/-- **`Bindep`-shape domination** by the grid field bound: the three `d'`-independent branches
of `section96GridFieldBound` (grid alphabet, half-field arity `2j+2`, inner eighth-root) collect
into its `max`-tree, for any `d'`/`innerDec` arguments. -/
theorem section96_bindep_le_gridFieldBound
    (gridAlpha k j m d' innerDim innerDec : ℕ) :
    max gridAlpha (max (2 * j + 2) ((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8)) ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDec :=
  max_le (section96GridFieldBound_gridAlpha_le gridAlpha k j m d' innerDim innerDec)
    (max_le (section96GridFieldBound_two_j_add_two_le gridAlpha k j m d' innerDim innerDec)
      (section96GridFieldBound_innerRoot1_le gridAlpha k j m d' innerDim innerDec))

/-- The fixed additive log constant of the `section96FieldScale` envelope
(`log(4B⁴+1) + 4·log(32B²) + log 262145`, `B = section96AbsorbBase`). -/
noncomputable def section96FieldScaleLogConstant : ℝ :=
  Real.log (4 * (section96AbsorbBase : ℝ) ^ 4 + 1)
    + 4 * Real.log (32 * (section96AbsorbBase : ℝ) ^ 2)
    + Real.log 262145

theorem section96FieldScaleLogConstant_nonneg : 0 ≤ section96FieldScaleLogConstant := by
  unfold section96FieldScaleLogConstant
  have hB : (1 : ℝ) ≤ (section96AbsorbBase : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp section96AbsorbBase_pos)
  have hB4 : (1 : ℝ) ≤ (section96AbsorbBase : ℝ) ^ 4 := one_le_pow₀ hB
  have hB2 : (1 : ℝ) ≤ (section96AbsorbBase : ℝ) ^ 2 := one_le_pow₀ hB
  have h1 : (0 : ℝ) ≤ Real.log (4 * (section96AbsorbBase : ℝ) ^ 4 + 1) :=
    Real.log_nonneg (by linarith)
  have h2 : (0 : ℝ) ≤ Real.log (32 * (section96AbsorbBase : ℝ) ^ 2) :=
    Real.log_nonneg (by linarith)
  have h3 : (0 : ℝ) ≤ Real.log 262145 := Real.log_nonneg (by norm_num)
  linarith

/-- **`section96FieldScale` log envelope.**  All five branches of the aligned combined-scale
structural component are pure polylog: given the atom bounds `log(k+1), log(j+1), log m,
log innerDim ≤ Ca·LL` (with `LL ≥ 1` — at the call sites `LL = loglog n`), the whole scale has
`log ≤ (5·Ca + section96FieldScaleLogConstant)·LL`. -/
theorem section96_log_fieldScale_le {Ca LL : ℝ} {k j m innerDim : ℕ}
    (hgd1 : 1 ≤ m) (hid1 : 1 ≤ innerDim) (hCa : 0 ≤ Ca) (hLL1 : 1 ≤ LL)
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Ca * LL)
    (hA3 : Real.log ((j + 1 : ℕ) : ℝ) ≤ Ca * LL)
    (hAgd : Real.log (m : ℝ) ≤ Ca * LL)
    (hAid : Real.log (innerDim : ℝ) ≤ Ca * LL) :
    Real.log ((section96FieldScale k j m innerDim : ℕ) : ℝ) ≤
      (5 * Ca + section96FieldScaleLogConstant) * LL := by
  have hLL0 : (0 : ℝ) ≤ LL := le_trans zero_le_one hLL1
  have hB : (1 : ℝ) ≤ (section96AbsorbBase : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp section96AbsorbBase_pos)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hgd1
  have hidR : (0 : ℝ) < (innerDim : ℝ) := by exact_mod_cast hid1
  have hB4 : (1 : ℝ) ≤ (section96AbsorbBase : ℝ) ^ 4 := one_le_pow₀ hB
  have hB2 : (1 : ℝ) ≤ (section96AbsorbBase : ℝ) ^ 2 := one_le_pow₀ hB
  set c1 : ℝ := Real.log (4 * (section96AbsorbBase : ℝ) ^ 4 + 1) with hc1def
  set c2 : ℝ := Real.log (32 * (section96AbsorbBase : ℝ) ^ 2) with hc2def
  have hc1 : 0 ≤ c1 := Real.log_nonneg (by linarith)
  have hc2 : 0 ≤ c2 := Real.log_nonneg (by linarith)
  have hc3 : (0 : ℝ) ≤ Real.log 262145 := Real.log_nonneg (by norm_num)
  have hRHS : section96FieldScaleLogConstant = c1 + 4 * c2 + Real.log 262145 := rfl
  have hA1' : Real.log ((k : ℝ) + 1) ≤ Ca * LL := by push_cast at hA1; exact hA1
  have hA3' : Real.log ((j : ℝ) + 1) ≤ Ca * LL := by push_cast at hA3; exact hA3
  unfold section96FieldScale
  refine section96_log_max_le ?_ (section96_log_max_le ?_
    (section96_log_max_le ?_ (section96_log_max_le ?_ ?_)))
  · -- (k+1)·(4B⁴+1)
    have e : (((k + 1) * (4 * section96AbsorbBase ^ 4 + 1) : ℕ) : ℝ)
        = ((k : ℝ) + 1) * (4 * (section96AbsorbBase : ℝ) ^ 4 + 1) := by push_cast; ring
    rw [e, Real.log_mul (by positivity) (by positivity), ← hc1def, hRHS]
    nlinarith [hA1', hc1, hc2, hc3, hCa, hLL1]
  · -- m·(4B²m)⁴
    have e : ((m * (32 * section96AbsorbBase ^ 2 * m) ^ 4 : ℕ) : ℝ)
        = (m : ℝ) * (32 * (section96AbsorbBase : ℝ) ^ 2 * (m : ℝ)) ^ 4 := by push_cast; ring
    rw [e, Real.log_mul (ne_of_gt hmR) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (ne_of_gt hmR), ← hc2def, hRHS,
      show ((4 : ℕ) : ℝ) = 4 from by norm_num]
    nlinarith [hAgd, hc1, hc2, hc3, hCa, hLL1]
  · -- 262145
    have e : ((262145 : ℕ) : ℝ) = (262145 : ℝ) := by norm_num
    rw [e, hRHS]
    nlinarith [hc1, hc2, hc3, hCa, hLL1]
  · -- (j+1)·(4B⁴+1)
    have e : (((j + 1) * (4 * section96AbsorbBase ^ 4 + 1) : ℕ) : ℝ)
        = ((j : ℝ) + 1) * (4 * (section96AbsorbBase : ℝ) ^ 4 + 1) := by push_cast; ring
    rw [e, Real.log_mul (by positivity) (by positivity), ← hc1def, hRHS]
    nlinarith [hA3', hc1, hc2, hc3, hCa, hLL1]
  · -- innerDim·(4B²·innerDim)⁴
    have e : ((innerDim * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4 : ℕ) : ℝ)
        = (innerDim : ℝ) * (32 * (section96AbsorbBase : ℝ) ^ 2 * (innerDim : ℝ)) ^ 4 := by
      push_cast; ring
    rw [e, Real.log_mul (ne_of_gt hidR) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (ne_of_gt hidR), ← hc2def, hRHS,
      show ((4 : ℕ) : ℝ) = 4 from by norm_num]
    nlinarith [hAid, hc1, hc2, hc3, hCa, hLL1]

/-! ### Regime threshold: `M·loglog n + log 2 ≤ (logb 2 n)^α · log 2` for `n ≥ n₀` -/

/-- Concrete regime threshold for the loglog-vs-power comparison.  For
`n ≥ section96RegimeThreshold M α` (with `0 < α ≤ 1`, `0 ≤ M`) we get
`M·log(log n) + log 2 ≤ (logb 2 n)^α · log 2` (`section96_regime_loglog_le`). -/
noncomputable def section96RegimeThreshold (M α : ℝ) : ℕ :=
  max 65536 (Nat.ceil (Real.exp (Real.rpow (max 2 (4 * (M + 1) / (α * Real.log 2))) (2 / α))))

theorem section96RegimeThreshold_ge_65536 (M α : ℝ) : 65536 ≤ section96RegimeThreshold M α :=
  le_max_left _ _

/-- Step 1: `x ≥ W^{2/α}` forces `W ≤ x^{α/2}`. -/
theorem section96_regime_rpow_step {α W x : ℝ} (hα0 : 0 < α) (hW0 : 0 ≤ W)
    (hx : Real.rpow W (2 / α) ≤ x) : W ≤ Real.rpow x (α / 2) := by
  have h0 : (0 : ℝ) ≤ Real.rpow W (2 / α) := Real.rpow_nonneg hW0 _
  have hmono : (W ^ (2 / α) : ℝ) ^ (α / 2) ≤ x ^ (α / 2) :=
    Real.rpow_le_rpow h0 hx (by positivity : (0:ℝ) ≤ α / 2)
  have hexp : (2 / α) * (α / 2) = 1 := by field_simp
  rw [← Real.rpow_mul hW0, hexp, Real.rpow_one] at hmono
  exact hmono

/-- Step 2 core: `M·log x + log 2 ≤ x^α · log 2` once `x^{α/2} ≥ max 2 (4(M+1)/(α log 2))`. -/
theorem section96_regime_core {α M x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hx1 : 1 ≤ x)
    (hW : max 2 (4 * (M + 1) / (α * Real.log 2)) ≤ Real.rpow x (α / 2)) :
    M * Real.log x + Real.log 2 ≤ Real.rpow x α * Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  set y : ℝ := Real.rpow x (α / 2) with hy
  have hy1 : (1 : ℝ) ≤ y := Real.one_le_rpow hx1 (by positivity)
  have hsplit : Real.rpow x α = y * y := by
    have h : (x : ℝ) ^ α = x ^ (α / 2) * x ^ (α / 2) := by
      rw [← Real.rpow_add (by linarith : (0:ℝ) < x)]
      norm_num
    exact h
  have hlogx : Real.log x ≤ (2 / α) * y := by
    have h := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ x)
      (by positivity : (0:ℝ) < α / 2)
    have he : x ^ (α / 2) / (α / 2) = (2 / α) * (x ^ (α / 2)) := by
      field_simp
    rw [he] at h
    exact h
  have hWy : 4 * (M + 1) / (α * Real.log 2) ≤ y := le_trans (le_max_right _ _) hW
  have h2y : (2 : ℝ) ≤ y := le_trans (le_max_left _ _) hW
  have h4 : 4 * (M + 1) ≤ y * (α * Real.log 2) := by
    rw [div_le_iff₀ (mul_pos hα0 hlog2)] at hWy; exact hWy
  have hMlogx : M * Real.log x ≤ M * ((2 / α) * y) :=
    mul_le_mul_of_nonneg_left hlogx hM
  have h2a1 : (1 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hα0]; linarith
  have hlog2y : Real.log 2 ≤ (2 / α) * y := by nlinarith
  have hstep1 : M * Real.log x + Real.log 2 ≤ (M + 1) * ((2 / α) * y) := by nlinarith
  have hstep2 : (M + 1) * (2 / α) ≤ y * Real.log 2 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_eq_mul_inv,
      show (M + 1) * (2 * α⁻¹) * 2 = (4 * (M + 1)) * α⁻¹ by ring,
      ← div_eq_mul_inv, div_le_iff₀ hα0]
    nlinarith [h4]
  have hy0 : (0 : ℝ) ≤ y := by linarith
  calc M * Real.log x + Real.log 2 ≤ (M + 1) * ((2 / α) * y) := hstep1
    _ = ((M + 1) * (2 / α)) * y := by ring
    _ ≤ (y * Real.log 2 / 2) * y := mul_le_mul_of_nonneg_right hstep2 hy0
    _ ≤ y * y * Real.log 2 := by nlinarith
    _ = Real.rpow x α * Real.log 2 := by rw [hsplit]

/-- The assembled regime comparison at the concrete threshold. -/
theorem section96_regime_loglog_le {M α : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hn : section96RegimeThreshold M α ≤ n) :
    M * Real.log (Real.log (n : ℝ)) + Real.log 2 ≤
      Real.rpow (Real.logb 2 (n : ℝ)) α * Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (65536 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (section96RegimeThreshold_ge_65536 M α) hn
  set x : ℝ := Real.log (n : ℝ) with hxdef
  have hx1 : (1 : ℝ) ≤ x := by
    rw [hxdef, show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_le_log (Real.exp_pos 1)
      (le_trans (by have := Real.exp_one_lt_d9; linarith) hnR)
  set W : ℝ := max 2 (4 * (M + 1) / (α * Real.log 2)) with hWdef
  have hW0 : (0 : ℝ) ≤ W := le_trans (by norm_num) (le_max_left _ _)
  have hceil : Nat.ceil (Real.exp (Real.rpow W (2 / α))) ≤ n :=
    le_trans (le_max_right _ _) hn
  have hexp_le : Real.exp (Real.rpow W (2 / α)) ≤ (n : ℝ) := by
    calc Real.exp (Real.rpow W (2 / α))
        ≤ (Nat.ceil (Real.exp (Real.rpow W (2 / α))) : ℝ) := Nat.le_ceil _
      _ ≤ (n : ℝ) := by exact_mod_cast hceil
  have hxW : Real.rpow W (2 / α) ≤ x := by
    rw [hxdef, ← Real.log_exp (Real.rpow W (2 / α))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hWy : W ≤ Real.rpow x (α / 2) := section96_regime_rpow_step hα0 hW0 hxW
  have hcore : M * Real.log x + Real.log 2 ≤ Real.rpow x α * Real.log 2 :=
    section96_regime_core hα0 hα1 hM hx1 (hWdef ▸ hWy)
  have hlogn0 : (0 : ℝ) ≤ x := by linarith
  have hℓ : x ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, hxdef, le_div_iff₀ hlog2]
    have hl21 : Real.log 2 ≤ 1 :=
      le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    nlinarith
  have hrpow_mono : Real.rpow x α ≤ Real.rpow (Real.logb 2 (n : ℝ)) α :=
    Real.rpow_le_rpow hlogn0 hℓ (le_of_lt hα0)
  exact le_trans hcore (mul_le_mul_of_nonneg_right hrpow_mono (le_of_lt hlog2))

end

end
end PCP.MRTwoQuery
