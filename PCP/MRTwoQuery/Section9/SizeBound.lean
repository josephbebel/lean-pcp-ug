import PCP.MRTwoQuery.Section9.Lemma95ProductBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The six factor bounds for the §9.6 size estimate

In the proof of Theorem 14 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error", the
size of the construction is a product of six factors, each of which must be at most `R^{bᵢ}`
with `∑ bᵢ ≤ ov`, where `R = max n 2` and `ov = theorem14Overhead n` is the `n^{o(1)}` overhead
exponent.  This file reduces each factor bound to one logarithmic inequality of the form
`(exponent) · log(base) ≤ (ov / 6) · log R`, and `section96_sixFactorBudget` assembles the six
factor bounds, with `bᵢ = ov/6`, in the form used by
`theorem14_almostLinearSize_factorExponents_grid`.

The six factors, in that order:
* `b0`: `|F|^m ≤ n · R^{b0}` (the dominant grid factor; `m·log|F| ≤ log n + (ov/6)·log R`),
* `b1`: `|F|^{cOuter} ≤ R^{b1}` (the §9.3 outer exponent),
* `b2`: `|𝕂|^{2m} ≤ R^{b2}` (the subfield),
* `b3`: `Δ^4 ≤ R^{b3}`,
* `b4`: `|F|^{w+1} ≤ R^{b4}` (the inner tuple count),
* `b5`: `|F|^{cInner·binom(w+e',w)} · Δ ≤ R^{b5}` (the inner monomial count, with `Δ`).

The lemmas `section96_b0_logb_bridge`, `section96_factor_log_bridge` and
`section96_b5_log_bridge` reduce the logarithmic inequalities further to bounds on the exponents
and on the logarithms of the bases, as supplied by the §9.6 grid parameters
(`Section96SelectedGridParametersFor`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open scoped Real

/-- The `b0` factor bound: if `|F|, n ≥ 1`, `R > 1` and `m·log|F| ≤ log n + (ov/6)·log R`, then
`|F|^m ≤ n · R^{ov/6}`.

Unlike the other five factors, this one carries the leading `n`, because the dominant grid term is
`|F|^m ≈ n^{1+o(1)}`; the hypothesis bounds the `o(1)` excess.  The proof compares logarithms. -/
theorem section96_b0_budget
    {fF m n : ℕ} {R ov : ℝ}
    (hfF : 1 ≤ fF) (hn : 1 ≤ n) (hR : 1 < R)
    (hlog : (m : ℝ) * Real.log (fF : ℝ) ≤ Real.log (n : ℝ) + (ov / 6) * Real.log R) :
    ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow R (ov / 6) := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hfFpos : (0 : ℝ) < (fF : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hfF
  have hprodpos : (0 : ℝ) < (n : ℝ) * Real.rpow R (ov / 6) :=
    mul_pos hnpos (Real.rpow_pos_of_pos hRpos _)
  have hpowpos : (0 : ℝ) < ((fF ^ m : ℕ) : ℝ) := by
    have : (0 : ℝ) < (fF : ℝ) ^ m := pow_pos hfFpos m
    rwa [Nat.cast_pow]
  rw [← Real.log_le_log_iff hpowpos hprodpos]
  have hlhseq : Real.log ((fF ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (fF : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hrhseq : Real.log ((n : ℝ) * Real.rpow R (ov / 6)) =
      Real.log (n : ℝ) + (ov / 6) * Real.log R := by
    rw [@Real.log_mul (n : ℝ) (Real.rpow R (ov / 6)) hnpos.ne'
      (ne_of_gt (Real.rpow_pos_of_pos hRpos (ov / 6)))]
    congr 1
    exact Real.log_rpow hRpos (ov / 6)
  rw [hlhseq, hrhseq]
  exact hlog

/-- Factor bound for a real power: if `A ≥ 1`, `R > 1` and `e · log A ≤ (ov/6) · log R`, then
`A^e ≤ R^{ov/6}`.  It is used for the factors `|F|^{cOuter}` and `|𝕂|^{2m}`. -/
theorem section96_rpow_factor_budget
    {A R e ov : ℝ}
    (hA : 1 ≤ A) (hR : 1 < R)
    (hlog : e * Real.log A ≤ (ov / 6) * Real.log R) :
    Real.rpow A e ≤ Real.rpow R (ov / 6) :=
  rpow_le_rpow_of_log_le hA hR hlog

/-- Factor bound for a natural power: if `R > 1` and `j · log A ≤ (ov/6) · log R`, then
`A^j ≤ R^{ov/6}`.  It is used for the factors `Δ^4` and `|F|^{w+1}`. -/
theorem section96_natPow_factor_budget
    {A : ℕ} {R ov : ℝ} {j : ℕ}
    (hR : 1 < R)
    (hlog : (j : ℝ) * Real.log (A : ℝ) ≤ (ov / 6) * Real.log R) :
    ((A : ℝ) ^ j) ≤ Real.rpow R (ov / 6) :=
  natPow_le_rpow_of_log_le hR hlog

/-- The `b5` factor bound: if `|F|, Δ ≥ 1`, `R > 1` and `e·log|F| + log Δ ≤ (ov/6)·log R`, then
`|F|^e · Δ ≤ R^{ov/6}`.  In the application `e = cInner·binom(w+e',w)`. -/
theorem section96_b5_budget
    {fF Δ : ℕ} {e R ov : ℝ}
    (hfF : 1 ≤ fF) (hΔ : 1 ≤ Δ) (hR : 1 < R)
    (hlog : e * Real.log (fF : ℝ) + Real.log (Δ : ℝ) ≤ (ov / 6) * Real.log R) :
    Real.rpow (fF : ℝ) e * (Δ : ℝ) ≤ Real.rpow R (ov / 6) := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hfFpos : (0 : ℝ) < (fF : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hfF
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hΔ
  have hrpowpos : (0 : ℝ) < Real.rpow (fF : ℝ) e := Real.rpow_pos_of_pos hfFpos _
  apply Real.le_rpow_of_log_le hRpos
  have hlogrpow : Real.log (Real.rpow (fF : ℝ) e) = e * Real.log (fF : ℝ) :=
    Real.log_rpow hfFpos e
  have hlogeq : Real.log (Real.rpow (fF : ℝ) e * (Δ : ℝ)) =
      e * Real.log (fF : ℝ) + Real.log (Δ : ℝ) := by
    rw [Real.log_mul hrpowpos.ne' hΔpos.ne', hlogrpow]
  rw [hlogeq]
  exact hlog

/-- Conversion of the `b0` grid bound from base-2 to natural logarithms: if
`m·logb 2 h ≤ logb 2 n + excess` and `(log 2)·excess ≤ (ov/6)·log R`, then
`m·log h ≤ log n + (ov/6)·log R`, the hypothesis of `section96_b0_budget`.

The first hypothesis has the form of the field `grid_log_near_tight` of
`Section96SelectedGridParametersFor`, with `excess = ℓ^{1-α} + 6ℓ^α + 6` and `ℓ = logb 2 n`.
Multiplying it by `log 2 > 0` and using `log 2 · logb 2 x = log x` gives
`m·log h ≤ log n + (log 2)·excess`, and the second hypothesis bounds the excess. -/
theorem section96_b0_logb_bridge
    {mR hR nR excess ov logR : ℝ}
    (hgrid : mR * Real.logb 2 hR ≤ Real.logb 2 nR + excess)
    (hexcess : Real.log 2 * excess ≤ (ov / 6) * logR) :
    mR * Real.log hR ≤ Real.log nR + (ov / 6) * logR := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hgrid (le_of_lt hlog2_pos)
  -- `log 2 · logb 2 x = log x`.
  have hlogbh : Real.log 2 * Real.logb 2 hR = Real.log hR := by
    rw [← Real.log_div_log, mul_div_assoc', mul_comm, mul_div_assoc,
      div_self (ne_of_gt hlog2_pos), mul_one]
  have hlogbn : Real.log 2 * Real.logb 2 nR = Real.log nR := by
    rw [← Real.log_div_log, mul_div_assoc', mul_comm, mul_div_assoc,
      div_self (ne_of_gt hlog2_pos), mul_one]
  have hLHS : Real.log 2 * (mR * Real.logb 2 hR) = mR * Real.log hR := by
    rw [← mul_assoc, mul_comm (Real.log 2) mR, mul_assoc, hlogbh]
  have hRHS : Real.log 2 * (Real.logb 2 nR + excess) =
      Real.log nR + Real.log 2 * excess := by
    rw [mul_add, hlogbn]
  rw [hLHS, hRHS] at hmul
  calc mR * Real.log hR ≤ Real.log nR + Real.log 2 * excess := hmul
    _ ≤ Real.log nR + (ov / 6) * logR := by linarith [hexcess]

/-- Logarithmic bound for a capped exponent: if `0 ≤ exp ≤ cap`, `0 ≤ log base ≤ logBaseBd` and
`cap · logBaseBd ≤ (ov/6) · log R`, then `exp · log base ≤ (ov/6) · log R`.  It applies to the
factors `b1` to `b4`. -/
theorem section96_factor_log_bridge
    {exp cap logBase logBaseBd ov logR : ℝ}
    (hexp_nonneg : 0 ≤ exp) (hexp_cap : exp ≤ cap)
    (hlogBase_nonneg : 0 ≤ logBase) (hlogBase_bd : logBase ≤ logBaseBd)
    (hbudget : cap * logBaseBd ≤ (ov / 6) * logR) :
    exp * logBase ≤ (ov / 6) * logR := by
  have hcap_nonneg : 0 ≤ cap := le_trans hexp_nonneg hexp_cap
  have hlogBaseBd_nonneg : 0 ≤ logBaseBd := le_trans hlogBase_nonneg hlogBase_bd
  calc exp * logBase ≤ cap * logBaseBd :=
        mul_le_mul hexp_cap hlogBase_bd hlogBase_nonneg hcap_nonneg
    _ ≤ (ov / 6) * logR := hbudget

/-- Logarithmic bound for the `b5` factor `|F|^{exp} · Δ`: if `0 ≤ exp ≤ cap`,
`0 ≤ log|F| ≤ logFBd`, `log Δ ≤ logΔBd` and `cap · logFBd + logΔBd ≤ (ov/6) · log R`, then
`exp · log|F| + log Δ ≤ (ov/6) · log R`.  This is `section96_factor_log_bridge` with the extra
term `log Δ`. -/
theorem section96_b5_log_bridge
    {exp cap logF logFBd logΔ logΔBd ov logR : ℝ}
    (hexp_nonneg : 0 ≤ exp) (hexp_cap : exp ≤ cap)
    (hlogF_nonneg : 0 ≤ logF) (hlogF_bd : logF ≤ logFBd)
    (hlogΔ_bd : logΔ ≤ logΔBd)
    (hbudget : cap * logFBd + logΔBd ≤ (ov / 6) * logR) :
    exp * logF + logΔ ≤ (ov / 6) * logR := by
  have hcap_nonneg : 0 ≤ cap := le_trans hexp_nonneg hexp_cap
  have hlogFBd_nonneg : 0 ≤ logFBd := le_trans hlogF_nonneg hlogF_bd
  have hfield : exp * logF ≤ cap * logFBd :=
    mul_le_mul hexp_cap hlogF_bd hlogF_nonneg hcap_nonneg
  linarith [hfield, hlogΔ_bd, hbudget]

/-- The six factor bounds of the Theorem 14 size estimate.  Given `|F|, |𝕂|, Δ, n ≥ 1`, `R > 1`
and the six logarithmic inequalities `hlog0`–`hlog5`, there exist `b0, …, b5` with
`b0 + ⋯ + b5 ≤ ov` and
`|F|^m ≤ n·R^{b0}`, `|F|^{cOuter} ≤ R^{b1}`, `|𝕂|^{2m} ≤ R^{b2}`, `Δ^4 ≤ R^{b3}`,
`|F|^{w+1} ≤ R^{b4}` and `|F|^{cInner·binomExp} · Δ ≤ R^{b5}`, the form used by
`theorem14_almostLinearSize_factorExponents_grid`.  All `bᵢ` are `ov/6`, so the sum is `ov` by
`six_budget_split`. -/
theorem section96_sixFactorBudget
    {fF kK Δ : ℕ} {m : ℕ} {wexp : ℕ} {cOuter cInner binomExp R ov : ℝ}
    (hfF : 1 ≤ fF) (hkK : 1 ≤ kK) (hΔ : 1 ≤ Δ)
    (hR : 1 < R)
    (n : ℕ) (hn1 : 1 ≤ n)
    -- the six logarithmic inequalities
    (hlog0 : (m : ℝ) * Real.log (fF : ℝ) ≤ Real.log (n : ℝ) + (ov / 6) * Real.log R)
    (hlog1 : cOuter * Real.log (fF : ℝ) ≤ (ov / 6) * Real.log R)
    (hlog2 : (2 * (m : ℝ)) * Real.log (kK : ℝ) ≤ (ov / 6) * Real.log R)
    (hlog3 : ((4 : ℕ) : ℝ) * Real.log (Δ : ℝ) ≤ (ov / 6) * Real.log R)
    (hlog4 : ((wexp + 1 : ℕ) : ℝ) * Real.log (fF : ℝ) ≤ (ov / 6) * Real.log R)
    (hlog5 :
      (cInner * binomExp) * Real.log (fF : ℝ) + Real.log (Δ : ℝ) ≤ (ov / 6) * Real.log R) :
    ∃ b0 b1 b2 b3 b4 b5 : ℝ,
      b0 + b1 + b2 + b3 + b4 + b5 ≤ ov ∧
      ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow R b0 ∧
      Real.rpow (fF : ℝ) cOuter ≤ Real.rpow R b1 ∧
      Real.rpow (kK : ℝ) (2 * (m : ℝ)) ≤ Real.rpow R b2 ∧
      ((Δ : ℝ) ^ (4 : ℕ)) ≤ Real.rpow R b3 ∧
      ((fF : ℝ) ^ (wexp + 1)) ≤ Real.rpow R b4 ∧
      Real.rpow (fF : ℝ) (cInner * binomExp) * (Δ : ℝ) ≤ Real.rpow R b5 := by
  refine ⟨ov / 6, ov / 6, ov / 6, ov / 6, ov / 6, ov / 6,
    six_budget_split le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact section96_b0_budget hfF hn1 hR hlog0
  · exact section96_rpow_factor_budget (by exact_mod_cast hfF) hR hlog1
  · exact section96_rpow_factor_budget (by exact_mod_cast hkK) hR
      hlog2
  · exact section96_natPow_factor_budget (R := R) (ov := ov) (j := 4) hR hlog3
  · exact section96_natPow_factor_budget (R := R) (ov := ov) (j := wexp + 1) hR hlog4
  · exact section96_b5_budget hfF hΔ hR hlog5

end

end
end PCP.MRTwoQuery
