import Hardness.FourToOne.Inner.Strategy.ThresholdGrowth

/-!
# Condition 3.9 parameters at zoom two

From a Condition 3.9 parameter bundle with `q₀ = 1` and `ℓ₁ ≥ 2^68`, the explicit thresholds
`twoZoomTau` give a `Condition39 40` bundle with `q₀ = 2` (`condition39AtTwo`). Every parameter
of the game `Game3` itself is unchanged; `q₀`, `q₁` and the thresholds `τ` are parameters of the
analysis only.
-/

noncomputable section
namespace Hardness.FourToOne.Inner.Params67

/-- The thresholds used at zoom two: `τ_i = exp(-(2^40 · 41^(4-i)))`. -/
def twoZoomTau (i : ℕ) : ℝ := Real.exp (-((2 : ℝ)^40 * (41 : ℝ)^(4-i)))

/-- The thresholds `twoZoomTau` satisfy the recursion `τ_{i-1} ≤ 40⁻¹ τ_i^40` of Table 1 for
`1 ≤ i ≤ 4`. -/
theorem twoZoomTau_rec (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ 4) :
    twoZoomTau (i-1) ≤ (40 : ℝ)⁻¹ * (twoZoomTau i)^(40 : ℝ) := by
  let a := (2 : ℝ)^40 * (41 : ℝ)^(4-i)
  have ha : 40 ≤ a := by
    have hp : (1 : ℝ) ≤ (41 : ℝ)^(4-i) := one_le_pow₀ (by norm_num)
    dsimp [a]
    exact (show (40 : ℝ) ≤ (2 : ℝ)^40 by norm_num).trans
      (le_mul_of_one_le_right (by positivity) hp)
  have hexp : (40 : ℝ) ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hsmall : Real.exp (-a) ≤ (40 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<40) hexp
  have hidx : 4-(i-1)=(4-i)+1 := by omega
  have hleft : twoZoomTau (i-1) = Real.exp (-a*40) * Real.exp (-a) := by
    rw [twoZoomTau, hidx, pow_succ, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hright : (twoZoomTau i)^(40 : ℝ) = Real.exp (-a*40) := by
    change (Real.exp (-a))^(40 : ℝ) = _
    exact (Real.exp_mul _ _).symm
  calc
    _ = Real.exp (-a*40) * Real.exp (-a) := hleft
    _ ≤ Real.exp (-a*40) * (40 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
    _ = _ := by rw [hright]; exact mul_comm _ _

/-- `40 log₂(1/τ₀) ≤ 2^68` for the thresholds `twoZoomTau`, the bound needed for the row
`ℓ₁ ≥ C log₂(1/τ₀)` of Table 1. -/
theorem twoZoomTau_ell_bound :
    40 * Real.logb 2 (1 / twoZoomTau 0) ≤ (2 : ℝ)^68 := by
  unfold twoZoomTau
  rw [Real.logb, Real.log_div one_ne_zero (Real.exp_ne_zero _),
    Real.log_one, Real.log_exp, zero_sub, neg_neg, ← mul_div_assoc,
    div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ)<2))]
  have hnum : 40*((2 : ℝ)^40*(41 : ℝ)^(4-0)) ≤ (2 : ℝ)^68*(2/3) := by norm_num
  have hlog : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact hnum.trans (mul_le_mul_of_nonneg_left hlog (by positivity))

/-- A `Condition39 C` bundle with `q₀ = 1` and `ℓ₁ ≥ 2^68`, reanalysed at zoom two: the
`Condition39 40` bundle with `q₀ = 2`, thresholds `twoZoomTau`, `q₁ = 2^(2ℓ₁-2) s`, and every
other parameter copied from `P`. -/
def condition39AtTwo {C : ℝ} (P : Condition39 C) (hq : P.q₀=1)
    (hell : (2 : ℕ)^68 ≤ P.ell₁) : Condition39 40 where
  δ := P.δ
  q₀ := 2
  τ := twoZoomTau
  ell₁ := P.ell₁
  s := P.s
  q₁ := 2^(2*P.ell₁-2)*P.s
  q₂ := P.q₂
  ell₂ := P.ell₂
  r := P.r
  ε := P.ε
  k := P.k
  β := P.β
  t := P.t
  hC := by norm_num
  q₀_pos := by norm_num
  q₁_pos := Nat.mul_pos (pow_pos (by norm_num) _) P.s_pos
  q₂_pos := P.q₂_pos
  ell₁_pos := P.ell₁_pos
  ell₂_pos := P.ell₂_pos
  s_pos := P.s_pos
  r_pos := P.r_pos
  k_pos := P.k_pos
  t_pos := P.t_pos
  δ_pos := P.δ_pos
  δ_lt_one := P.δ_lt_one
  q₀_ge := by
    have hh : C * Real.logb 2 (1/P.δ) ≤ 1 := by
      simpa only [hq, Nat.cast_one] using P.q₀_ge
    by_cases hl : 0 ≤ Real.logb 2 (1/P.δ)
    · have hmul := mul_le_mul_of_nonneg_right P.hC hl
      norm_num only [Nat.cast_ofNat]
      linarith only [hmul, hh]
    · have hn : Real.logb 2 (1/P.δ) < 0 := lt_of_not_ge hl
      norm_num only [Nat.cast_ofNat]
      linarith only [hn]
  τ_pos := by intro i hi; exact Real.exp_pos _
  τ_lt_one := by
    intro i hi
    rw [twoZoomTau, Real.exp_lt_one_iff]
    have hp : 0 < (2 : ℝ)^40*(41 : ℝ)^(4-i) := by positivity
    linarith only [hp]
  τ_top_le := by norm_num [twoZoomTau, Real.rpow_natCast]
  τ_rec := by intro i hi hit; exact twoZoomTau_rec i hi (by omega)
  ell₁_ge := twoZoomTau_ell_bound.trans (by exact_mod_cast hell)
  s_eq := P.s_eq
  q₀_le := by have := P.ell₁_pos; omega
  q₁_eq := rfl
  q₂_ge := (mul_le_mul_of_nonneg_right P.hC (sq_nonneg _)).trans P.q₂_ge
  ell₂_ge := (mul_le_mul_of_nonneg_right P.hC (sq_nonneg _)).trans P.ell₂_ge
  r_eq := P.r_eq
  ε_pos := P.ε_pos
  ε_lt_one := P.ε_lt_one
  ε_le := by
    refine P.ε_le.trans ?_
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply Real.exp_le_exp.mpr
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right P.hC (Nat.cast_nonneg P.r)
  k_ge := by
    have hp : P.ε^(-(40 : ℝ)) ≤ P.ε^(-C) :=
      Real.rpow_le_rpow_of_exponent_ge P.ε_pos P.ε_lt_one.le (by linarith [P.hC])
    exact (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans P.k_ge
  β_eq := P.β_eq
  t_ge := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right P.hC (by positivity))).trans P.t_ge

end Hardness.FourToOne.Inner.Params67
