import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Arithmetic of the level-`d` inequality

The real-analysis part of the Gaussian level-`d` inequality (`Gaussian.Hypercontractivity.LevelD`):
the choice of the optimizing parameter and the elementary estimate that produces the constant
`(2e·log(1/α)/d)^{d/2} · α`. Nothing here mentions a measure. Two optimizations are proved.

* `levelD_arith` (Hölder form). Hölder against the indicator of a set of measure `α` gives
  `|E[1_A p]| ≤ ‖1_A‖_{q'} ‖p‖_q = α^{1 - 1/q} ‖p‖_q`, and hypercontractivity gives
  `‖p‖_q ≤ (q-1)^{d/2} ‖p‖₂`. With `q = 1 + 2 log(1/α)/d`, which satisfies `q ≥ 2` exactly when
  `d ≤ 2 log(1/α)`, the product `(q - 1)^{d/2} · α^{1 - 1/q}` is at most
  `(2e·log(1/α)/d)^{d/2} · α`.
* `levelD_arith_dual` (dual form), used by `gaussian_level_d_inequality_of_proj`. With
  `s = d/(2 log(1/α))`, `s^{-d} · α^{2/(1+s)} ≤ ((2e log(1/α)/d)^{d/2} · α)²`.
-/

namespace Gaussian
namespace Hypercontractivity

noncomputable section

/-- The Hölder exponent optimizing the level-`d` inequality: `q = 1 + 2 log(1/α)/d`. -/
def levelDExponent (d : ℕ) (α : ℝ) : ℝ := 1 + 2 * Real.log (1 / α) / d

lemma levelDExponent_sub_one (d : ℕ) (α : ℝ) :
    levelDExponent d α - 1 = 2 * Real.log (1 / α) / d := by
  simp [levelDExponent]

/-- For `0 < α < 1` the quantity `log(1/α)` is positive. -/
lemma log_one_div_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < Real.log (1 / α) := by
  have h1 : (1 : ℝ) < 1 / α := by
    rw [lt_div_iff₀ hα0]; linarith
  exact Real.log_pos h1

/-- `q - 1 > 0`. -/
lemma levelDExponent_sub_one_pos {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < levelDExponent d α - 1 := by
  rw [levelDExponent_sub_one]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < Real.log (1 / α) := log_one_div_pos hα0 hα1
  positivity

lemma one_lt_levelDExponent {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    1 < levelDExponent d α := by
  have := levelDExponent_sub_one_pos hd hα0 hα1
  linarith

lemma levelDExponent_pos {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < levelDExponent d α :=
  lt_trans zero_lt_one (one_lt_levelDExponent hd hα0 hα1)

/-- The optimizing exponent is `≥ 2` exactly under the level-`d` hypothesis `d ≤ 2 log(1/α)`. -/
lemma two_le_levelDExponent {d : ℕ} {α : ℝ} (hd : 0 < d)
    (hdα : (d : ℝ) ≤ 2 * Real.log (1 / α)) :
    2 ≤ levelDExponent d α := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ 2 * Real.log (1 / α) / d := by
    rw [le_div_iff₀ hdR]; linarith
  simp only [levelDExponent]
  linarith

/-- The core estimate: `α^{-1/q} ≤ e^{d/2}` for the optimizing exponent `q`.

Indeed `α^{-1/q} = exp(log(1/α)/q)` and `log(1/α) = d(q-1)/2`, so the exponent is
`(d/2)·(q-1)/q ≤ d/2`. -/
lemma rpow_neg_inv_levelDExponent_le {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    α ^ (-(1 / levelDExponent d α)) ≤ Real.exp ((d : ℝ) / 2) := by
  set q : ℝ := levelDExponent d α with hq
  have hqpos : 0 < q := levelDExponent_pos hd hα0 hα1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : Real.log (1 / α) = (d : ℝ) * (q - 1) / 2 := by
    rw [hq, levelDExponent_sub_one]
    field_simp
  -- `α ^ (-(1/q)) = exp(log(1/α)/q)`
  have hrw : α ^ (-(1 / q)) = Real.exp (Real.log (1 / α) / q) := by
    rw [Real.rpow_def_of_pos hα0]
    congr 1
    rw [Real.log_div one_ne_zero (ne_of_gt hα0), Real.log_one]
    field_simp
    ring
  rw [hrw]
  refine Real.exp_le_exp.2 ?_
  rw [hlog]
  rw [div_le_iff₀ hqpos]
  have h1 : q - 1 ≤ q := by linarith
  nlinarith [hqpos, hdR]

/-- **The level-`d` optimization.**  With `q = 1 + 2 log(1/α)/d`, the Hölder/hypercontractivity
product `(q-1)^{d/2} · α^{1 - 1/q}` is at most `(2e log(1/α)/d)^{d/2} · α`. -/
theorem levelD_arith {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    (levelDExponent d α - 1) ^ ((d : ℝ) / 2) * α ^ (1 - 1 / levelDExponent d α)
      ≤ (2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α := by
  set q : ℝ := levelDExponent d α with hq
  have hqpos : 0 < q := levelDExponent_pos hd hα0 hα1
  have hLpos : 0 < q - 1 := levelDExponent_sub_one_pos hd hα0 hα1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsplit : α ^ (1 - 1 / q) = α * α ^ (-(1 / q)) := by
    rw [show (1 : ℝ) - 1 / q = 1 + (-(1 / q)) by ring, Real.rpow_add hα0, Real.rpow_one]
  have hbase : 2 * Real.exp 1 / d * Real.log (1 / α) = Real.exp 1 * (q - 1) := by
    rw [hq, levelDExponent_sub_one]
    field_simp
  have hexp : (Real.exp 1 * (q - 1)) ^ ((d : ℝ) / 2)
      = Real.exp ((d : ℝ) / 2) * (q - 1) ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (Real.exp_pos 1).le hLpos.le, Real.exp_one_rpow]
  rw [hsplit, hbase, hexp]
  have hkey : α ^ (-(1 / q)) ≤ Real.exp ((d : ℝ) / 2) :=
    rpow_neg_inv_levelDExponent_le hd hα0 hα1
  have hLd : (0 : ℝ) ≤ (q - 1) ^ ((d : ℝ) / 2) := Real.rpow_nonneg hLpos.le _
  have h1 : α * α ^ (-(1 / q)) ≤ α * Real.exp ((d : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hkey hα0.le
  calc (q - 1) ^ ((d : ℝ) / 2) * (α * α ^ (-(1 / q)))
      ≤ (q - 1) ^ ((d : ℝ) / 2) * (α * Real.exp ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h1 hLd
    _ = Real.exp ((d : ℝ) / 2) * (q - 1) ^ ((d : ℝ) / 2) * α := by ring

/-! ## The dual (Bonami–Beckner) optimization

The proof of `gaussian_level_d_inequality_of_proj` follows the Boolean proof
(`Boolean.Cube.indicator_trunc_bound`): it bounds `‖P_{≤d} 1_A‖₂` using

`s^d ‖P_{≤d} 1_A‖₂² ≤ 𝔼[1_A(X) 1_A(Y)]_{corr = s} ≤ α^{2/(1+s)}`,

the first step being `Gaussian.Hermite.rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation` and
the second the (dual) Gaussian hypercontractive inequality `‖T_ρ f‖₂ ≤ ‖f‖_{1+ρ²}` at `s = ρ²`.
Optimizing over `s` gives the same constant as the Hölder form. The optimum is
`s = d/(2 log(1/α))`, which is `≤ 1` exactly under the level-`d` hypothesis `d ≤ 2 log(1/α)`. -/

/-- The optimizing squared noise rate `s = ρ² = d/(2 log(1/α))`. -/
def levelDNoiseSq (d : ℕ) (α : ℝ) : ℝ := (d : ℝ) / (2 * Real.log (1 / α))

lemma levelDNoiseSq_pos {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < levelDNoiseSq d α := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < Real.log (1 / α) := log_one_div_pos hα0 hα1
  unfold levelDNoiseSq
  positivity

/-- `s ≤ 1` is exactly the level-`d` hypothesis `d ≤ 2 log(1/α)`. -/
lemma levelDNoiseSq_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdα : (d : ℝ) ≤ 2 * Real.log (1 / α)) :
    levelDNoiseSq d α ≤ 1 := by
  have hlog : 0 < Real.log (1 / α) := log_one_div_pos hα0 hα1
  unfold levelDNoiseSq
  rw [div_le_one (by linarith)]
  exact hdα

/-- `s · log(1/α) = d/2`, the defining property of the optimizer. -/
lemma levelDNoiseSq_mul_log {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    levelDNoiseSq d α * Real.log (1 / α) = (d : ℝ) / 2 := by
  have hlog : 0 < Real.log (1 / α) := log_one_div_pos hα0 hα1
  unfold levelDNoiseSq
  field_simp

/-- `α^{2/(1+s) - 2} ≤ e^d` for the optimizing `s`.

`α^{-2s/(1+s)} = exp((2s/(1+s)) log(1/α)) ≤ exp(2 s log(1/α)) = exp(d)`. -/
lemma rpow_levelDNoiseSq_le_exp {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    α ^ (2 / (1 + levelDNoiseSq d α) - 2) ≤ Real.exp (d : ℝ) := by
  set s : ℝ := levelDNoiseSq d α with hs
  have hspos : 0 < s := levelDNoiseSq_pos hd hα0 hα1
  have hlog : 0 < Real.log (1 / α) := log_one_div_pos hα0 hα1
  have hsl : s * Real.log (1 / α) = (d : ℝ) / 2 := levelDNoiseSq_mul_log hα0 hα1
  have hloga : Real.log (1 / α) = -Real.log α := by
    rw [Real.log_div one_ne_zero (ne_of_gt hα0), Real.log_one]; ring
  -- Rewrite the power as an exponential.
  rw [Real.rpow_def_of_pos hα0]
  refine Real.exp_le_exp.2 ?_
  -- `log α * (2/(1+s) - 2) = (2s/(1+s)) · log(1/α)`.
  have hne : (1 : ℝ) + s ≠ 0 := by positivity
  have hrw : Real.log α * (2 / (1 + s) - 2) = (2 * s / (1 + s)) * Real.log (1 / α) := by
    rw [hloga]; field_simp; ring
  rw [hrw]
  -- `2s/(1+s) ≤ 2s`, and `2 s log(1/α) = d`.
  have hfrac : 2 * s / (1 + s) ≤ 2 * s := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hspos]
  have : (2 * s / (1 + s)) * Real.log (1 / α) ≤ (2 * s) * Real.log (1 / α) :=
    mul_le_mul_of_nonneg_right hfrac hlog.le
  calc (2 * s / (1 + s)) * Real.log (1 / α) ≤ (2 * s) * Real.log (1 / α) := this
    _ = (d : ℝ) := by rw [mul_assoc, hsl]; ring

/-- **The level-`d` optimization, dual form.**  With `s = d/(2 log(1/α))`,

`s^{-d} · α^{2/(1+s)} ≤ ((2e log(1/α)/d)^{d/2} · α)²`. -/
theorem levelD_arith_dual {d : ℕ} {α : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1) :
    ((levelDNoiseSq d α) ^ d)⁻¹ * α ^ (2 / (1 + levelDNoiseSq d α))
      ≤ ((2 * Real.exp 1 / d * Real.log (1 / α)) ^ ((d : ℝ) / 2) * α) ^ 2 := by
  set s : ℝ := levelDNoiseSq d α with hs
  have hspos : 0 < s := levelDNoiseSq_pos hd hα0 hα1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < Real.log (1 / α) := log_one_div_pos hα0 hα1
  have hsl : s * Real.log (1 / α) = (d : ℝ) / 2 := levelDNoiseSq_mul_log hα0 hα1
  -- The right-hand base.
  set K : ℝ := 2 * Real.exp 1 / d * Real.log (1 / α) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  -- `(K^{d/2} α)² = K^d α²`.
  have hRHS : (K ^ ((d : ℝ) / 2) * α) ^ 2 = K ^ (d : ℝ) * α ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (K ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hKpos.le]
    norm_num
  -- `K = e/s`.
  have hKs : K = Real.exp 1 / s := by
    rw [hK, hs]
    unfold levelDNoiseSq
    field_simp
  -- `s^{-d} = (1/s)^d`, matched against `K^d = (e/s)^d`.
  have hsd : ((s ^ d)⁻¹ : ℝ) = (s⁻¹) ^ (d : ℝ) := by
    rw [Real.inv_rpow hspos.le, ← Real.rpow_natCast s d]
  have hKd : K ^ (d : ℝ) = Real.exp (d : ℝ) * (s⁻¹) ^ (d : ℝ) := by
    rw [hKs, div_eq_mul_inv, Real.mul_rpow (Real.exp_pos 1).le (by positivity),
      Real.exp_one_rpow]
  -- Split the `α` power.
  have hsplit : α ^ (2 / (1 + s)) = α ^ 2 * α ^ (2 / (1 + s) - 2) := by
    rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα0]
    congr 1
    push_cast
    ring
  have hkey : α ^ (2 / (1 + s) - 2) ≤ Real.exp (d : ℝ) :=
    rpow_levelDNoiseSq_le_exp hd hα0 hα1
  have hinvd : (0 : ℝ) ≤ (s⁻¹) ^ (d : ℝ) := Real.rpow_nonneg (by positivity) _
  have hα2 : (0 : ℝ) ≤ α ^ 2 := sq_nonneg α
  rw [hRHS, hKd, hsd, hsplit]
  calc (s⁻¹) ^ (d : ℝ) * (α ^ 2 * α ^ (2 / (1 + s) - 2))
      ≤ (s⁻¹) ^ (d : ℝ) * (α ^ 2 * Real.exp (d : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey hα2) hinvd
    _ = Real.exp (d : ℝ) * (s⁻¹) ^ (d : ℝ) * α ^ 2 := by ring

end

end Hypercontractivity
end Gaussian
