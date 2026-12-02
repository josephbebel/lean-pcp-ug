import Gaussian.RobustBorell.ExpSquared.ScaledD0Numerics
import Gaussian.RobustBorell.DerivativeChain.ScaledD0

/-!
# The scaled-`D0` derivative lower bound from simpler numeric conditions

The Section 6 derivative lower bound
`Gaussian.RobustBorell.derivative_lower_bound_1_func_section6_scaledD0_of_numeric` (one-function
case of Mossel–Neeman, *Robust optimality of Gaussian noise stability*) assumes two scalar
inequalities, `h_pref` and `h_M2`, from
`Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_scaledD0_of_numeric`. This file derives them
from three simpler conditions on `r`, `t`, `ρ`, with `β = r/(1-r)` and
`A = (4β/(1+ρ)) k_t(t)²`: `A ≤ 1/2`, `β (1 + k_t(t))² ≥ 1`, and `1/((1+ρ)(1-A)) ≤ 1/2`.

The third condition cannot hold for `0 < ρ < 1` and `0 < r < 1`: it says `(1+ρ)(1-A) ≥ 2`, while
`1 + ρ < 2` and `0 ≤ A`. So the main theorem of this file, like the `h_M2` hypothesis of the
scaled-`D0` bound it feeds (see the docstring of
`derivative_lower_bound_1_func_section6_scaledD0_of_numeric`), holds vacuously.
-/

namespace Gaussian.RobustBorell

open Real

noncomputable section

/-! ## Prefactor domination `h_pref` -/

/-- `√(2/(1-A)) ≤ 2` for `A ≤ 1/2`. -/
lemma sqrt_two_div_one_sub_le_two_of_le_half {A : ℝ} (hA : A ≤ (1 / 2 : ℝ)) :
    Real.sqrt (2 / (1 - A)) ≤ 2 := by
  have hden_pos : 0 < (1 - A : ℝ) := by linarith
  have hden_ge : (1 / 2 : ℝ) ≤ (1 - A) := by linarith
  have hfrac_le : (2 / (1 - A) : ℝ) ≤ 4 := by
    have h :=
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
        hden_ge
    simpa using (h.trans_eq (by norm_num))
  have hfrac_nonneg : 0 ≤ (2 / (1 - A) : ℝ) := by
    exact div_nonneg (by norm_num) hden_pos.le
  have hsqrt_le : Real.sqrt (2 / (1 - A)) ≤ Real.sqrt 4 := by
    exact Real.sqrt_le_sqrt hfrac_le
  simpa using (hsqrt_le.trans_eq (by norm_num))

lemma two_le_sixteen_mul_pi : (2 : ℝ) ≤ 16 * Real.pi := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h48 : (2 : ℝ) ≤ 48 := by norm_num
  have h48' : (48 : ℝ) < 16 * Real.pi := by nlinarith
  exact h48.trans (le_of_lt h48')

/-- `√(2/(1-A)) ≤ (16π)^x` for `A ≤ 1/2` and `x ≥ 1`: the prefactor condition `h_pref`. -/
lemma h_pref_of_A_le_half_of_exponent_ge_one
    {A x : ℝ} (hA : A ≤ (1 / 2 : ℝ)) (hx : (1 : ℝ) ≤ x) :
    Real.sqrt (2 / (1 - A)) ≤ (16 * Real.pi) ^ x := by
  have hsqrt : Real.sqrt (2 / (1 - A)) ≤ 2 :=
    sqrt_two_div_one_sub_le_two_of_le_half (A := A) hA
  have hbase1 : (1 : ℝ) ≤ (16 * Real.pi) := by
    have : (1 : ℝ) ≤ 2 := by norm_num
    exact this.trans two_le_sixteen_mul_pi
  have hpow : (16 * Real.pi) ^ (1 : ℝ) ≤ (16 * Real.pi) ^ x :=
    Real.rpow_le_rpow_of_exponent_le hbase1 hx
  have h2_le : (2 : ℝ) ≤ (16 * Real.pi) ^ x := by
    have h16pi_le : (16 * Real.pi : ℝ) ≤ (16 * Real.pi) ^ x := by
      simpa [Real.rpow_one] using hpow
    exact two_le_sixteen_mul_pi.trans h16pi_le
  exact hsqrt.trans h2_le

/-! ## Quadratic term domination `h_M2` -/

/-- If `β ≥ 0` and `1/((1+ρ)(1-A)) ≤ 1/2`, then `β M²/((1+ρ)(1-A)) ≤ β M²/2` for all `M`: the
quadratic-term condition `h_M2`. -/
lemma h_M2_of_inv_denom_le_half
    {ρ β A : ℝ} (hβ : 0 ≤ β)
    (h_inv : (1 : ℝ) / ((1 + ρ) * (1 - A)) ≤ (1 / 2 : ℝ)) :
    ∀ M : ℝ,
      β * M ^ 2 / ((1 + ρ) * (1 - A)) ≤ β * M ^ 2 / 2 := by
  intro M
  have hmul :=
    mul_le_mul_of_nonneg_left h_inv (by
      have : 0 ≤ M ^ 2 := sq_nonneg M
      exact mul_nonneg hβ this)
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul

/-! ## The scaled-`D0` derivative lower bound from simpler numeric hypotheses -/

/-- `derivative_lower_bound_1_func_section6_scaledD0_of_numeric` under the conditions
`A ≤ 1/2`, `β (1 + k_t(t))² ≥ 1` and `1/((1+ρ)(1-A)) ≤ 1/2`, where `β = r/(1-r)` and
`A = (4β/(1+ρ)) k_t(t)²`: for `0 < ρ < 1`, `t > 0` and `0 < r < 1`,
`d/dt R_t(f, f; ρ) ≥ ρ/(2π√(1-ρ²)) · (c·Var f)^{(1+k_t)²} · (E_ρ[D^r])^{1/r}`, where
`D = ∑ᵢ (∂ᵢv_t(X) - ∂ᵢv_t(Y))²`.

The hypothesis `h_inv_le_half`, i.e. `(1+ρ)(1-A) ≥ 2`, is never satisfied when `0 < ρ < 1` and
`0 < r < 1`, so the statement holds vacuously. -/
theorem derivative_lower_bound_1_func_section6_scaledD0_of_simple_numeric
    (F : BoundedSmoothGrowth3Input n)
    (I : Section6UniformInterior F)
    (t : ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- Numeric conditions on `r`, `t`, `ρ`:
    (hA_le :
      (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ))
    (h_exp_ge_one :
      (1 : ℝ) ≤ (r / (1 - r)) * (1 + k_t t) ^ 2)
    (h_inv_le_half :
      (1 : ℝ) /
          ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) ≤
        (1 / 2 : ℝ))
    : deriv (fun s => R_t s F.f F.f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
        (c * gaussianVariance' n F.f)^((1 + k_t t)^2) *
      (gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i, (gradient' (v_t t F.f) x i - gradient' (v_t t F.f) y i) ^ 2) ^ r)) ^
          (1/r) := by
  let f := F.f
  set A : ℝ := (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2
  have hA : A < 1 := by
    have : (A : ℝ) ≤ (1 / 2 : ℝ) := by simpa [A] using hA_le
    linarith
  have hβ0 : 0 ≤ (r / (1 - r)) := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact div_nonneg hr0.le this.le
  have h_pref :
      Real.sqrt (2 / (1 - A)) ≤ (16 * Real.pi) ^ ((r / (1 - r)) * (1 + k_t t) ^ 2) := by
    refine h_pref_of_A_le_half_of_exponent_ge_one (A := A) (x := (r / (1 - r)) * (1 + k_t t) ^ 2) ?_ ?_
    · simpa [A] using hA_le
    · simpa using h_exp_ge_one
  have h_M2 :
      ∀ M : ℝ,
        (r / (1 - r)) * M ^ 2 / ((1 + ρ) * (1 - A)) ≤ (r / (1 - r)) * M ^ 2 / 2 := by
    have h_inv' : (1 : ℝ) / ((1 + ρ) * (1 - A)) ≤ (1 / 2 : ℝ) := by
      simpa [A] using h_inv_le_half
    exact h_M2_of_inv_denom_le_half (ρ := ρ) (β := (r / (1 - r))) (A := A) hβ0 h_inv'
  simpa [A] using
    (derivative_lower_bound_1_func_section6_scaledD0_of_numeric (n := n)
      (F := F) (I := I) (t := t) (ρ := ρ)
      (hρ := hρ) (ht := ht)
      (r := r) (hr0 := hr0) (hr1 := hr1)
      (hA := by simpa [A] using hA)
      (h_pref := by simpa [A] using h_pref)
      (h_M2 := by
        intro M
        simpa [A] using h_M2 M)
      )

end

end Gaussian.RobustBorell
