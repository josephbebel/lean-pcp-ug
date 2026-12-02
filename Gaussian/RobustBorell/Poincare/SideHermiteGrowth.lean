import Gaussian.NoiseOp.Interval
import Gaussian.OU.Basic
import Gaussian.RobustBorell.Vt.MemLp
import Gaussian.RobustBorell.Vt.GradientBound
import Gaussian.RobustBorell.Vt.Median
import Gaussian.RobustBorell.Poincare.AffineApprox
import Gaussian.RobustBorell.Base.UniformInteriorFacts
import Gaussian.RobustBorell.PerLevel.PoincareGMTFromPoincare
import Gaussian.Borell.BivariateIBP.Differentiability
import Gaussian.OU.Differentiation.TimeSpaceSemigroup
import Gaussian.Hermite.Expansion.DerivativeCoeff
import Gaussian.Hermite.Multi.PolynomialBound
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Polynomial growth of multivariate Hermite polynomials

Elementary power inequalities and the polynomial-growth bounds for multivariate Hermite polynomials
and their coordinate derivatives, in the form required by the Gaussian integration-by-parts
lemmas.
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

section HermiteGrowth

open scoped BigOperators

/-- For `a ≥ 0`, we have `a^k ≤ 1 + a^m` whenever `k ≤ m`. -/
lemma pow_le_one_add_pow_of_le {a : ℝ} (ha : 0 ≤ a) {k m : ℕ} (hkm : k ≤ m) :
    a ^ k ≤ 1 + a ^ m := by
  by_cases h : a ≤ 1
  · have hk : a ^ k ≤ 1 := pow_le_one₀ ha h
    have hm : 0 ≤ a ^ m := pow_nonneg ha _
    linarith
  · have h1 : 1 ≤ a := le_of_not_ge h
    rcases Nat.exists_eq_add_of_le hkm with ⟨d, rfl⟩
    have hk0 : 0 ≤ a ^ k := pow_nonneg ha _
    have h1d : 1 ≤ a ^ d := by
      simpa using (one_le_pow₀ (a := a) h1 (n := d))
    have hk' : a ^ k ≤ a ^ k * a ^ d := by
      -- Multiply `1 ≤ a^d` by `a^k ≥ 0`.
      simpa [mul_one] using (mul_le_mul_of_nonneg_left h1d hk0)
    have hk_mul : a ^ k * a ^ d = a ^ (k + d) := by simp [pow_add]
    have hk : a ^ k ≤ a ^ (k + d) := by
      simpa [hk_mul] using (hk'.trans_eq hk_mul)
    have hm : 0 ≤ a ^ (k + d) := pow_nonneg ha _
    linarith [hk, hm]

/-- For `r ≥ 0` and `0 ≤ m₁ ≤ m₂`, we have `r^m₁ ≤ 1 + r^m₂` (rpow version). -/
lemma rpow_le_one_add_rpow_of_le {r : ℝ} (hr : 0 ≤ r) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁)
    (hm : m₁ ≤ m₂) :
    r ^ m₁ ≤ 1 + r ^ m₂ := by
  by_cases h : r ≤ 1
  · have h1 : r ^ m₁ ≤ 1 := Real.rpow_le_one hr h hm₁
    have h2 : 0 ≤ r ^ m₂ := Real.rpow_nonneg hr _
    linarith
  · have h1 : 1 ≤ r := le_of_not_ge h
    have hmono : r ^ m₁ ≤ r ^ m₂ := Real.rpow_le_rpow_of_exponent_le h1 hm
    have h2 : 0 ≤ r ^ m₂ := Real.rpow_nonneg hr _
    linarith

/-- A multivariate Hermite polynomial has polynomial growth: `‖H_α(x)‖ ≤ C (1 + ‖x‖^m)` for some
`C > 0` and `m ≥ 0` (the form used by the Gaussian integration-by-parts lemmas). -/
lemma hermiteMulti_polyGrowth (α : Fin n → ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Fin n → ℝ, ‖hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  classical
  rcases hermiteMulti_polynomial_bound (n := n) α with ⟨C0, hC0_pos, hC0⟩
  -- Exponent `m = (∑ i, α i) * n` (as a natural number) dominates the product.
  let mSum : ℕ := ∑ i : Fin n, α i
  let mNat : ℕ := mSum * n
  refine ⟨C0 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1), (mNat : ℝ), ?_, Nat.cast_nonneg mNat, ?_⟩
  · have h2n : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have h2n1 : 0 < (2 : ℝ) ^ (n - 1) := pow_pos (by norm_num) _
    exact mul_pos (mul_pos hC0_pos h2n) h2n1
  intro x
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hx_pow0 : 0 ≤ ‖x‖ ^ mSum := pow_nonneg hx0 _

  -- First bound each coordinate factor by `2 * (1 + ‖x‖^mSum)`.
  have hfactor :
      ∀ i : Fin n, (1 + |x i| ^ (α i)) ≤ 2 * (1 + ‖x‖ ^ mSum) := by
    intro i
    have hxi : |x i| ≤ ‖x‖ := by
      -- `|x i| = ‖x i‖ ≤ ‖x‖` for the `Pi` norm.
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i)
    have hpow : |x i| ^ (α i) ≤ ‖x‖ ^ (α i) :=
      pow_le_pow_left₀ (abs_nonneg _) hxi (α i)
    have hα : α i ≤ mSum := by
      simpa [mSum] using
        (Finset.single_le_sum (f := fun j : Fin n => α j)
          (by intro j hj; exact Nat.zero_le (α j))
          (Finset.mem_univ i))
    have hpow' : ‖x‖ ^ (α i) ≤ 1 + ‖x‖ ^ mSum :=
      pow_le_one_add_pow_of_le hx0 hα
    have hmain : |x i| ^ (α i) ≤ 1 + ‖x‖ ^ mSum := le_trans hpow hpow'
    have hx_pow : 0 ≤ ‖x‖ ^ mSum := pow_nonneg hx0 _
    nlinarith

  have hprod :
      ∏ i : Fin n, (1 + |x i| ^ (α i)) ≤ (2 : ℝ) ^ n * (1 + ‖x‖ ^ mSum) ^ n := by
    calc
      (∏ i : Fin n, (1 + |x i| ^ (α i)))
          ≤ ∏ i : Fin n, (2 * (1 + ‖x‖ ^ mSum)) := by
                refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hfactor i)
      _ = (2 : ℝ) ^ n * (1 + ‖x‖ ^ mSum) ^ n := by
            simp [mul_pow, Finset.card_univ]

  have hpow_add :
      (1 + ‖x‖ ^ mSum) ^ n ≤ (2 : ℝ) ^ (n - 1) * (1 + ‖x‖ ^ (mSum * n)) := by
    have hpow_add0 :
        (1 + ‖x‖ ^ mSum) ^ n ≤ (2 : ℝ) ^ (n - 1) * ((1 : ℝ) ^ n + (‖x‖ ^ mSum) ^ n) := by
      simpa using (add_pow_le (a := (1 : ℝ)) (b := ‖x‖ ^ mSum) (by norm_num) hx_pow0 n)
    have hmul : (‖x‖ ^ mSum) ^ n = ‖x‖ ^ (mSum * n) := by
      simp [pow_mul]
    simpa [hmul, pow_zero, one_pow, add_comm, add_left_comm, add_assoc] using hpow_add0

  calc
    ‖hermiteMulti (n := n) α x‖
        ≤ C0 * ∏ i : Fin n, (1 + |x i| ^ (α i)) := hC0 x
    _ ≤ C0 * ((2 : ℝ) ^ n * (1 + ‖x‖ ^ mSum) ^ n) := by
          gcongr
    _ ≤ C0 * ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n - 1) * (1 + ‖x‖ ^ (mSum * n)))) := by
          have hC0 : 0 ≤ C0 := le_of_lt hC0_pos
          have h2n : 0 ≤ (2 : ℝ) ^ n := by positivity
          have hmul :
              (2 : ℝ) ^ n * (1 + ‖x‖ ^ mSum) ^ n ≤
                (2 : ℝ) ^ n * ((2 : ℝ) ^ (n - 1) * (1 + ‖x‖ ^ (mSum * n))) :=
            mul_le_mul_of_nonneg_left hpow_add h2n
          exact mul_le_mul_of_nonneg_left hmul hC0
    _ = (C0 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1)) * (1 + ‖x‖ ^ (mSum * n)) := by ring
    _ = (C0 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1)) * (1 + ‖x‖ ^ (mNat : ℝ)) := by
          -- Convert the natural-number power to `rpow` at a natural-number exponent.
          have hpow_eq : ‖x‖ ^ (mSum * n) = ‖x‖ ^ mNat := by simp [mNat]
          have hpow_to_rpow : ‖x‖ ^ mNat = ‖x‖ ^ (mNat : ℝ) := by
            simp only [rpow_natCast]
          have hpow_add' :
              (1 + ‖x‖ ^ (mSum * n)) = (1 + ‖x‖ ^ (mNat : ℝ)) := by
            calc
              (1 + ‖x‖ ^ (mSum * n)) = (1 + ‖x‖ ^ mNat) := by simp only [hpow_eq]
              _ = (1 + ‖x‖ ^ (mNat : ℝ)) := by rw [hpow_to_rpow]
          simpa [mul_assoc] using congrArg (fun z => C0 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) * z) hpow_add'

/-- Polynomial growth for the coordinate derivative of a multivariate Hermite polynomial:
`‖∂ᵢ H_α(x)‖ ≤ C (1 + ‖x‖^m)` for some `C > 0` and `m ≥ 0`, using `∂ᵢ H_α = αᵢ H_{α - eᵢ}`. -/
lemma hermiteMulti_grad_has_poly_growth (α : Fin n → ℕ) (i : Fin n) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Fin n → ℝ, ‖gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖ ≤
        C * (1 + ‖x‖ ^ m) := by
  classical
  have hgrad :
      ∀ x : Fin n → ℝ,
        gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i =
          (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x := by
    intro x
    simp [gradient_hermiteMulti (n := n) α i x]
  rcases hermiteMulti_polyGrowth (n := n) (α := subUnit (n := n) α i) with
    ⟨C0, m0, hC0, hm0, h0⟩
  refine ⟨((α i : ℝ) + 1) * C0, m0, ?_, hm0, ?_⟩
  · have hpos : 0 < (α i : ℝ) + 1 := by
      exact_mod_cast Nat.succ_pos (α i)
    exact mul_pos hpos hC0
  intro x
  calc
    ‖gradient' (fun z : Fin n → ℝ => hermiteMulti (n := n) α z) x i‖
        = ‖(α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x‖ := by
              simp only [hgrad x, norm_mul, _root_.norm_natCast, norm_eq_abs]
    _ = ‖(α i : ℝ)‖ * ‖hermiteMulti (n := n) (subUnit (n := n) α i) x‖ := by
          simp only [norm_mul, _root_.norm_natCast, norm_eq_abs]
    _ ≤ ((α i : ℝ) + 1) * ‖hermiteMulti (n := n) (subUnit (n := n) α i) x‖ := by
          have hαle : ‖(α i : ℝ)‖ ≤ (α i : ℝ) + 1 := by
            simp only [_root_.norm_natCast, le_add_iff_nonneg_right, zero_le_one]
          exact mul_le_mul_of_nonneg_right hαle (norm_nonneg _)
    _ ≤ ((α i : ℝ) + 1) * (C0 * (1 + ‖x‖ ^ m0)) := by
          gcongr
          exact h0 x
    _ = (((α i : ℝ) + 1) * C0) * (1 + ‖x‖ ^ m0) := by ring

end HermiteGrowth

end

end Gaussian.RobustBorell
