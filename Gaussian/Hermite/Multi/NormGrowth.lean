import Gaussian.Hermite.Multi.Gradient
import Gaussian.Hermite.Multi.PolynomialBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

/-!
# Norm-based polynomial growth for multivariate Hermite polynomials

Many IBP/Hermite lemmas in the Borell development are stated with a "polynomial growth in the
ambient norm" hypothesis:

`∃ C m, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ m)`.

`hermiteMulti` comes with a coordinate-product bound. This file provides a bridge to the norm-based
growth form, plus the same for the gradient components via the explicit derivative formula.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace Multi

lemma abs_apply_le_sup_norm (x : Rn(n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
  -- For the Pi norm, `‖x‖` is the supremum of coordinate norms.
  have hsup :
      (Finset.univ.sup fun j : Fin n => ‖x j‖₊) ≥ ‖x i‖₊ :=
    Finset.le_sup (s := (Finset.univ : Finset (Fin n))) (f := fun j : Fin n => ‖x j‖₊) (by simp)
  have : (‖x i‖ : ℝ) ≤ ‖x‖ := by
    -- Rewrite `‖x‖` using `Pi.norm_def` and cast the `NNReal` inequality.
    -- `simp` converts `‖x i‖₊` to `Real` norms as needed.
    simpa [Pi.norm_def] using (show ((‖x i‖₊ : NNReal) : ℝ) ≤ (Finset.univ.sup fun j : Fin n => ‖x j‖₊ : NNReal) from
      by exact_mod_cast hsup)
  simpa [Real.norm_eq_abs] using this

lemma pow_le_one_add_pow_sup (r : ℝ) (hr : 0 ≤ r) (k m : ℕ) (hkm : k ≤ m) :
    r ^ k ≤ 1 + r ^ m := by
  by_cases hr1 : r ≤ 1
  · have : r ^ k ≤ 1 := by
      -- `r ≤ 1` implies `r^k ≤ 1`.
      exact pow_le_one₀ hr hr1
    linarith [pow_nonneg hr m]
  · have hr1' : 1 ≤ r := le_of_not_ge hr1
    have : r ^ k ≤ r ^ m := by
      -- monotone in the exponent when `1 ≤ r`
      exact pow_le_pow_right₀ hr1' hkm
    have : r ^ k ≤ 1 + r ^ m := le_trans this (le_add_of_nonneg_left zero_le_one)
    exact this

lemma one_add_pow_le_two_mul_one_add_pow (r : ℝ) (hr : 0 ≤ r) (k m : ℕ) (hkm : k ≤ m) :
    1 + r ^ k ≤ 2 * (1 + r ^ m) := by
  have hk : r ^ k ≤ 1 + r ^ m := pow_le_one_add_pow_sup r hr k m hkm
  have hm0 : 0 ≤ r ^ m := pow_nonneg hr m
  linarith

lemma pow_one_add_le_two_pow_mul_one_add_pow (z : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    (1 + z) ^ N ≤ (2 : ℝ) ^ N * (1 + z ^ N) := by
  by_cases hz1 : z ≤ 1
  · have h1 : (1 + z) ^ N ≤ (2 : ℝ) ^ N := by
      have : 1 + z ≤ (2 : ℝ) := by linarith
      exact pow_le_pow_left₀ (by linarith) this N
    have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N * (1 + z ^ N) := by
      have : 1 ≤ (1 + z ^ N) := by
        have : 0 ≤ z ^ N := pow_nonneg hz _
        linarith
      exact le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N) this
    exact le_trans h1 h2
  · have hz1' : 1 ≤ z := le_of_not_ge hz1
    have h1 : 1 + z ≤ 2 * z := by linarith
    have h2 : (1 + z) ^ N ≤ (2 * z) ^ N :=
      pow_le_pow_left₀ (by linarith) h1 N
    have h3 : (2 * z) ^ N = (2 : ℝ) ^ N * z ^ N := by
      -- `mul_pow` works for commutative semirings; here `ℝ`.
      simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm]
    have h4 : (2 : ℝ) ^ N * z ^ N ≤ (2 : ℝ) ^ N * (1 + z ^ N) := by
      have : z ^ N ≤ 1 + z ^ N := le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ (1 : ℝ))
      exact mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
    exact h2.trans (h3.le.trans h4)

/--
Norm-based polynomial growth for `hermiteMulti α`.

The proof starts from the standard coordinate-product bound and converts it to a growth bound in
the ambient Pi-norm `‖x‖`.
-/
theorem hermiteMulti_norm_growth (α : Fin n → ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x : Rn(n), ‖hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  classical
  rcases hermiteMulti_polynomial_bound (n := n) α with ⟨C0, hC0, hC0b⟩
  let mNat : ℕ := Finset.univ.sup α
  have hmNat_le (i : Fin n) : α i ≤ mNat := by
    exact Finset.le_sup (s := (Finset.univ : Finset (Fin n))) (f := α) (by simp)
  -- Bound the coordinate-product by a norm-based term.
  have hprod :
      ∀ x : Rn(n), (∏ i : Fin n, (1 + |x i| ^ (α i))) ≤
        ((4 : ℝ) ^ n) * (1 + ‖x‖ ^ (mNat * n : ℕ)) := by
    intro x
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    -- First bound each factor by `2 * (1 + ‖x‖^mNat)`.
    have hfac : ∀ i : Fin n, (1 + |x i| ^ (α i)) ≤ 2 * (1 + ‖x‖ ^ mNat) := by
      intro i
      have hxi : 0 ≤ |x i| := abs_nonneg _
      have hxi_le : |x i| ≤ ‖x‖ := abs_apply_le_sup_norm x i
      have hpow_base : |x i| ^ (α i) ≤ ‖x‖ ^ (α i) :=
        pow_le_pow_left₀ hxi hxi_le _
      have hpow_exp : ‖x‖ ^ (α i) ≤ 1 + ‖x‖ ^ mNat :=
        pow_le_one_add_pow_sup ‖x‖ hx0 (α i) mNat (hmNat_le i)
      linarith [pow_nonneg hx0 mNat]
    have hprod1 :
        (∏ i : Fin n, (1 + |x i| ^ (α i))) ≤
          (∏ i : Fin n, (2 * (1 + ‖x‖ ^ mNat))) := by
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfac i)
    have hprod2 :
        (∏ i : Fin n, (2 * (1 + ‖x‖ ^ mNat))) =
          (2 : ℝ) ^ n * (1 + ‖x‖ ^ mNat) ^ n := by
      -- `∏ (2*z) = 2^n * z^n`
      simp [Finset.prod_const, mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm]
    have hpow :
        (1 + ‖x‖ ^ mNat) ^ n ≤ (2 : ℝ) ^ n * (1 + (‖x‖ ^ mNat) ^ n) := by
      have hz : 0 ≤ ‖x‖ ^ mNat := pow_nonneg hx0 _
      simpa using pow_one_add_le_two_pow_mul_one_add_pow (z := ‖x‖ ^ mNat) hz n
    have hpow' : (‖x‖ ^ mNat) ^ n = ‖x‖ ^ (mNat * n) := by
      simp [pow_mul]
    calc
      (∏ i : Fin n, (1 + |x i| ^ (α i)))
          ≤ (∏ i : Fin n, (2 * (1 + ‖x‖ ^ mNat))) := hprod1
      _ = (2 : ℝ) ^ n * (1 + ‖x‖ ^ mNat) ^ n := hprod2
      _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (1 + (‖x‖ ^ mNat) ^ n)) := by
            have h2n : 0 ≤ (2 : ℝ) ^ n := by positivity
            exact mul_le_mul_of_nonneg_left hpow h2n
      _ = ((4 : ℝ) ^ n) * (1 + ‖x‖ ^ (mNat * n)) := by
            -- simplify `2^n * (2^n * ...) = 4^n * ...`
            rw [hpow', ← mul_assoc, ← mul_pow]
            norm_num
  refine ⟨C0 * (4 : ℝ) ^ n, (mNat * n : ℕ), ?_, ?_, ?_⟩
  · have : 0 < (4 : ℝ) ^ n := by positivity
    nlinarith [hC0, this]
  · exact_mod_cast (show (0 : ℕ) ≤ mNat * n by exact Nat.zero_le _)
  · intro x
    have hmain := hC0b x
    have hprod' := hprod x
    calc
      ‖hermiteMulti (n := n) α x‖
          ≤ C0 * ∏ i : Fin n, (1 + |x i| ^ (α i)) := hmain
      _ ≤ C0 * (((4 : ℝ) ^ n) * (1 + ‖x‖ ^ (mNat * n : ℕ))) := by
            have hC0nn : 0 ≤ C0 := le_of_lt hC0
            exact mul_le_mul_of_nonneg_left hprod' hC0nn
      _ = (C0 * (4 : ℝ) ^ n) * (1 + ‖x‖ ^ (mNat * n : ℕ)) := by ring
      _ = (C0 * (4 : ℝ) ^ n) * (1 + ‖x‖ ^ ((mNat * n : ℕ) : ℝ)) := by
            -- cast nat exponent to rpow exponent
            rw [Real.rpow_natCast]

/--
Norm-based polynomial growth for gradient components of `hermiteMulti α`.
-/
theorem gradient_hermiteMulti_norm_growth (α : Fin n → ℕ) (i : Fin n) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n), ‖gradient' (hermiteMulti (n := n) α) x i‖ ≤ C * (1 + ‖x‖ ^ m) := by
  classical
  -- Use the explicit derivative formula and reduce to the growth of `hermiteMulti (subUnit α i)`.
  have hgrad :
      ∀ x : Rn(n),
        gradient' (hermiteMulti (n := n) α) x i = (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x := by
    intro x
    simpa using (gradient_hermiteMulti (n := n) (α := α) (i := i) (x := x))
  rcases hermiteMulti_norm_growth (n := n) (subUnit (n := n) α i) with ⟨C0, m, hC0, hm0, hC0b⟩
  refine ⟨((|(α i : ℝ)| + 1) * C0), m, ?_, hm0, ?_⟩
  · -- Use `C := (|α i| + 1) * C0` to avoid a case split on `α i = 0`.
    have hpos : 0 < (|((α i : ℝ))| + 1) := by linarith [abs_nonneg ((α i : ℝ))]
    have : 0 < (|((α i : ℝ))| + 1) * C0 := mul_pos hpos hC0
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  · intro x
    have hx := hC0b x
    calc
      ‖gradient' (hermiteMulti (n := n) α) x i‖
          = ‖(α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x‖ := by
              simp [hgrad x]
      _ = |(α i : ℝ)| * ‖hermiteMulti (n := n) (subUnit (n := n) α i) x‖ := by
              simp [Real.norm_eq_abs]
      _ ≤ |(α i : ℝ)| * (C0 * (1 + ‖x‖ ^ m)) := by
              have hC0nn : 0 ≤ |(α i : ℝ)| := abs_nonneg _
              exact mul_le_mul_of_nonneg_left hx hC0nn
      _ ≤ ((|(α i : ℝ)| + 1) * C0) * (1 + ‖x‖ ^ m) := by
            have hnonneg : 0 ≤ C0 * (1 + ‖x‖ ^ m) := by
              have : 0 ≤ (1 + ‖x‖ ^ m) := by
                have : 0 ≤ ‖x‖ ^ m := by
                  exact Real.rpow_nonneg (norm_nonneg _) m
                linarith
              exact mul_nonneg (le_of_lt hC0) this
            nlinarith
      _ = ((|(α i : ℝ)| + 1) * C0) * (1 + ‖x‖ ^ m) := rfl

end Multi

end

end Hermite
end Gaussian
