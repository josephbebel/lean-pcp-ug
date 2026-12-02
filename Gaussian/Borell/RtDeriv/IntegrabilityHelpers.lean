import Gaussian.CDF.Basic
open Finset

/-!
# Polynomial dominating functions for the bivariate Gaussian integrability proofs

Elementary bounds used in the drift and Laplacian term integrability proofs
(`drift_term_integrable`, `laplacian_term_integrable` and their `y`-versions) for the integration
by parts in `dR_t/dt`. Integrands on `(ℝ × ℝ)ⁿ` are dominated by polynomials in
`bivariateNormSum xy = ∑ᵢ (|xᵢ| + |yᵢ|)`, which are integrable against the product bivariate
Gaussian.

## Main definitions and lemmas

* `bivariateNormSum`: the sum of component norms `∑ i, (‖(xy i).1‖ + ‖(xy i).2‖)`.
* `x_coords_norm_le_bivariateNormSum`, `y_coords_norm_le_bivariateNormSum`: each coordinate
  projection has norm at most `bivariateNormSum xy`.
* `norm_sum_le_card_mul`: `‖∑ i, f i‖ ≤ card * B` given `∀ i, ‖f i‖ ≤ B`.
* `polyGrowth_mul_absorb`: `S * (1 + S^m) ≤ 2 * (1 + S^(m+1))` for `S, m ≥ 0`.
* `drift_bound_upgrade`, `laplacian_bound_upgrade`: the resulting bounds on the drift and
  Laplacian sums.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-! ### Bivariate norm sum -/

/-- The sum of component norms `∑ᵢ (|xᵢ| + |yᵢ|)` of a point of `(ℝ × ℝ)ⁿ`, used as the variable
of the polynomial dominating functions. -/
def bivariateNormSum (xy : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)

/-- The bivariate norm sum is nonnegative. -/
lemma bivariateNormSum_nonneg (xy : Fin n → ℝ × ℝ) : 0 ≤ bivariateNormSum xy :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Each x-component is bounded by the bivariate norm sum. -/
lemma x_coord_abs_le_bivariateNormSum (xy : Fin n → ℝ × ℝ) (i : Fin n) :
    |(xy i).1| ≤ bivariateNormSum xy := by
  have h1 : ‖(xy i).1‖ ≤ ‖(xy i).1‖ + ‖(xy i).2‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h2 : ‖(xy i).1‖ + ‖(xy i).2‖ ≤ bivariateNormSum xy := by
    simp only [bivariateNormSum]
    exact Finset.single_le_sum
      (fun j _ => add_nonneg (norm_nonneg (xy j).1) (norm_nonneg (xy j).2))
      (Finset.mem_univ i)
  calc |(xy i).1| = ‖(xy i).1‖ := (Real.norm_eq_abs _).symm
    _ ≤ bivariateNormSum xy := le_trans h1 h2

/-- Each y-component is bounded by the bivariate norm sum. -/
lemma y_coord_abs_le_bivariateNormSum (xy : Fin n → ℝ × ℝ) (i : Fin n) :
    |(xy i).2| ≤ bivariateNormSum xy := by
  have h1 : ‖(xy i).2‖ ≤ ‖(xy i).1‖ + ‖(xy i).2‖ := le_add_of_nonneg_left (norm_nonneg _)
  have h2 : ‖(xy i).1‖ + ‖(xy i).2‖ ≤ bivariateNormSum xy := by
    simp only [bivariateNormSum]
    exact Finset.single_le_sum
      (fun j _ => add_nonneg (norm_nonneg (xy j).1) (norm_nonneg (xy j).2))
      (Finset.mem_univ i)
  calc |(xy i).2| = ‖(xy i).2‖ := (Real.norm_eq_abs _).symm
    _ ≤ bivariateNormSum xy := le_trans h1 h2

/-- The x-coordinate projection norm is bounded by the bivariate norm sum. -/
lemma x_coords_norm_le_bivariateNormSum (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).1‖ ≤ bivariateNormSum xy := by
  rw [pi_norm_le_iff_of_nonneg (bivariateNormSum_nonneg xy)]
  intro i
  rw [Real.norm_eq_abs]
  exact x_coord_abs_le_bivariateNormSum xy i

/-- The y-coordinate projection norm is bounded by the bivariate norm sum. -/
lemma y_coords_norm_le_bivariateNormSum (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).2‖ ≤ bivariateNormSum xy := by
  rw [pi_norm_le_iff_of_nonneg (bivariateNormSum_nonneg xy)]
  intro i
  rw [Real.norm_eq_abs]
  exact y_coord_abs_le_bivariateNormSum xy i

/-! ### Sum norm bounds -/

/-- The norm of a sum is bounded by cardinality times a uniform bound on summand norms. -/
lemma norm_sum_le_card_mul {α β : Type*} [Fintype α] [SeminormedAddCommGroup β]
    (f : α → β) (B : ℝ) (hB : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, f i‖ ≤ (Fintype.card α : ℝ) * B := by
  calc ‖∑ i, f i‖ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ (Fintype.card α) • B := Finset.sum_le_card_nsmul _ _ _ (fun i _ => hB i)
    _ = (Fintype.card α : ℝ) * B := nsmul_eq_mul _ _

/-! ### CDF bounds -/

/-- The standard normal CDF has norm bounded by 1. -/
lemma norm_stdNormalCDF_le_one (x : ℝ) : ‖stdNormalCDF x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_nonneg x)]
  exact stdNormalCDF_le_one x

/-! ### Polynomial growth algebraic bounds -/

/-- Algebraic bound for upgrading polynomial growth exponent.
If `S ≥ 0` and `m ≥ 0`, then `S * (1 + S^m) ≤ 2 * (1 + S^(m+1))`. -/
lemma polyGrowth_mul_absorb {S m : ℝ} (hS : 0 ≤ S) (hm : 0 ≤ m) :
    S * (1 + S^m) ≤ 2 * (1 + S^(m+1)) := by
  let m' := m + 1
  -- S ≤ 1 + S^m'
  have h1 : S ≤ 1 + S^m' := by
    by_cases hS_le : S ≤ 1
    · calc S ≤ 1 := hS_le
        _ ≤ 1 + S^m' := le_add_of_nonneg_right (Real.rpow_nonneg hS _)
    · push Not at hS_le
      have hS_ge_one : 1 ≤ S := le_of_lt hS_le
      calc S = S^(1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ S^m' := Real.rpow_le_rpow_of_exponent_le hS_ge_one (by linarith : 1 ≤ m')
        _ ≤ 1 + S^m' := le_add_of_nonneg_left (by norm_num)
  -- S * S^m ≤ 1 + S^m'
  have h3 : S * S^m ≤ 1 + S^m' := by
    by_cases hS_zero : S = 0
    · simp [hS_zero]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne hS (fun h => hS_zero h.symm)
      -- S * S^m = S^{1+m} = S^m'
      have h_pow_add : S * S^m = S^m' := by
        have h1' : S^(1 + m) = S^(1 : ℝ) * S^m := Real.rpow_add hS_pos 1 m
        rw [Real.rpow_one] at h1'
        rw [← h1']
        simp only [m']
        congr 1
        ring
      rw [h_pow_add]
      exact le_add_of_nonneg_left (by norm_num)
  calc S * (1 + S^m) = S + S * S^m := by ring
    _ ≤ (1 + S^m') + (1 + S^m') := add_le_add h1 h3
    _ = 2 * (1 + S^m') := by ring

/-- Drift bound upgrade: from `n * S * C * (1 + S^m)` to `C' * (1 + S^(m+1))`. -/
lemma drift_bound_upgrade (n_card : ℕ) {S C m : ℝ} (hS : 0 ≤ S) (hC : 0 < C) (hm : 0 ≤ m) :
    (n_card : ℝ) * S * C * (1 + S^m) ≤ ((n_card : ℝ) * C * 4) * (1 + S^(m+1)) := by
  have h_algebra : S * (1 + S^m) ≤ 2 * (1 + S^(m+1)) := polyGrowth_mul_absorb hS hm
  calc (n_card : ℝ) * S * C * (1 + S^m)
      = (n_card : ℝ) * C * (S * (1 + S^m)) := by ring
    _ ≤ (n_card : ℝ) * C * (2 * (1 + S^(m+1))) := by
        apply mul_le_mul_of_nonneg_left h_algebra
        apply mul_nonneg (Nat.cast_nonneg _) (le_of_lt hC)
    _ = ((n_card : ℝ) * C * 2) * (1 + S^(m+1)) := by ring
    _ ≤ ((n_card : ℝ) * C * 4) * (1 + S^(m+1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hn_nn : (0 : ℝ) ≤ (n_card : ℝ) := Nat.cast_nonneg _
        have hC_nn : 0 ≤ C := le_of_lt hC
        nlinarith

/-- Laplacian bound upgrade: from `n * C * (1 + S^m)` to `C' * (1 + S^m)`, where
`C' = max 1 n * C`. -/
lemma laplacian_bound_upgrade (n_card : ℕ) {S C m : ℝ} (hS : 0 ≤ S) (hC : 0 < C) (_ : 0 ≤ m) :
    (n_card : ℝ) * C * (1 + S^m) ≤ (max 1 (n_card : ℝ) * C) * (1 + S^m) := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (le_of_lt hC)
  exact le_max_right _ _

/-- The constant `max 1 n * C` of `laplacian_bound_upgrade` is positive when `C > 0`. -/
lemma laplacian_C'_pos (n_card : ℕ) {C : ℝ} (hC : 0 < C) :
    0 < max 1 (n_card : ℝ) * C :=
  mul_pos (lt_max_of_lt_left one_pos) hC

/-! ### Arithmetic helpers -/

/-- `1 - ρ² > 0` when `|ρ| < 1`. -/
lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (h : |ρ| < 1) : 0 < 1 - ρ^2 := by
  have h1 : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr h
  linarith

/-- `|ρ| < 1` from `0 < ρ < 1`. -/
lemma abs_lt_one_of_pos_lt_one {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : |ρ| < 1 :=
  abs_lt.mpr ⟨by linarith, hρ.2⟩

/-- `C (S + S^(m+1)) ≤ 2C (1 + S^(m+1))` when `C ≥ 0` and `S ≤ 1 + S^(m+1)`. -/
lemma nlinarith_poly_bound {C m S : ℝ} (hC : 0 ≤ C) (hS_le : S ≤ 1 + S ^ (m + 1)) :
    C * (S + S ^ (m + 1)) ≤ 2 * C * (1 + S ^ (m + 1)) := by
  nlinarith

/-- `1 + 2 S^m ≤ 3 (1 + S^m)` when `S^m ≥ 0`. -/
lemma nlinarith_rpow_factor {m S : ℝ} (hS : 0 ≤ S ^ m) :
    1 + 2 * S ^ m ≤ 3 * (1 + S ^ m) := by
  nlinarith

/-- `m + 1 ≥ 0` when `m ≥ 0`. -/
lemma hm_plus_one_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ m + 1 := by linarith

/-- `m + 1 ≠ 0` when `m ≥ 0`. -/
lemma hm_plus_one_ne_zero {m : ℝ} (hm : 0 ≤ m) : m + (1 : ℝ) ≠ 0 := by linarith

/-- `u ≤ 1 + u^(m+1)` for `u, m ≥ 0`. -/
lemma norm_le_one_add_rpow {u m : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) : u ≤ 1 + u ^ (m + 1) := by
  by_cases h : u ≤ 1
  · have hpow : 0 ≤ u ^ (m + 1) := Real.rpow_nonneg hu _
    linarith
  · have hu1 : 1 ≤ u := le_of_not_ge h
    have : u ≤ u ^ (m + 1) := by
      have : u ^ (1 : ℝ) ≤ u ^ (m + 1) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      simpa [Real.rpow_one] using this
    linarith

/-- `S^(m+1) = S^m * S` for `S ≥ 0`, `m ≥ 0`. -/
lemma rpow_add_one_eq_mul {S m : ℝ} (hS : 0 ≤ S) (hm : 0 ≤ m) :
    S ^ (m + 1) = S ^ m * S := by
  have hm_sum_ne : m + (1 : ℝ) ≠ 0 := hm_plus_one_ne_zero hm
  have h := Real.rpow_add' hS hm_sum_ne
  simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using h

/-- `1 + a + b ≤ 1 + 2S` when `a, b ≤ S`. -/
lemma grad_bound_sum_le {a b S : ℝ} (ha : a ≤ S) (hb : b ≤ S) :
    1 + a + b ≤ 1 + 2 * S := by linarith

/-- `‖Φ(x)‖ ≤ 1`. -/
lemma cdf_norm_le_one (x : ℝ) : ‖stdNormalCDF x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_nonneg _)]
  exact stdNormalCDF_le_one _

/-! ### Nonnegativity and monotonicity facts -/

/-- `0 ≤ 1` in `ℝ`. -/
lemma zero_le_one' : (0 : ℝ) ≤ 1 := by linarith

/-- `0 < C` implies `0 ≤ C`. -/
lemma nonneg_of_pos {C : ℝ} (hC : 0 < C) : 0 ≤ C := le_of_lt hC

/-- `a ≤ a + b^m` when `b ≥ 0`. -/
lemma le_add_rpow_nonneg {a b m : ℝ} (hb : 0 ≤ b) :
    a ≤ a + b ^ m := by
  have h : 0 ≤ b ^ m := Real.rpow_nonneg hb m
  linarith

/-- `a ≤ a + ‖x‖^m`. -/
lemma le_add_norm_rpow {a : ℝ} {E : Type*} [SeminormedAddCommGroup E] (x : E) (m : ℝ) :
    a ≤ a + ‖x‖ ^ m := by
  have h : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
  linarith

/-- `1 + a^m ≤ 1 + b^m` when `0 ≤ a ≤ b` and `m ≥ 0`. -/
lemma one_add_rpow_mono_nonneg {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 ≤ m) :
    1 + a ^ m ≤ 1 + b ^ m := by
  have h : a ^ m ≤ b ^ m := Real.rpow_le_rpow ha hab hm
  linarith

/-- `‖a‖ ≤ ‖a‖ + ‖b‖`. -/
lemma norm_le_norm_add_norm {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖a‖ + ‖b‖ := by
  have h : 0 ≤ ‖b‖ := norm_nonneg b
  linarith

/-- `‖a‖ ≤ ‖b‖ + ‖a‖`. -/
lemma norm_le_add_norm_left {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖b‖ + ‖a‖ := by
  have h : 0 ≤ ‖b‖ := norm_nonneg b
  linarith

/-- If `a = b + c` then `b = a - c`. -/
lemma eq_sub_of_add_eq {a b c : ℝ} (h : a = b + c) : b = a - c := by linarith

/-- If `a = b + c` then `b d = a d - c d`. -/
lemma mul_eq_sub_mul_of_add_eq {a b c d : ℝ} (h : a = b + c) : b * d = a * d - c * d := by
  linarith [congrArg (· * d) h]

/-- `1 + a ≤ 1 + b` when `a ≤ b`. -/
lemma one_add_le_one_add {a b : ℝ} (h : a ≤ b) : 1 + a ≤ 1 + b := by linarith

end Gaussian
