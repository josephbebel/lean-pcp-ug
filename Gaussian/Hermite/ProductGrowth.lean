import Gaussian.Hermite.Arithmetic
import Gaussian.Hermite.Derivative
import Gaussian.Hermite.PolynomialBound

/-!
# Growth of products of Hermite polynomials

The product `h_m h_k` and its derivative have polynomial growth, in the form required by
`gaussianIBP_1d_poly`.
-/

namespace Gaussian
open Polynomial Gaussian.Hermite
/-- The product `g = h_m h_k` of two Hermite polynomials satisfies the growth hypothesis of
`gaussianIBP_1d_poly`: there are `C > 0` and `M ≥ 0` with
`|g(z)| + |g'(z)| ≤ C (1 + |z|^M) exp(z²/4)` for all `z`.

Both `|h_m h_k|` and `|g'| = |h_m' h_k + h_m h_k'|` are bounded by polynomials, using
`hermite_polynomial_bound` and `h_n' = n h_{n-1}`; one can take `M = 2(m + k)`. This allows
integration by parts in integrals such as `∫ x·h_m·h_k dγ`. -/
lemma hermite_product_growth_for_ibp (m k : ℕ) :
    ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧ ∀ z,
      |aeval z (hermite m) * aeval z (hermite k)| +
      |deriv (fun x => aeval x (hermite m) * aeval x (hermite k)) z| ≤
        C * (1 + |z| ^ M) * Real.exp (z ^ 2 / 4) := by
  obtain ⟨C_m, hC_m_pos, hC_m⟩ := Gaussian.Hermite.hermite_polynomial_bound m
  obtain ⟨C_k, hC_k_pos, hC_k⟩ := Gaussian.Hermite.hermite_polynomial_bound k
  -- For derivatives: h'_n = n * h_{n-1}, so |h'_n| ≤ n * C_{n-1} * (1 + |z|^{n-1})
  obtain ⟨C_m1, hC_m1_pos, hC_m1⟩ := Gaussian.Hermite.hermite_polynomial_bound (m - 1)
  obtain ⟨C_k1, hC_k1_pos, hC_k1⟩ := Gaussian.Hermite.hermite_polynomial_bound (k - 1)
  let deg : ℕ := 2 * (m + k)
  let C := 16 * ((C_m * C_k) + (m * C_m1 * C_k) + (k * C_m * C_k1) + 1)
  use C, deg
  have hC_pos : 0 < C := by
    have h1 : 0 < C_m * C_k := mul_pos hC_m_pos hC_k_pos
    have h2 : 0 ≤ (m : ℝ) * C_m1 * C_k := by positivity
    have h3 : 0 ≤ (k : ℝ) * C_m * C_k1 := by positivity
    linarith
  refine ⟨hC_pos, Nat.cast_nonneg _, ?_⟩
  intro z
  have h_exp_ge_one : 1 ≤ Real.exp (z ^ 2 / 4) := Real.one_le_exp (by positivity)
  have hdeg_nn : 0 ≤ |z| ^ deg := pow_nonneg (abs_nonneg _) _
  have poly_prod_bound : ∀ a b : ℕ, (1 + |z| ^ a) * (1 + |z| ^ b) ≤ 4 * (1 + |z| ^ (a + b)) :=
    fun a b => one_add_rpow_mul_le_four a b
  -- Bound product term |h_m * h_k|
  have h_prod : |aeval z (hermite m) * aeval z (hermite k)| ≤
      4 * C_m * C_k * (1 + |z| ^ (m + k)) := by
    calc |aeval z (hermite m) * aeval z (hermite k)|
        = |aeval z (hermite m)| * |aeval z (hermite k)| := abs_mul _ _
      _ ≤ (C_m * (1 + |z| ^ m)) * (C_k * (1 + |z| ^ k)) := by
          apply mul_le_mul (hC_m z) (hC_k z) (abs_nonneg _)
          exact mul_nonneg hC_m_pos.le (by positivity)
      _ = C_m * C_k * ((1 + |z| ^ m) * (1 + |z| ^ k)) := by ring
      _ ≤ C_m * C_k * (4 * (1 + |z| ^ (m + k))) := by
          apply mul_le_mul_of_nonneg_left (poly_prod_bound m k) (mul_pos hC_m_pos hC_k_pos).le
      _ = 4 * C_m * C_k * (1 + |z| ^ (m + k)) := by ring
  -- Bound derivative using product rule: (h_m h_k)' = h'_m h_k + h_m h'_k
  have h_deriv_eq : deriv (fun x => aeval x (hermite m) * aeval x (hermite k)) z =
      deriv (fun x => aeval x (hermite m)) z * aeval z (hermite k) +
      aeval z (hermite m) * deriv (fun x => aeval x (hermite k)) z :=
    deriv_mul (differentiable_aeval_hermite m).differentiableAt
        (differentiable_aeval_hermite k).differentiableAt
  have h_deriv_m : |deriv (fun x => aeval x (hermite m)) z| ≤ m * C_m1 * (1 + |z| ^ (m - 1)) := by
    rw [deriv_aeval_hermite]
    calc |↑m * aeval z (hermite (m - 1))|
        = |↑m| * |aeval z (hermite (m - 1))| := abs_mul _ _
      _ = ↑m * |aeval z (hermite (m - 1))| := by rw [abs_of_nonneg (Nat.cast_nonneg m)]
      _ ≤ ↑m * (C_m1 * (1 + |z| ^ (m - 1))) := by
          apply mul_le_mul_of_nonneg_left (hC_m1 z) (Nat.cast_nonneg m)
      _ = m * C_m1 * (1 + |z| ^ (m - 1)) := by ring
  have h_deriv_k : |deriv (fun x => aeval x (hermite k)) z| ≤ k * C_k1 * (1 + |z| ^ (k - 1)) := by
    rw [deriv_aeval_hermite]
    calc |↑k * aeval z (hermite (k - 1))|
        = |↑k| * |aeval z (hermite (k - 1))| := abs_mul _ _
      _ = ↑k * |aeval z (hermite (k - 1))| := by rw [abs_of_nonneg (Nat.cast_nonneg k)]
      _ ≤ ↑k * (C_k1 * (1 + |z| ^ (k - 1))) := by
          apply mul_le_mul_of_nonneg_left (hC_k1 z) (Nat.cast_nonneg k)
      _ = k * C_k1 * (1 + |z| ^ (k - 1)) := by ring
  -- Bound the full derivative
  have h_deriv_bound : |deriv (fun x => aeval x (hermite m) * aeval x (hermite k)) z| ≤
      4 * m * C_m1 * C_k * (1 + |z| ^ (m - 1 + k)) +
      4 * k * C_m * C_k1 * (1 + |z| ^ (m + (k - 1))) := by
    rw [h_deriv_eq]
    calc |deriv (fun x => aeval x (hermite m)) z * aeval z (hermite k) +
           aeval z (hermite m) * deriv (fun x => aeval x (hermite k)) z|
        ≤ |deriv (fun x => aeval x (hermite m)) z * aeval z (hermite k)| +
          |aeval z (hermite m) * deriv (fun x => aeval x (hermite k)) z| := abs_add_le _ _
      _ = |deriv (fun x => aeval x (hermite m)) z| * |aeval z (hermite k)| +
          |aeval z (hermite m)| * |deriv (fun x => aeval x (hermite k)) z| := by
          rw [abs_mul, abs_mul]
      _ ≤ (m * C_m1 * (1 + |z| ^ (m - 1))) * (C_k * (1 + |z| ^ k)) +
          (C_m * (1 + |z| ^ m)) * (k * C_k1 * (1 + |z| ^ (k - 1))) := by
          apply add_le_add
          · apply mul_le_mul h_deriv_m (hC_k z) (abs_nonneg _) (by positivity)
          · apply mul_le_mul (hC_m z) h_deriv_k (abs_nonneg _) (by positivity)
      _ = m * C_m1 * C_k * ((1 + |z| ^ (m - 1)) * (1 + |z| ^ k)) +
          k * C_m * C_k1 * ((1 + |z| ^ m) * (1 + |z| ^ (k - 1))) := by ring
      _ ≤ m * C_m1 * C_k * (4 * (1 + |z| ^ (m - 1 + k))) +
          k * C_m * C_k1 * (4 * (1 + |z| ^ (m + (k - 1)))) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left (poly_prod_bound (m - 1) k) (by positivity)
          · apply mul_le_mul_of_nonneg_left (poly_prod_bound m (k - 1)) (by positivity)
      _ = 4 * m * C_m1 * C_k * (1 + |z| ^ (m - 1 + k)) +
          4 * k * C_m * C_k1 * (1 + |z| ^ (m + (k - 1))) := by ring
  -- `|z|^a ≤ 1 + |z|^b` for `a ≤ b`
  have h_deg_bound1 : |z| ^ (m - 1 + k) ≤ |z| ^ deg + 1 := by
    have h := rpow_natCast_le_one_add (z := z) (a := m - 1 + k) (b := deg) (by simp [deg]; omega)
    linarith
  have h_deg_bound2 : |z| ^ (m + (k - 1)) ≤ |z| ^ deg + 1 := by
    have h := rpow_natCast_le_one_add (z := z) (a := m + (k - 1)) (b := deg) (by simp [deg]; omega)
    linarith
  have h_deg_bound0 : |z| ^ (m + k) ≤ |z| ^ deg + 1 := by
    have h := rpow_natCast_le_one_add (z := z) (a := m + k) (b := deg) (by simp [deg]; omega)
    linarith
  calc |aeval z (hermite m) * aeval z (hermite k)| +
         |deriv (fun x => aeval x (hermite m) * aeval x (hermite k)) z|
      ≤ 4 * C_m * C_k * (1 + |z| ^ (m + k)) +
        (4 * m * C_m1 * C_k * (1 + |z| ^ (m - 1 + k)) +
         4 * k * C_m * C_k1 * (1 + |z| ^ (m + (k - 1)))) := add_le_add h_prod h_deriv_bound
    _ ≤ 4 * C_m * C_k * (2 + |z| ^ deg) +
        (4 * m * C_m1 * C_k * (2 + |z| ^ deg) +
         4 * k * C_m * C_k1 * (2 + |z| ^ deg)) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [h_deg_bound0]
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [h_deg_bound1]
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [h_deg_bound2]
    _ = 4 * (C_m * C_k + m * C_m1 * C_k + k * C_m * C_k1) * (2 + |z| ^ deg) := by ring
    _ ≤ 4 * (C_m * C_k + m * C_m1 * C_k + k * C_m * C_k1 + 1) * (2 + |z| ^ deg) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : 0 < C_m * C_k := mul_pos hC_m_pos hC_k_pos
        linarith
    _ ≤ 16 * (C_m * C_k + m * C_m1 * C_k + k * C_m * C_k1 + 1) * (1 + |z| ^ deg) := by
        have hbase : 2 + |z| ^ deg ≤ 4 * (1 + |z| ^ deg) := by linarith [hdeg_nn]
        have h1 : 0 < C_m * C_k := mul_pos hC_m_pos hC_k_pos
        have hcoeff_pos : 0 < 4 * (C_m * C_k + m * C_m1 * C_k + k * C_m * C_k1 + 1) := by linarith
        have h_step : 4 * (C_m * C_k + m * C_m1 * C_k + k * C_m * C_k1 + 1) * (2 + |z| ^ deg) ≤
            4 * (C_m * C_k + m * C_m1 * C_k + k * C_m * C_k1 + 1) * (4 * (1 + |z| ^ deg)) :=
          mul_le_mul_of_nonneg_left hbase hcoeff_pos.le
        nlinarith
    _ = C * (1 + |z| ^ deg) := by simp only [C]
    _ ≤ C * (1 + |z| ^ deg) * Real.exp (z ^ 2 / 4) := by
        have hpoly_pos : 0 < 1 + |z| ^ deg := by linarith [hdeg_nn]
        have h_exp_pos : 0 < Real.exp (z ^ 2 / 4) := Real.exp_pos _
        have h_target : C * (1 + |z| ^ deg) ≤ C * (1 + |z| ^ deg) * Real.exp (z ^ 2 / 4) := by
          calc C * (1 + |z| ^ deg)
              = C * (1 + |z| ^ deg) * 1 := by ring
            _ ≤ C * (1 + |z| ^ deg) * Real.exp (z ^ 2 / 4) := by
                apply mul_le_mul_of_nonneg_left h_exp_ge_one
                exact mul_nonneg hC_pos.le hpoly_pos.le
        exact h_target
    _ = C * (1 + |z| ^ (deg : ℝ)) * Real.exp (z ^ 2 / 4) := by
        congr 2
        rw [← Real.rpow_natCast |z| deg]
end Gaussian
