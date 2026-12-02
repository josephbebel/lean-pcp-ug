import Gaussian.Hermite.Derivative
import Gaussian.Hermite.PolynomialBound

/-!
# Growth of composed Hermite polynomials

A growth bound for `z ↦ h_n(a + b*z)` and its derivative, in the form required by
`gaussianIBP_compose`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory Gaussian.Hermite
/-- Growth bound for composed Hermite polynomials, in the form required by `gaussianIBP_compose`:
for every `n`, `a`, `b` there are `C > 0` and `m ≥ 0` with
  `|h_n(a + b*z)| + |b| * |h_n'(a + b*z)| ≤ C * (1 + |z|^m) * exp(z²/4)` for all `z`.

The proof takes `m = n`: it bounds `h_n` and `h_n' = n h_{n-1}` by polynomials
(`hermite_polynomial_bound`), uses `|a + b z| ≤ M (1 + |z|)` with `M = max(|a| + 1, |b| + 1)`, and
finally `exp(z²/4) ≥ 1`. -/
lemma hermite_composed_growth_for_gaussianIBP (n : ℕ) (a b : ℝ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z,
      |aeval (a + b * z) (hermite n)| + |b| * |deriv (fun y => aeval y (hermite n)) (a + b * z)| ≤
        C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) := by
  -- Polynomial bounds for h_n and h_{n-1}
  obtain ⟨C_n, hC_n_pos, hC_n⟩ := Gaussian.Hermite.hermite_polynomial_bound n
  obtain ⟨C_n1, hC_n1_pos, hC_n1⟩ := Gaussian.Hermite.hermite_polynomial_bound (n - 1)
  set M := max (|a| + 1) (|b| + 1) with hM_def
  have hM_pos : 0 < M := lt_max_of_lt_left (by linarith [abs_nonneg a])
  have hM_ge_1 : 1 ≤ M := le_max_of_le_left (by linarith [abs_nonneg a])
  have ha_le : |a| ≤ M := le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_left _ _)
  have hb_le : |b| ≤ M := le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _)
  -- The derivative: deriv (aeval · hermite n) y = n * aeval y (hermite (n-1))
  have hderiv : ∀ y, deriv (fun t => aeval t (hermite n)) y = (n : ℝ) * aeval y (hermite (n - 1)) :=
    fun y => congrFun (deriv_aeval_hermite n) y
  set K := (C_n + M * n * C_n1) * (1 + M ^ n * 2 ^ n) with hK_def
  have hK_pos : 0 < K := by positivity
  refine ⟨K + 1, (n : ℝ), by positivity, Nat.cast_nonneg n, fun z => ?_⟩
  -- Bound |a + b*z| ≤ M * (1 + |z|)
  have h_lin : |a + b * z| ≤ M * (1 + |z|) := by
    calc |a + b * z| ≤ |a| + |b * z| := abs_add_le _ _
      _ = |a| + |b| * |z| := by rw [abs_mul]
      _ ≤ M + M * |z| := by linarith [mul_le_mul_of_nonneg_right hb_le (abs_nonneg z)]
      _ = M * (1 + |z|) := by ring
  -- Bound (1 + |z|)^n ≤ 2^n * (1 + |z|^n)
  have h_pow : (1 + |z|) ^ n ≤ 2 ^ n * (1 + |z| ^ n) := by
    have := add_pow_le (a := (1 : ℝ)) (b := |z|) (by norm_num) (abs_nonneg _) n
    calc (1 + |z|)^n ≤ 2^(n-1) * (1^n + |z|^n) := this
      _ = 2^(n-1) * (1 + |z|^n) := by simp
      _ ≤ 2^n * (1 + |z|^n) := by gcongr <;> [norm_num; exact Nat.sub_le n 1]
  -- Bound for |h_n(a + b*z)|
  have h1 : |aeval (a + b * z) (hermite n)| ≤ C_n * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by
    calc |aeval (a + b * z) (hermite n)|
        ≤ C_n * (1 + |a + b * z| ^ n) := hC_n _
      _ ≤ C_n * (1 + (M * (1 + |z|)) ^ n) := by gcongr
      _ = C_n * (1 + M ^ n * (1 + |z|) ^ n) := by rw [mul_pow]
      _ ≤ C_n * (1 + M ^ n * (2 ^ n * (1 + |z| ^ n))) := by gcongr
      _ = C_n * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by ring
  -- Bound for |b| * |n * h_{n-1}(a + b*z)|
  have h2 : |b| * |deriv (fun y => aeval y (hermite n)) (a + b * z)| ≤
      M * n * C_n1 * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by
    rw [hderiv, abs_mul]
    have h_n1 : |aeval (a + b * z) (hermite (n - 1))| ≤ C_n1 * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by
      have h1z : 1 ≤ 1 + |z| := le_add_of_nonneg_right (abs_nonneg _)
      calc |aeval (a + b * z) (hermite (n - 1))|
          ≤ C_n1 * (1 + |a + b * z| ^ (n - 1)) := hC_n1 _
        _ ≤ C_n1 * (1 + (M * (1 + |z|)) ^ (n - 1)) := by gcongr
        _ = C_n1 * (1 + M ^ (n - 1) * (1 + |z|) ^ (n - 1)) := by rw [mul_pow]
        _ ≤ C_n1 * (1 + M ^ n * (1 + |z|) ^ n) := by
            have hM_nonneg : 0 ≤ M := by linarith [hM_ge_1]
            have hMpow : M ^ (n - 1) ≤ M ^ n := by
              exact pow_le_pow_right₀ hM_ge_1 (Nat.sub_le n 1)
            have hzpow : (1 + |z|) ^ (n - 1) ≤ (1 + |z|) ^ n := by
              exact pow_le_pow_right₀ h1z (Nat.sub_le n 1)
            have hmul :
                M ^ (n - 1) * (1 + |z|) ^ (n - 1) ≤ M ^ n * (1 + |z|) ^ n := by
              exact mul_le_mul hMpow hzpow (by positivity) (by positivity)
            nlinarith [hC_n1_pos, hmul]
        _ ≤ C_n1 * (1 + M ^ n * (2 ^ n * (1 + |z| ^ n))) := by gcongr
        _ = C_n1 * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by ring
    have hn_eq : |b| * (|(n : ℝ)| * |aeval (a + b * z) (hermite (n - 1))|) =
        |b| * n * |aeval (a + b * z) (hermite (n - 1))| := by
      rw [abs_of_nonneg (α := ℝ) (Nat.cast_nonneg n)]; ring
    rw [hn_eq]
    calc |b| * n * |aeval (a + b * z) (hermite (n - 1))|
        ≤ M * n * |aeval (a + b * z) (hermite (n - 1))| := by gcongr
      _ ≤ M * n * (C_n1 * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n))) := by gcongr
      _ = M * n * C_n1 * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by ring
  -- Combine and bound by K * (1 + |z|^n) * exp(z²/4)
  have h_poly : |aeval (a + b * z) (hermite n)| + |b| * |deriv (fun y => aeval y (hermite n)) (a + b * z)| ≤
      K * (1 + |z| ^ n) := by
    calc |aeval (a + b * z) (hermite n)| + |b| * |deriv (fun y => aeval y (hermite n)) (a + b * z)|
        ≤ C_n * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) + M * n * C_n1 * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by
          linarith [h1, h2]
      _ = (C_n + M * n * C_n1) * (1 + M ^ n * 2 ^ n * (1 + |z| ^ n)) := by ring
      _ = (C_n + M * n * C_n1) * (1 + M ^ n * 2 ^ n + M ^ n * 2 ^ n * |z| ^ n) := by ring
      _ ≤ (C_n + M * n * C_n1) * (1 + M ^ n * 2 ^ n) * (1 + |z| ^ n) := by
          have hp1 : 0 ≤ M ^ n * 2 ^ n := by positivity
          have hp2 : 0 ≤ |z| ^ n := pow_nonneg (abs_nonneg _) _
          have hp3 : 0 ≤ C_n + M * n * C_n1 := by positivity
          nlinarith [hp1, hp2, hp3]
      _ = K * (1 + |z| ^ n) := by rw [hK_def]
  have h_exp : 1 ≤ Real.exp (z ^ 2 / 4) := Real.one_le_exp (by positivity)
  have h_pow_eq : |z| ^ n = |z| ^ (n : ℝ) := (Real.rpow_natCast |z| n).symm
  calc |aeval (a + b * z) (hermite n)| + |b| * |deriv (fun y => aeval y (hermite n)) (a + b * z)|
      ≤ K * (1 + |z| ^ n) := h_poly
    _ = K * (1 + |z| ^ (n : ℝ)) := by rw [h_pow_eq]
    _ ≤ K * (1 + |z| ^ (n : ℝ)) * 1 := by simp
    _ ≤ K * (1 + |z| ^ (n : ℝ)) * Real.exp (z ^ 2 / 4) := by gcongr
    _ ≤ (K + 1) * (1 + |z| ^ (n : ℝ)) * Real.exp (z ^ 2 / 4) := by
        nlinarith [h_exp, Real.rpow_nonneg (abs_nonneg z) (n : ℝ)]
end Gaussian
