import Gaussian.Measure.AbsoluteMoment
import Gaussian.Hermite.ComposedIntegrable
import Gaussian.Hermite.PolynomialBound

/-!
# Integral bound for composed Hermite polynomials

For every `m`, `a` and `b` there is `C > 0` with `∫ |h_m(a + b z)| dγ(z) ≤ C (1 + |a|^m)`.
-/

namespace Gaussian
open ProbabilityTheory Gaussian.Hermite Polynomial MeasureTheory

/-- For every `m`, `a`, `b` there is `C > 0` with `∫ |h_m(a + b z)| dγ(z) ≤ C (1 + |a|^m)`.

The constant produced depends only on `m` and `b`: from `|h_m(y)| ≤ C_m (1 + |y|^m)` and
`(|a| + |b||z|)^m ≤ 2^m (|a|^m + M^m |z|^m)` with `M = max 1 |b|`
(`ForMathlib.add_rpow_le_two_rpow_mul_add_rpow`), integration against `γ` and the moment bound
`∫ |z|^m dγ ≤ 4 m!` give the claim. -/
lemma integral_norm_hermite_composed_le (m : ℕ) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∫ z, ‖aeval (a + b * z) (hermite m)‖ ∂(gaussianReal 0 1) ≤ C * (1 + |a|^m) := by
  obtain ⟨C_m, hC_m_pos, hC_m⟩ := Gaussian.Hermite.hermite_polynomial_bound m
  set M := max 1 |b| with hM_def
  have hM_pos : 0 < M := lt_max_of_lt_left one_pos
  have hM_ge_1 : 1 ≤ M := le_max_left _ _
  have hM_ge_b : |b| ≤ M := le_max_right _ _
  -- `(|a| + |b||z|)^m ≤ 2^m (|a|^m + M^m |z|^m)`
  have h_sum_bound : ∀ z : ℝ, (|a| + |b| * |z|)^m ≤ 2^m * (|a|^m + M^m * |z|^m) := by
    intro z
    have h := ForMathlib.add_rpow_le_two_rpow_mul_add_rpow (m := m) (Nat.cast_nonneg m)
      (abs_nonneg a) (mul_nonneg (abs_nonneg b) (abs_nonneg z))
    simp only [Real.rpow_natCast] at h
    calc (|a| + |b| * |z|)^m
        ≤ 2^m * (|a|^m + (|b| * |z|)^m) := h
      _ = 2^m * (|a|^m + |b|^m * |z|^m) := by rw [mul_pow]
      _ ≤ 2^m * (|a|^m + M^m * |z|^m) := by
          gcongr
  -- `|h_m(a + bz)| ≤ C_m (1 + 2^m (|a|^m + M^m |z|^m))`
  have h_pointwise : ∀ z : ℝ, ‖aeval (a + b * z) (hermite m)‖ ≤
      C_m * (1 + 2^m * (|a|^m + M^m * |z|^m)) := by
    intro z
    rw [Real.norm_eq_abs]
    calc |aeval (a + b * z) (hermite m)|
        ≤ C_m * (1 + |a + b * z|^m) := hC_m _
      _ ≤ C_m * (1 + (|a| + |b * z|)^m) := by gcongr; exact abs_add_le _ _
      _ = C_m * (1 + (|a| + |b| * |z|)^m) := by rw [abs_mul]
      _ ≤ C_m * (1 + 2^m * (|a|^m + M^m * |z|^m)) := by gcongr; exact h_sum_bound z
  have h_pointwise' : ∀ z : ℝ, ‖aeval (a + b * z) (hermite m)‖ ≤
      C_m * (1 + 2^m * |a|^m) + C_m * 2^m * M^m * |z|^m := by
    intro z
    calc ‖aeval (a + b * z) (hermite m)‖
        ≤ C_m * (1 + 2^m * (|a|^m + M^m * |z|^m)) := h_pointwise z
      _ = C_m * (1 + 2^m * |a|^m + 2^m * M^m * |z|^m) := by ring
      _ = C_m * (1 + 2^m * |a|^m) + C_m * 2^m * M^m * |z|^m := by ring
  -- Absolute moment of the standard Gaussian: `∫ |z|^m dγ ≤ 4 m!`
  have h_moment : ∫ z, |z|^m ∂(gaussianReal 0 1) ≤ 4 * (m.factorial : ℝ) :=
    integral_abs_pow_gaussianReal_le m
  have h_int_bound : ∫ z, ‖aeval (a + b * z) (hermite m)‖ ∂(gaussianReal 0 1) ≤
      C_m * (1 + 2^m * |a|^m) + C_m * 2^m * M^m * (4 * (m.factorial : ℝ)) := by
    have h_abs_pow_int : Integrable (fun z : ℝ => |z| ^ m) (gaussianReal 0 1) := by
      have h := integrable_abs_rpow_gaussianReal (m := (m : ℝ)) (Nat.cast_nonneg m)
      simpa [Real.rpow_natCast] using h
    calc ∫ z, ‖aeval (a + b * z) (hermite m)‖ ∂(gaussianReal 0 1)
        ≤ ∫ z, (C_m * (1 + 2^m * |a|^m) + C_m * 2^m * M^m * |z|^m) ∂(gaussianReal 0 1) := by
          apply integral_mono
          · exact (hermite_composed_integrable_gaussianReal m a b).norm
          · apply Integrable.add (integrable_const _)
            exact h_abs_pow_int.const_mul (C_m * 2 ^ m * M ^ m)
          · exact h_pointwise'
      _ = C_m * (1 + 2^m * |a|^m) + C_m * 2^m * M^m * ∫ z, |z|^m ∂(gaussianReal 0 1) := by
          rw [integral_add (integrable_const _)]
          · simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
            rw [integral_const_mul (μ := gaussianReal 0 1) (r := (C_m * 2 ^ m * M ^ m))
              (f := fun z : ℝ => |z| ^ m)]
          · exact h_abs_pow_int.const_mul (C_m * 2 ^ m * M ^ m)
      _ ≤ C_m * (1 + 2^m * |a|^m) + C_m * 2^m * M^m * (4 * (m.factorial : ℝ)) := by
          have hcoef : 0 ≤ C_m * 2 ^ m * M ^ m := by
            have hCm : 0 ≤ C_m := le_of_lt hC_m_pos
            have h2m : 0 ≤ (2 : ℝ) ^ m := by positivity
            have hMm : 0 ≤ M ^ m := by positivity
            exact mul_nonneg (mul_nonneg hCm h2m) hMm
          have hmul :=
            add_le_add_left (mul_le_mul_of_nonneg_left h_moment hcoef) (C_m * (1 + 2 ^ m * |a| ^ m))
          simpa [add_comm, add_left_comm, add_assoc] using hmul
  -- Take `C = C_m (1 + 2^m) + C_m 2^m M^m · 4 m!`
  set K := C_m * 2^m * M^m * (4 * (m.factorial : ℝ)) with hK_def
  have hK_pos : 0 < K := by positivity
  use C_m * (1 + 2^m) + K
  constructor
  · positivity
  · -- Elementary inequalities
    have h1 : 1 + 2^m * |a|^m ≤ (1 + 2^m) * (1 + |a|^m) := by
      have hp : 0 ≤ |a|^m := pow_nonneg (abs_nonneg _) _
      nlinarith [hp, pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) m]
    have h3 : 1 ≤ 1 + |a|^m := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    calc ∫ z, ‖aeval (a + b * z) (hermite m)‖ ∂(gaussianReal 0 1)
        ≤ C_m * (1 + 2^m * |a|^m) + K := h_int_bound
      _ ≤ C_m * ((1 + 2^m) * (1 + |a|^m)) + K := by
          have hCm : 0 < C_m := hC_m_pos
          nlinarith [h1, hCm]
      _ = C_m * (1 + 2^m) * (1 + |a|^m) + K := by ring
      _ ≤ C_m * (1 + 2^m) * (1 + |a|^m) + K * (1 + |a|^m) := by
          have : K ≤ K * (1 + |a|^m) := le_mul_of_one_le_right hK_pos.le h3
          linarith
      _ = (C_m * (1 + 2^m) + K) * (1 + |a|^m) := by ring
end Gaussian
