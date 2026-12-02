import Gaussian.Hermite.PolynomialBound
import Gaussian.Hermite.Derivative
import Gaussian.Hermite.Multi
import Gaussian.Measure.Mean
import Gaussian.Integrability.Basic

namespace Gaussian
open MeasureTheory Polynomial ProbabilityTheory Gaussian Gaussian.Hermite
/-! # Integrability of Hermite polynomials against the Gaussian measure

Hermite polynomials have polynomial growth, which the Gaussian density dominates. This file
proves that `h_n`, `x h_n`, `h_m h_n`, `x h_m h_n` and their constant multiples are integrable
against the standard Gaussian, as used in the orthogonality proofs. -/

/-- Hermite polynomials are integrable against the standard Gaussian measure.

This follows from the growth bound `|h_n(x)| ≤ C(1 + |x|^n)` and the finiteness of Gaussian
moments. -/
lemma hermite_integrable_gaussianReal (n : ℕ) :
    Integrable (fun x => aeval x (hermite n)) (gaussianReal 0 1) := by
  obtain ⟨C, hC_pos, hC⟩ := Gaussian.Hermite.hermite_polynomial_bound n
  -- Dominate by `C (1 + |x|^n)`
  have hg_int : Integrable (fun x => C * (1 + |x| ^ n)) (gaussianReal 0 1) := by
    apply Integrable.const_mul
    apply Integrable.add (integrable_const (1 : ℝ))
    -- |x|^n is integrable against Gaussian
    have h := integrable_abs_rpow_gaussianReal (m := n) (by positivity : (0 : ℝ) ≤ n)
    exact h.congr (by
      filter_upwards with x
      exact Real.rpow_natCast |x| n)
  refine Integrable.mono' hg_int ?_ ?_
  · -- Measurability
    exact (differentiable_aeval_hermite n).continuous.aestronglyMeasurable
  · -- Pointwise bound
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hC x

/-- Products of Hermite polynomials are integrable against the standard Gaussian measure.

The proof uses the bound `|h_m h_n| ≤ 4 C_m C_n (1 + |x|^{m+n})`. -/
lemma hermite_mul_integrable_gaussianReal (m n : ℕ) :
    Integrable (fun x => aeval x (hermite m) * aeval x (hermite n)) (gaussianReal 0 1) := by
  -- Get polynomial bounds for both Hermite polynomials
  obtain ⟨Cm, hCm_pos, hCm⟩ := Gaussian.Hermite.hermite_polynomial_bound m
  obtain ⟨Cn, hCn_pos, hCn⟩ := Gaussian.Hermite.hermite_polynomial_bound n
  -- `|h_m h_n| ≤ C_m C_n (1 + a^m)(1 + a^n)` and `(1 + a^m)(1 + a^n) ≤ 4 (1 + a^{m+n})`,
  -- with `a = |x|`
  have h_prod_bound : ∀ x : ℝ, |aeval x (hermite m) * aeval x (hermite n)| ≤
      4 * Cm * Cn * (1 + |x| ^ (m + n)) := by
    intro x
    calc |aeval x (hermite m) * aeval x (hermite n)|
        = |aeval x (hermite m)| * |aeval x (hermite n)| := abs_mul _ _
      _ ≤ (Cm * (1 + |x| ^ m)) * (Cn * (1 + |x| ^ n)) := by
          apply mul_le_mul (hCm x) (hCn x) (abs_nonneg _) (by positivity)
      _ = Cm * Cn * ((1 + |x| ^ m) * (1 + |x| ^ n)) := by ring
      _ ≤ Cm * Cn * (4 * (1 + |x| ^ (m + n))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          -- (1 + a^m)(1 + a^n) = 1 + a^m + a^n + a^{m+n} ≤ 4(1 + a^{m+n})
          have h : (1 + |x| ^ m) * (1 + |x| ^ n) ≤ 4 * (1 + |x| ^ (m + n)) := by
            have h1 : |x| ^ m ≤ 1 + |x| ^ (m + n) := by
              rcases le_or_gt |x| 1 with hle | hgt
              · calc |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
                  _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
              · calc |x| ^ m ≤ |x| ^ (m + n) := pow_le_pow_right₀ hgt.le (Nat.le_add_right m n)
                  _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_left (by linarith)
            have h2 : |x| ^ n ≤ 1 + |x| ^ (m + n) := by
              rcases le_or_gt |x| 1 with hle | hgt
              · calc |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
                  _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
              · calc |x| ^ n ≤ |x| ^ (m + n) := pow_le_pow_right₀ hgt.le (Nat.le_add_left n m)
                  _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_left (by linarith)
            have hmn_nonneg : 0 ≤ |x| ^ (m + n) := pow_nonneg (abs_nonneg _) _
            calc (1 + |x| ^ m) * (1 + |x| ^ n)
                = 1 + |x| ^ m + |x| ^ n + |x| ^ m * |x| ^ n := by ring
              _ = 1 + |x| ^ m + |x| ^ n + |x| ^ (m + n) := by rw [← pow_add]
              _ ≤ (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) +
                    |x| ^ (m + n) := by linarith [h1, h2]
              _ ≤ (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) +
                    (1 + |x| ^ (m + n)) := by linarith
              _ = 4 * (1 + |x| ^ (m + n)) := by ring
          exact h
      _ = 4 * Cm * Cn * (1 + |x| ^ (m + n)) := by ring
  -- Dominate by `4 C_m C_n (1 + |x|^{m+n})`
  have hg_int : Integrable (fun x => 4 * Cm * Cn * (1 + |x| ^ (m + n))) (gaussianReal 0 1) := by
    apply Integrable.const_mul
    apply Integrable.add (integrable_const (1 : ℝ))
    have h := integrable_abs_rpow_gaussianReal (m := ((m + n : ℕ) : ℝ)) (by positivity)
    exact h.congr (by
      filter_upwards with x
      exact Real.rpow_natCast |x| (m + n))
  refine Integrable.mono' hg_int ?_ ?_
  · -- Measurability
    apply Continuous.aestronglyMeasurable
    exact (differentiable_aeval_hermite m).continuous.mul (differentiable_aeval_hermite n).continuous
  · -- Pointwise bound
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact h_prod_bound x

/-- `x h_n(x)` is integrable against the standard Gaussian measure. -/
lemma x_mul_hermite_integrable_gaussianReal (n : ℕ) :
    Integrable (fun x => x * aeval x (hermite n)) (gaussianReal 0 1) := by
  obtain ⟨C, hC_pos, hC⟩ := Gaussian.Hermite.hermite_polynomial_bound n
  -- Dominate by `C (|x| + |x|^{n+1})`
  have hg_int : Integrable (fun x => C * (|x| + |x| ^ (n + 1))) (gaussianReal 0 1) := by
    apply Integrable.const_mul
    apply Integrable.add (f := fun x : ℝ => |x|) (g := fun x => |x| ^ (n + 1))
    · -- |x| is integrable
      have h := integrable_abs_rpow_gaussianReal (m := 1) (by norm_num : (0 : ℝ) ≤ 1)
      exact h.congr (by
        filter_upwards with x
        simp only [Real.rpow_one])
    · -- |x|^{n+1} is integrable
      have h := integrable_abs_rpow_gaussianReal (m := ((n + 1 : ℕ) : ℝ)) (by positivity)
      exact h.congr (by
        filter_upwards with x
        exact Real.rpow_natCast |x| (n + 1))
  refine Integrable.mono' hg_int ?_ ?_
  · -- Measurability
    apply Continuous.aestronglyMeasurable
    exact continuous_id.mul (differentiable_aeval_hermite n).continuous
  · -- Pointwise bound
    filter_upwards with x
    rw [Real.norm_eq_abs]
    calc |x * aeval x (hermite n)|
        = |x| * |aeval x (hermite n)| := abs_mul x _
      _ ≤ |x| * (C * (1 + |x| ^ n)) := by
          apply mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
      _ = C * (|x| + |x| * |x| ^ n) := by ring
      _ = C * (|x| + |x| ^ (n + 1)) := by rw [← pow_succ']

/-- `c h_n(x)` is integrable against the standard Gaussian measure. -/
lemma const_mul_hermite_integrable_gaussianReal (c : ℝ) (n : ℕ) :
    Integrable (fun x => c * aeval x (hermite n)) (gaussianReal 0 1) :=
  (hermite_integrable_gaussianReal n).const_mul c

/-- `x h_m(x) h_n(x)` is integrable against the standard Gaussian measure. -/
lemma x_mul_hermite_mul_hermite_integrable_gaussianReal (m n : ℕ) :
    Integrable (fun x => x * (aeval x (hermite m) * aeval x (hermite n))) (gaussianReal 0 1) := by
  -- Bound: |x * h_m * h_n| ≤ C * (|x| + |x|^{m+n+1}) which is integrable
  obtain ⟨Cm, hCm_pos, hCm⟩ := Gaussian.Hermite.hermite_polynomial_bound m
  obtain ⟨Cn, hCn_pos, hCn⟩ := Gaussian.Hermite.hermite_polynomial_bound n
  have h_bound : ∀ x : ℝ, |x * (aeval x (hermite m) * aeval x (hermite n))| ≤
      4 * Cm * Cn * (|x| + |x| ^ (m + n + 1)) := by
    intro x
    calc |x * (aeval x (hermite m) * aeval x (hermite n))|
        = |x| * |aeval x (hermite m) * aeval x (hermite n)| := abs_mul _ _
      _ = |x| * (|aeval x (hermite m)| * |aeval x (hermite n)|) := by rw [abs_mul]
      _ ≤ |x| * ((Cm * (1 + |x| ^ m)) * (Cn * (1 + |x| ^ n))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul (hCm x) (hCn x) (abs_nonneg _) (by positivity)
      _ = |x| * Cm * Cn * ((1 + |x| ^ m) * (1 + |x| ^ n)) := by ring
      _ ≤ |x| * Cm * Cn * (4 * (1 + |x| ^ (m + n))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          -- The bound from `hermite_mul_integrable_gaussianReal`
          have h1 : |x| ^ m ≤ 1 + |x| ^ (m + n) := by
            rcases le_or_gt |x| 1 with hle | hgt
            · calc |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
                _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
            · calc |x| ^ m ≤ |x| ^ (m + n) := pow_le_pow_right₀ hgt.le (Nat.le_add_right m n)
                _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_left (by linarith)
          have h2 : |x| ^ n ≤ 1 + |x| ^ (m + n) := by
            rcases le_or_gt |x| 1 with hle | hgt
            · calc |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
                _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
            · calc |x| ^ n ≤ |x| ^ (m + n) := pow_le_pow_right₀ hgt.le (Nat.le_add_left n m)
                _ ≤ 1 + |x| ^ (m + n) := le_add_of_nonneg_left (by linarith)
          have hmn_nonneg : 0 ≤ |x| ^ (m + n) := pow_nonneg (abs_nonneg _) _
          calc (1 + |x| ^ m) * (1 + |x| ^ n)
              = 1 + |x| ^ m + |x| ^ n + |x| ^ m * |x| ^ n := by ring
            _ = 1 + |x| ^ m + |x| ^ n + |x| ^ (m + n) := by rw [← pow_add]
            _ ≤ (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) +
                  |x| ^ (m + n) := by linarith [h1, h2]
            _ ≤ (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) + (1 + |x| ^ (m + n)) +
                  (1 + |x| ^ (m + n)) := by linarith
            _ = 4 * (1 + |x| ^ (m + n)) := by ring
      _ = 4 * Cm * Cn * (|x| * (1 + |x| ^ (m + n))) := by ring
      _ = 4 * Cm * Cn * (|x| + |x| * |x| ^ (m + n)) := by ring
      _ = 4 * Cm * Cn * (|x| + |x| ^ (m + n + 1)) := by rw [← pow_succ']
  have hg_int : Integrable (fun x => 4 * Cm * Cn * (|x| + |x| ^ (m + n + 1))) (gaussianReal 0 1) := by
    apply Integrable.const_mul
    apply Integrable.add (f := fun x : ℝ => |x|) (g := fun x => |x| ^ (m + n + 1))
    · have h := integrable_abs_rpow_gaussianReal (m := 1) (by norm_num : (0 : ℝ) ≤ 1)
      exact h.congr (by
        filter_upwards with x
        simp only [Real.rpow_one])
    · have h := integrable_abs_rpow_gaussianReal (m := ((m + n + 1 : ℕ) : ℝ)) (by positivity)
      exact h.congr (by
        filter_upwards with x
        exact Real.rpow_natCast |x| (m + n + 1))
  refine Integrable.mono' hg_int ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact continuous_id.mul ((differentiable_aeval_hermite m).continuous.mul
        (differentiable_aeval_hermite n).continuous)
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact h_bound x

/-- `c h_m(x) h_n(x)` is integrable against the standard Gaussian measure. -/
lemma const_mul_hermite_mul_hermite_integrable_gaussianReal (c : ℝ) (m n : ℕ) :
    Integrable (fun x => c * (aeval x (hermite m) * aeval x (hermite n))) (gaussianReal 0 1) :=
  (hermite_mul_integrable_gaussianReal m n).const_mul c
end Gaussian
