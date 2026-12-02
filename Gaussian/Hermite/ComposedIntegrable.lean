import Gaussian.Hermite.Derivative
import Gaussian.Hermite.PolynomialBound

namespace Gaussian
open ProbabilityTheory MeasureTheory Polynomial Gaussian.Hermite
/-! # Integrability for composed Hermite functions

The Hermite polynomial `h_n(a + b z)`, and its products with `z`, with `a + b z` and with a
constant, are integrable against the standard Gaussian. These facts are used in the proof that
the Hermite polynomials are eigenfunctions of the Ornstein–Uhlenbeck noise operator. -/

/-- The composed Hermite polynomial `h_n(a + b z)` is integrable against the standard Gaussian.

Since `|a + b z| ≤ M (1 + |z|)`, the polynomial growth bound for `h_n` gives polynomial growth
in `z`, and polynomials are Gaussian-integrable. -/
lemma hermite_composed_integrable_gaussianReal (n : ℕ) (a b : ℝ) :
    Integrable (fun z => aeval (a + b * z) (hermite n)) (gaussianReal 0 1) := by
  obtain ⟨C, hC_pos, hC⟩ := Gaussian.Hermite.hermite_polynomial_bound n
  -- `|a + b z| ≤ M (1 + |z|)` with `M = max (|a| + 1) (|b| + 1)`
  set M := max (|a| + 1) (|b| + 1) with hM_def
  have hM_pos : 0 < M := lt_max_of_lt_left (by linarith [abs_nonneg a])
  -- Bound: |h_n(a + b*z)| ≤ C * (1 + M^n * (1 + |z|)^n)
  have h_bound : ∀ z : ℝ, |aeval (a + b * z) (hermite n)| ≤ C * (1 + M^n * (1 + |z|)^n) := by
    intro z
    have h1 : |a + b * z| ≤ |a| + |b| * |z| := by
      calc |a + b * z| ≤ |a| + |b * z| := abs_add_le _ _
        _ = |a| + |b| * |z| := by rw [abs_mul]
    have h2 : |a| + |b| * |z| ≤ M * (1 + |z|) := by
      have ha : |a| ≤ M := le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_left _ _)
      have hb : |b| ≤ M := le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _)
      calc |a| + |b| * |z| ≤ M + M * |z| := by linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg z)]
        _ = M * (1 + |z|) := by ring
    calc |aeval (a + b * z) (hermite n)|
        ≤ C * (1 + |a + b * z| ^ n) := hC (a + b * z)
      _ ≤ C * (1 + (|a| + |b| * |z|) ^ n) := by gcongr
      _ ≤ C * (1 + (M * (1 + |z|)) ^ n) := by gcongr
      _ = C * (1 + M^n * (1 + |z|)^n) := by rw [mul_pow]
  -- (1 + |z|)^n is bounded by 2^n * (1 + |z|^n) for the integrability argument
  have h_bound2 : ∀ z : ℝ, |aeval (a + b * z) (hermite n)| ≤ C * (1 + M^n * 2^n * (1 + |z|^n)) := by
    intro z
    have h : (1 + |z|)^n ≤ 2^n * (1 + |z|^n) := by
      have := add_pow_le (a := (1 : ℝ)) (b := |z|) (by norm_num) (abs_nonneg _) n
      calc (1 + |z|)^n ≤ 2^(n-1) * (1^n + |z|^n) := this
        _ = 2^(n-1) * (1 + |z|^n) := by simp
        _ ≤ 2^n * (1 + |z|^n) := by
            gcongr
            · norm_num
            · exact Nat.sub_le n 1
    calc |aeval (a + b * z) (hermite n)|
        ≤ C * (1 + M^n * (1 + |z|)^n) := h_bound z
      _ ≤ C * (1 + M^n * (2^n * (1 + |z|^n))) := by gcongr
      _ = C * (1 + M^n * 2^n * (1 + |z|^n)) := by ring
  set K := C * (1 + M^n * 2^n) with hK_def
  have hK_pos : 0 < K := by positivity
  have h_bound3 : ∀ z : ℝ, |aeval (a + b * z) (hermite n)| ≤ K * (1 + |z|^n) := by
    intro z
    calc |aeval (a + b * z) (hermite n)|
        ≤ C * (1 + M^n * 2^n * (1 + |z|^n)) := h_bound2 z
      _ = C * (1 + M^n * 2^n + M^n * 2^n * |z|^n) := by ring
      _ ≤ C * (1 + M^n * 2^n) * (1 + |z|^n) := by
          have h1 : 0 ≤ M^n * 2^n := by positivity
          have h2 : 0 ≤ |z|^n := pow_nonneg (abs_nonneg _) _
          nlinarith [h1, h2]
      _ = K * (1 + |z|^n) := by rw [hK_def]
  have hg_int : Integrable (fun z => K * (1 + |z| ^ n)) (gaussianReal 0 1) := by
    apply Integrable.const_mul
    apply Integrable.add (integrable_const (1 : ℝ))
    have h := integrable_abs_rpow_gaussianReal (m := n) (by positivity : (0 : ℝ) ≤ n)
    exact h.congr (by
      filter_upwards with z
      exact Real.rpow_natCast |z| n)
  refine Integrable.mono' hg_int ?_ ?_
  · exact ((differentiable_aeval_hermite n).comp (differentiable_const a |>.add
      (differentiable_const b |>.mul differentiable_id))).continuous.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs]
    exact h_bound3 z

/-- `z · h_n(a + b z)` is integrable against the standard Gaussian. -/
lemma z_mul_hermite_composed_integrable_gaussianReal (n : ℕ) (a b : ℝ) :
    Integrable (fun z => z * aeval (a + b * z) (hermite n)) (gaussianReal 0 1) := by
  -- `|z · h_n(a + b z)| ≤ |z| · K (1 + |z|^n) = K (|z| + |z|^(n+1))`
  obtain ⟨C, hC_pos, hC⟩ := Gaussian.Hermite.hermite_polynomial_bound n
  set M := max (|a| + 1) (|b| + 1) with hM_def
  have hM_pos : 0 < M := lt_max_of_lt_left (by linarith [abs_nonneg a])
  set K := C * (1 + M^n * 2^n) with hK_def
  have hK_pos : 0 < K := by positivity
  -- The growth bound from `hermite_composed_integrable_gaussianReal`
  have h_hermite_bound : ∀ z : ℝ, |aeval (a + b * z) (hermite n)| ≤ K * (1 + |z|^n) := by
    intro z
    have h1 : |a + b * z| ≤ |a| + |b| * |z| := by
      calc |a + b * z| ≤ |a| + |b * z| := abs_add_le _ _
        _ = |a| + |b| * |z| := by rw [abs_mul]
    have h2 : |a| + |b| * |z| ≤ M * (1 + |z|) := by
      have ha : |a| ≤ M := le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_left _ _)
      have hb : |b| ≤ M := le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _)
      calc |a| + |b| * |z| ≤ M + M * |z| := by linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg z)]
        _ = M * (1 + |z|) := by ring
    have h3 : (1 + |z|)^n ≤ 2^n * (1 + |z|^n) := by
      have := add_pow_le (a := (1 : ℝ)) (b := |z|) (by norm_num) (abs_nonneg _) n
      calc (1 + |z|)^n ≤ 2^(n-1) * (1^n + |z|^n) := this
        _ = 2^(n-1) * (1 + |z|^n) := by simp
        _ ≤ 2^n * (1 + |z|^n) := by gcongr <;> [norm_num; exact Nat.sub_le n 1]
    calc |aeval (a + b * z) (hermite n)|
        ≤ C * (1 + |a + b * z| ^ n) := hC (a + b * z)
      _ ≤ C * (1 + (M * (1 + |z|)) ^ n) := by
          gcongr
          exact le_trans h1 h2
      _ = C * (1 + M^n * (1 + |z|)^n) := by rw [mul_pow]
      _ ≤ C * (1 + M^n * (2^n * (1 + |z|^n))) := by gcongr
      _ = C * (1 + M^n * 2^n + M^n * 2^n * |z|^n) := by ring
      _ ≤ C * (1 + M^n * 2^n) * (1 + |z|^n) := by
          have hp1 : 0 ≤ M^n * 2^n := by positivity
          have hp2 : 0 ≤ |z|^n := pow_nonneg (abs_nonneg _) _
          nlinarith [hp1, hp2]
      _ = K * (1 + |z|^n) := by rw [hK_def]
  have h_bound : ∀ z : ℝ, |z * aeval (a + b * z) (hermite n)| ≤ K * (|z| + |z| ^ (n + 1)) := by
    intro z
    calc |z * aeval (a + b * z) (hermite n)|
        = |z| * |aeval (a + b * z) (hermite n)| := abs_mul z _
      _ ≤ |z| * (K * (1 + |z|^n)) := by gcongr; exact h_hermite_bound z
      _ = K * (|z| + |z| * |z|^n) := by ring
      _ = K * (|z| + |z|^(n+1)) := by rw [← pow_succ']
  have hg_int : Integrable (fun z => K * (|z| + |z| ^ (n + 1))) (gaussianReal 0 1) := by
    apply Integrable.const_mul
    apply Integrable.add (f := fun z : ℝ => |z|) (g := fun z => |z| ^ (n + 1))
    · have h := integrable_abs_rpow_gaussianReal (m := 1) (by norm_num : (0 : ℝ) ≤ 1)
      exact h.congr (by
        filter_upwards with z
        simp only [Real.rpow_one])
    · have h := integrable_abs_rpow_gaussianReal (m := ((n + 1 : ℕ) : ℝ)) (by positivity)
      exact h.congr (by
        filter_upwards with z
        exact Real.rpow_natCast |z| (n + 1))
  refine Integrable.mono' hg_int ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact continuous_id.mul ((differentiable_aeval_hermite n).comp (differentiable_const a |>.add
      (differentiable_const b |>.mul differentiable_id))).continuous
  · filter_upwards with z
    rw [Real.norm_eq_abs]
    exact h_bound z

/-- `(a + b z) · h_n(a + b z)` is integrable against the standard Gaussian. -/
lemma linear_mul_hermite_composed_integrable_gaussianReal (n : ℕ) (a b : ℝ) :
    Integrable (fun z => (a + b * z) * aeval (a + b * z) (hermite n)) (gaussianReal 0 1) := by
  -- Split as `a · h_n(a + b z) + b · (z · h_n(a + b z))`
  have h1 : Integrable (fun z => a * aeval (a + b * z) (hermite n)) (gaussianReal 0 1) :=
    (hermite_composed_integrable_gaussianReal n a b).const_mul a
  have h2 : Integrable (fun z => b * (z * aeval (a + b * z) (hermite n))) (gaussianReal 0 1) :=
    (z_mul_hermite_composed_integrable_gaussianReal n a b).const_mul b
  have heq : (fun z => (a + b * z) * aeval (a + b * z) (hermite n)) =
      (fun z => a * aeval (a + b * z) (hermite n) + b * (z * aeval (a + b * z) (hermite n))) := by
    funext z; ring
  rw [heq]
  exact h1.add h2

/-- `c · h_n(a + b z)` is integrable against the standard Gaussian. -/
lemma const_mul_hermite_composed_integrable_gaussianReal (c : ℝ) (n : ℕ) (a b : ℝ) :
    Integrable (fun z => c * aeval (a + b * z) (hermite n)) (gaussianReal 0 1) :=
  (hermite_composed_integrable_gaussianReal n a b).const_mul c
end Gaussian
