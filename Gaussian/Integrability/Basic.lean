import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Probability.Distributions.Gaussian.Real
import Gaussian.Calculus.Arithmetic
import Gaussian.Measure.Basic

/-!
# Basic Gaussian integrability

Integrability of moments `|x|^m`, of `e^|z|` (with `E[e^|Z|] ≤ 4`) and of `(1 + |x|)^k` against
the standard Gaussian on `ℝ`, and of coordinate-power sums and products
`∏ i, (1 + |ρ x_i|^{β_i})` against the product Gaussian on `Fin n → ℝ`.
-/

namespace Gaussian
open Real _root_.MeasureTheory ProbabilityTheory
/-- For the standard Gaussian on `ℝ`, the function `|x|^m` is integrable for every real `m ≥ 0`.

The proof bounds `|x|^m ≤ 1 + |x|^k` for the integer `k = max 2 ⌈m⌉₊` and uses the finite
moments `memLp_id_gaussianReal`. -/
lemma integrable_abs_rpow_gaussianReal {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun x : ℝ => |x|^m) (gaussianReal 0 1) := by
  by_cases hm0 : m = 0
  · simp only [hm0, rpow_zero]
    exact integrable_const 1
  · -- For m > 0, bound |x|^m ≤ 1 + |x|^k for some integer k ≥ 2
    have hm_pos : 0 < m := hm.lt_of_ne' hm0
    -- Use integer exponent k = max 2 ⌈m⌉₊ and appeal to MemLp id k
    let k : ℕ := max 2 ⌈m⌉₊
    have hk_ge2 : 2 ≤ k := le_max_left 2 _
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hk_ge2
    have hk_ne_zero : (k : ENNReal) ≠ 0 := by simp [Nat.pos_iff_ne_zero.mp hk_pos]
    have hk_ne_top : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top k
    -- Standard Gaussian has all finite integer moments
    have h_memLp_k := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) k
    -- Convert MemLp id k to Integrable |x|^k
    have h_int_k : Integrable (fun x : ℝ => |x|^(k : ℝ)) (ProbabilityTheory.gaussianReal 0 1) := by
      have h1 : MeasureTheory.MemLp (fun x : ℝ => ‖x‖^(k : ENNReal).toReal) 1 (ProbabilityTheory.gaussianReal 0 1) := by
        exact h_memLp_k.norm_rpow hk_ne_zero hk_ne_top
      rw [MeasureTheory.memLp_one_iff_integrable] at h1
      exact h1
    -- Bound |x|^m ≤ 1 + |x|^k
    have hm_le_k : m ≤ k := by
      calc m ≤ ⌈m⌉₊ := Nat.le_ceil m
        _ ≤ k := Nat.cast_le.mpr (le_max_right 2 _)
    have h_bound : ∀ x : ℝ, |x|^m ≤ 1 + |x|^(k : ℝ) := fun x => by
      by_cases hx : |x| ≤ 1
      · calc |x|^m ≤ 1 := rpow_le_one (abs_nonneg x) hx hm
          _ ≤ 1 + |x|^(k : ℝ) := le_add_of_nonneg_right (rpow_nonneg (abs_nonneg x) _)
      · push Not at hx
        calc |x|^m ≤ |x|^(k : ℝ) := rpow_le_rpow_of_exponent_le hx.le hm_le_k
          _ ≤ 1 + |x|^(k : ℝ) := le_add_of_nonneg_left (by norm_num)
    refine Integrable.mono' ((integrable_const 1).add h_int_k)
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg x) m)]
    exact h_bound x

/-- `∑ i, |y i|^m` is integrable for the standard Gaussian on `Fin n → ℝ`, for every `m ≥ 0`. -/
lemma integrable_sum_coord_rpow_gaussianPi {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : Fin n → ℝ => ∑ i : Fin n, |y i|^m)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  refine integrable_finsetSum Finset.univ (fun i _ => ?_)
  -- Each coordinate function y ↦ |y i|^m is integrable
  -- (`integrable_comp_eval`)
  have h_coord : Integrable (fun y : Fin n → ℝ => |y i|^m)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    have h_base := integrable_abs_rpow_gaussianReal hm
    have h_proj := MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      (i := i) (f := fun x => |x|^m) h_base
    convert h_proj using 1
  exact h_coord

/-- `e^|z|` is integrable against the standard Gaussian on `ℝ`. -/
lemma integrable_exp_abs_gaussianReal :
    Integrable (fun z => Real.exp |z|) (gaussianReal 0 1) := by
  have h1 : Integrable (fun z => Real.exp z) (gaussianReal 0 1) := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
    convert h using 1; simp [one_mul]
  have h2 : Integrable (fun z => Real.exp (-z)) (gaussianReal 0 1) := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
    convert h using 1; simp
  have hle : ∀ z, Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
    intro z
    rcases le_or_gt 0 z with hz | hz
    · simp only [abs_of_nonneg hz]
      have : Real.exp (-z) > 0 := Real.exp_pos _
      linarith
    · rw [abs_of_neg hz]
      have : Real.exp z > 0 := Real.exp_pos _
      linarith
  exact (h1.add h2).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z => by simp [hle z])

/-- `E[e^|Z|] ≤ 4` for a standard Gaussian `Z`: `e^|z| ≤ e^z + e^{-z}`, whose expectation is
`2√e < 4`. -/
lemma integral_exp_abs_gaussianReal_le : ∫ z, Real.exp |z| ∂(gaussianReal 0 1) ≤ 4 := by
  have h1 : Integrable (fun z => Real.exp z) (gaussianReal 0 1) := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
    convert h using 1; simp [one_mul]
  have h2 : Integrable (fun z => Real.exp (-z)) (gaussianReal 0 1) := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
    convert h using 1; simp
  have hle : ∀ z, Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
    intro z
    rcases le_or_gt 0 z with hz | hz
    · simp only [abs_of_nonneg hz]
      linarith [Real.exp_pos (-z)]
    · rw [abs_of_neg hz]
      linarith [Real.exp_pos z]
  calc ∫ z, Real.exp |z| ∂(gaussianReal 0 1)
      ≤ ∫ z, (Real.exp z + Real.exp (-z)) ∂(gaussianReal 0 1) := by
        apply integral_mono integrable_exp_abs_gaussianReal (h1.add h2) hle
    _ = ∫ z, Real.exp z ∂(gaussianReal 0 1) + ∫ z, Real.exp (-z) ∂(gaussianReal 0 1) :=
        integral_add h1 h2
    _ = Real.exp (1/2) + Real.exp (1/2) := by
        have hmgf := mgf_fun_id_gaussianReal (μ := 0) (v := 1)
        have he1 : ∫ z, Real.exp z ∂(gaussianReal 0 1) = Real.exp (1/2) := by
          have := congrFun hmgf 1
          simp only [mgf, one_mul] at this
          convert this using 1; norm_num
        have he2 : ∫ z, Real.exp (-z) ∂(gaussianReal 0 1) = Real.exp (1/2) := by
          have := congrFun hmgf (-1)
          simp only [mgf, neg_mul, one_mul] at this
          have harg : (0 * (-1 : ℝ) + (1 : ℝ) * (-1) ^ 2 / 2) = (1 / 2 : ℝ) := by ring
          simpa [harg] using this
        rw [he1, he2]
    _ = 2 * Real.exp (1/2) := by ring
    _ ≤ 2 * 2 := by gcongr; exact exp_half_lt_two.le
    _ = 4 := by ring

/-- `(1 + |x|)^k` is integrable against the standard Gaussian on `ℝ`. -/
lemma gaussianReal_integrable_pow_one_add_abs (k : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|)^k) (gaussianReal 0 1) := by
  -- (1 + |x|)^k ≤ 2^k * (1 + |x|^k) by binomial bound
  have h_bound : ∀ x : ℝ, (1 + |x|)^k ≤ 2^k * (1 + |x|^k) := by
    intro x
    have hx_nn : 0 ≤ |x| := abs_nonneg x
    have := add_pow_le (zero_le_one' ℝ) hx_nn k
    calc (1 + |x|)^k ≤ 2^(k-1) * (1^k + |x|^k) := this
      _ ≤ 2^k * (1 + |x|^k) := by
          simp only [one_pow]
          have h2k : (2 : ℝ)^(k-1) ≤ 2^k := by
            gcongr
            · norm_num
            · exact Nat.sub_le k 1
          have h1_add : (1 : ℝ) + |x|^k ≥ 0 := by positivity
          nlinarith
  -- Dominating function is integrable
  have h_dom : Integrable (fun x => 2^k * (1 + |x|^k)) (gaussianReal 0 1) := by
    refine Integrable.const_mul (f := fun x : ℝ => 1 + |x| ^ k) ?_ (2 ^ k)
    refine Integrable.add (g := fun x : ℝ => |x| ^ k) (integrable_const 1) ?_
    have h := integrable_abs_rpow_gaussianReal (m := k) (by positivity : (0 : ℝ) ≤ k)
    simpa only [Real.rpow_natCast] using h
  apply h_dom.mono'
  · measurability
  · exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [abs_nonneg x]) k)]
      exact h_bound x)

/-- The function `x ↦ ∏ i, (1 + |ρ x_i|^{β_i})` is integrable against the standard Gaussian on
`Fin n → ℝ`. -/
lemma integrable_prod_one_add_pow (β : Fin n → ℕ) (ρ : ℝ) :
    Integrable (fun x : Fin n → ℝ => ∏ i, (1 + |ρ * x i|^(β i))) (_root_.gaussianPi n) := by
  let M := max 1 |ρ|
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 |ρ|)
  have hM_ge1 : 1 ≤ M := le_max_left 1 |ρ|
  have h_factor_bound : ∀ i x, 1 + |ρ * x|^(β i) ≤ (2 * M^(β i)) * (1 + |x|)^(β i) := by
    intro i x
    have h1 := one_add_abs_pow_le (ρ * x) (β i)
    have h2 : 1 + |ρ * x| ≤ M * (1 + |x|) := by
      rw [abs_mul]
      have h_rho : |ρ| ≤ M := le_max_right 1 |ρ|
      have h_one : (1 : ℝ) ≤ M := le_max_left 1 |ρ|
      have hx_nn : 0 ≤ |x| := abs_nonneg x
      nlinarith
    calc 1 + |ρ * x|^(β i) ≤ 2 * (1 + |ρ * x|)^(β i) := h1
      _ ≤ 2 * (M * (1 + |x|))^(β i) := by
          have h3 : 1 + |ρ * x| ≥ 0 := by linarith [abs_nonneg (ρ * x)]
          have h4 : M * (1 + |x|) ≥ 0 := by positivity
          gcongr
      _ = 2 * M^(β i) * (1 + |x|)^(β i) := by rw [mul_pow]; ring
  have h_prod_bound : ∀ x : Fin n → ℝ, ∏ i, (1 + |ρ * x i|^(β i)) ≤
      (∏ i : Fin n, 2 * M^(β i)) * ∏ i, (1 + |x i|)^(β i) := by
    intro x
    calc ∏ i, (1 + |ρ * x i|^(β i))
        ≤ ∏ i, ((2 * M^(β i)) * (1 + |x i|)^(β i)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => h_factor_bound i (x i))
      _ = (∏ i, 2 * M^(β i)) * (∏ i, (1 + |x i|)^(β i)) := Finset.prod_mul_distrib
  let C := ∏ i : Fin n, 2 * M^(β i)
  have hC_pos : 0 < C := Finset.prod_pos (fun i _ => by positivity)
  have h_dom : Integrable (fun x => C * ∏ i, (1 + |x i|)^(β i)) (_root_.gaussianPi n) := by
    refine Integrable.const_mul (f := fun x : Fin n → ℝ => ∏ i, (1 + |x i|) ^ β i) ?_ C
    rw [_root_.gaussianPi]
    exact MeasureTheory.Integrable.fintype_prod
      (f := fun i x => (1 + |x|) ^ β i)
      (fun i => gaussianReal_integrable_pow_one_add_abs (β i))
  apply h_dom.mono'
  · -- measurability
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod _ (fun i _ => ?_)
    exact ((measurable_const.mul (measurable_pi_apply i)).norm.pow_const (β i)).const_add 1
  · exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => by positivity))]
      exact h_prod_bound x)
end Gaussian
