import Mathlib.Algebra.Order.Star.Real
import Gaussian.Measure.Basic
import Gaussian.Integrability.Basic

/-!
# Product integrability on Gaussian product space

Integrability of `(x, z) ↦ ∏_i (1 + (|x_i| + |z_i|)^{k_i})` against `γ_n × γ_n`.
-/

namespace Gaussian
open ProbabilityTheory _root_.MeasureTheory

/-- **Product integrability on Gaussian product space**:
the function `(x, z) ↦ ∏_i (1 + (|x_i| + |z_i|)^{k_i})` is integrable on `γ_n × γ_n`.

The proof bounds each factor by `1 + (a+b)^k ≤ 4^k (1+a^k)(1+b^k)` and uses integrability of
products `f(x) g(z)` on the product measure. -/
lemma integrable_prod_sum_pow_gaussianPi_prod (k : Fin n → ℕ) :
    Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i, (1 + (|xz.1 i| + |xz.2 i|)^(k i))) ((_root_.gaussianPi n).prod (_root_.gaussianPi n)) := by
  -- `1 + (|x|+|z|)^k ≤ 4^k (1 + |x|^k) (1 + |z|^k)`
  have h_sep : ∀ i (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (1 + (a + b)^(k i)) ≤ 4^(k i) * (1 + a^(k i)) * (1 + b^(k i)) := by
    intro i a b ha hb
    have h1 : (a + b)^(k i) ≤ (2 * max a b)^(k i) := by
      gcongr
      calc a + b ≤ max a b + max a b := add_le_add (le_max_left a b) (le_max_right a b)
        _ = 2 * max a b := by ring
    have h2 : (2 * max a b)^(k i) = 2^(k i) * (max a b)^(k i) := mul_pow 2 (max a b) (k i)
    have h3 : (max a b)^(k i) ≤ a^(k i) + b^(k i) := by
      rcases le_or_gt a b with hab | hab
      · simp only [max_eq_right hab]
        linarith [pow_nonneg ha (k i)]
      · simp only [max_eq_left (le_of_lt hab)]
        linarith [pow_nonneg hb (k i)]
    calc 1 + (a + b)^(k i)
        ≤ 1 + 2^(k i) * (a^(k i) + b^(k i)) := by
          have h_2pos : (0 : ℝ) ≤ 2 := by norm_num
          have h_pow2_pos : 0 ≤ (2 : ℝ)^(k i) := pow_nonneg h_2pos (k i)
          have h_sum_pos : 0 ≤ a^(k i) + b^(k i) := by positivity
          calc 1 + (a + b)^(k i)
              ≤ 1 + (2 * max a b)^(k i) := by linarith
            _ = 1 + 2^(k i) * (max a b)^(k i) := by rw [h2]
            _ ≤ 1 + 2^(k i) * (a^(k i) + b^(k i)) := by nlinarith
      _ ≤ 2^(k i) + 2^(k i) * (a^(k i) + b^(k i)) := by
          have : (1 : ℝ) ≤ 2^(k i) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
          linarith
      _ = 2^(k i) * (1 + a^(k i) + b^(k i)) := by ring
      _ ≤ 2^(k i) * ((1 + a^(k i)) * (1 + b^(k i))) := by
          gcongr
          have : (1 + a^(k i)) * (1 + b^(k i)) = 1 + a^(k i) + b^(k i) + a^(k i) * b^(k i) := by ring
          linarith [mul_nonneg (pow_nonneg ha (k i)) (pow_nonneg hb (k i))]
      _ ≤ 4^(k i) * (1 + a^(k i)) * (1 + b^(k i)) := by
          have h4 : (2 : ℝ)^(k i) ≤ 4^(k i) := by
            have : (2 : ℝ) ≤ 4 := by norm_num
            exact pow_le_pow_left₀ (by norm_num) this (k i)
          have hprod_pos : 0 < (1 + a^(k i)) * (1 + b^(k i)) := by positivity
          calc 2^(k i) * ((1 + a^(k i)) * (1 + b^(k i)))
              ≤ 4^(k i) * ((1 + a^(k i)) * (1 + b^(k i))) := by nlinarith
            _ = 4^(k i) * (1 + a^(k i)) * (1 + b^(k i)) := by ring
  -- Product bound
  have h_prod_bound : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ),
      ∏ i, (1 + (|xz.1 i| + |xz.2 i|)^(k i)) ≤
      (∏ i, 4^(k i)) * (∏ i, (1 + |xz.1 i|^(k i))) * ∏ i, (1 + |xz.2 i|^(k i)) := by
    intro ⟨x, z⟩
    calc ∏ i, (1 + (|x i| + |z i|)^(k i))
        ≤ ∏ i, (4^(k i) * (1 + |x i|^(k i)) * (1 + |z i|^(k i))) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity)
            (fun i _ => h_sep i (|x i|) (|z i|) (abs_nonneg _) (abs_nonneg _))
      _ = (∏ i, 4^(k i)) * (∏ i, (1 + |x i|^(k i))) * ∏ i, (1 + |z i|^(k i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  -- Dominating function is integrable via product measure integrability
  let C := ∏ i : Fin n, (4 : ℝ)^(k i)
  have hC_pos : 0 < C := Finset.prod_pos (fun i _ => by positivity)
  -- Use product integrability: if f, g integrable, then (x,z) ↦ f(x)*g(z) is integrable on product
  have h1 : Integrable (fun x => ∏ i, (1 + |x i|^(k i))) (_root_.gaussianPi n) := by
    have := integrable_prod_one_add_pow k 1
    simp only [one_mul] at this
    convert this using 2
  have h2 : Integrable (fun z => ∏ i, (1 + |z i|^(k i))) (_root_.gaussianPi n) := h1
  have h_dom : Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
      C * (∏ i, (1 + |xz.1 i|^(k i))) * ∏ i, (1 + |xz.2 i|^(k i)))
      ((_root_.gaussianPi n).prod (_root_.gaussianPi n)) := by
    rw [show (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
        C * (∏ i, (1 + |xz.1 i|^(k i))) * ∏ i, (1 + |xz.2 i|^(k i))) =
        (fun xz => C * ((fun x => ∏ i, (1 + |x i|^(k i))) xz.1 *
                        (fun z => ∏ i, (1 + |z i|^(k i))) xz.2)) by ext ⟨x, z⟩; ring]
    apply Integrable.const_mul
    exact Integrable.mul_prod h1 h2
  apply h_dom.mono'
  · -- measurability
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod _ (fun i _ => ?_)
    exact ((((measurable_pi_apply i).comp measurable_fst).norm.add
            ((measurable_pi_apply i).comp measurable_snd).norm).pow_const (k i)).const_add 1
  · -- pointwise bound
    filter_upwards with xz
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => by positivity))]
    exact h_prod_bound xz
end Gaussian
