import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Algebra.Order.Chebyshev
import Gaussian.IBP.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Integrability.QuarterExp
import Gaussian.Integrability.Basic
import Gaussian.Linear.Resample
import Gaussian.Calculus.Arithmetic
import ForMathlib.Analysis.FunctionUpdateNorm
import Gaussian.IBP.PolyGrowth.Helpers
import Gaussian.IBP.PolyGrowth.IntegrabilityHelpers
import Gaussian.IBP.PolyGrowth.BoundHelpers
import Gaussian.IBP.PolyGrowth.OneDim

/-!
# Multivariate Gaussian integration by parts under polynomial growth

`gaussianIBP_poly` proves the Gaussian integration-by-parts (IBP) identity
`E[z_i · g(z)] = E[∂_i g(z)]` for the standard Gaussian on `Fin n → ℝ`, when `g` and `fderiv ℝ g`
grow at most like `C (1 + ‖z‖^m)` for some real `m ≥ 0`.
-/

open Finset

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- Multivariate Gaussian IBP with polynomial growth: `E[z_i · g(z)] = E[∂_i g(z)]` for
`z ~ γⁿ`, where `∂_i g = gradient' g · i`, assuming `g` and `fderiv ℝ g` are bounded by
`C (1 + ‖z‖^m)` for some `C > 0` and `m ≥ 0`.

This generalizes `gaussianIBP` from quadratic growth to polynomial growth of any degree.
For `m ≤ 2` it reduces to `gaussianIBP`; for `m > 2` it resamples coordinate `i` and applies
`gaussianIBP_1d_poly` to the one-dimensional sections `t ↦ g (update z i t)`. -/
lemma gaussianIBP_poly {n : ℕ} (g : (Fin n → ℝ) → ℝ) (i : Fin n) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m)) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, z i * g z ∂γn = ∫ z, gradient' g z i ∂γn := by
  intro γn
  -- The proof follows `gaussianIBP`, with `gaussianIBP_1d_poly` for the sections.
  -- Polynomial growth implies the exp(z²/4) growth condition since exp(z²/4) ≥ 1.

  obtain ⟨C₀, m₀, hC₀_pos, hm₀_nn, hC₀⟩ := hg_growth
  obtain ⟨C₁, m₁, hC₁_pos, hm₁_nn, hC₁⟩ := hg_grad_growth

  let m := max m₀ m₁
  have hm_nn : 0 ≤ m := le_max_of_le_left hm₀_nn
  have hm₀_le : m₀ ≤ m := le_max_left _ _
  have hm₁_le : m₁ ≤ m := le_max_right _ _

  -- Polynomial growth with larger m still holds (with factor of 2 in constant)
  -- 1 + ‖z‖^m₀ ≤ 2 * (1 + ‖z‖^m) for all z, because:
  -- - When ‖z‖ ≤ 1: ‖z‖^m₀ ≤ 1, so 1 + ‖z‖^m₀ ≤ 2 ≤ 2*(1 + ‖z‖^m)
  -- - When ‖z‖ ≥ 1: ‖z‖^m₀ ≤ ‖z‖^m, so 1 + ‖z‖^m₀ ≤ 1 + ‖z‖^m ≤ 2*(1 + ‖z‖^m)
  have h_degree_bound : ∀ z : Fin n → ℝ, ∀ m' : ℝ, m' ≤ m → 0 ≤ m' →
      (1 + ‖z‖^m') ≤ 2 * (1 + ‖z‖^m) := fun z m' hm'_le hm'_nn => by
    by_cases hz : ‖z‖ ≤ 1
    · have h1 : ‖z‖^m' ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz hm'_nn
      have h2 : 0 ≤ ‖z‖^m := rpow_norm_nonneg z m
      exact one_add_rpow_le_two_one_add h1 h2
    · push Not at hz
      have h1 : ‖z‖^m' ≤ ‖z‖^m := Real.rpow_le_rpow_of_exponent_le hz.le hm'_le
      have h2 : 0 ≤ ‖z‖^m := rpow_norm_nonneg z m
      exact one_add_le_two_one_add_of_le h1 h2

  have hg_growth' : ∀ z, ‖g z‖ ≤ 2 * (C₀ + C₁) * (1 + ‖z‖^m) := fun z =>
    bound_upgrade_to_sum hC₀_pos hC₁_pos (hC₀ z)
      (h_degree_bound z m₀ hm₀_le hm₀_nn) (one_add_nonneg (rpow_norm_nonneg z m))

  have hg_grad_growth' : ∀ z, ‖fderiv ℝ g z‖ ≤ 2 * (C₀ + C₁) * (1 + ‖z‖^m) := fun z =>
    bound_upgrade_to_sum' hC₀_pos hC₁_pos (hC₁ z)
      (h_degree_bound z m₁ hm₁_le hm₁_nn) (one_add_nonneg (rpow_norm_nonneg z m))

  let C := 2 * (C₀ + C₁)
  have hC_pos : 0 < C := two_sum_pos hC₀_pos hC₁_pos

  -- The sections `g_z(t) = g(update z i t)` satisfy the growth condition of `gaussianIBP_1d_poly`:
  -- `1 + ‖update z i t‖^m ≤ C_z * (1 + |t|^m)` with `C_z` depending only on `‖z‖`, and
  -- `exp(t²/4) ≥ 1`.

  -- Case split: for m ≤ 2 the quadratic-growth `gaussianIBP` applies directly; for m > 2 the
  -- resampling argument of `gaussianIBP` is repeated with `gaussianIBP_1d_poly` for sections.

  by_cases hm_le_2 : m ≤ 2
  · -- Case m ≤ 2
    have hC_nn : 0 ≤ C := nonneg_of_pos hC_pos
    have hg_growth_quad : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
      use C + C  -- a larger constant works
      intro z
      have h := hg_growth' z
      by_cases hz : ‖z‖ ≤ 1
      · -- For ‖z‖ ≤ 1: ‖z‖^m ≤ 1 and ‖z‖^2 ≤ 1
        have hzm : ‖z‖^m ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz hm_nn
        have hz2 : ‖z‖^2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg z)).mpr hz
        calc ‖g z‖ ≤ C * (1 + ‖z‖^m) := h
          _ ≤ C * 2 := C_one_add_le_C_two hC_pos hzm
          _ ≤ (C + C) * (1 + ‖z‖^2) := C_two_le_doubleC_one_add_sq hC_nn hz2
      · -- For ‖z‖ > 1: ‖z‖^m ≤ ‖z‖^2 (since m ≤ 2 and base > 1)
        push Not at hz
        have hm2 : ‖z‖^m ≤ ‖z‖^2 := by
          have h := Real.rpow_le_rpow_of_exponent_le hz.le hm_le_2
          rwa [Real.rpow_two] at h
        calc ‖g z‖ ≤ C * (1 + ‖z‖^m) := h
          _ ≤ C * (1 + ‖z‖^2) := C_one_add_le_C_one_add hC_pos hm2
          _ ≤ (C + C) * (1 + ‖z‖^2) := C_one_add_le_doubleC_one_add hC_nn (sq_nonneg _)
    have hg_grad_growth_quad : ∃ C : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
      use C + C
      intro z
      have h := hg_grad_growth' z
      by_cases hz : ‖z‖ ≤ 1
      · have hzm : ‖z‖^m ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz hm_nn
        have hz2 : ‖z‖^2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg z)).mpr hz
        calc ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m) := h
          _ ≤ C * 2 := C_one_add_le_C_two hC_pos hzm
          _ ≤ (C + C) * (1 + ‖z‖^2) := C_two_le_doubleC_one_add_sq hC_nn hz2
      · push Not at hz
        have hm2 : ‖z‖^m ≤ ‖z‖^2 := by
          have h := Real.rpow_le_rpow_of_exponent_le hz.le hm_le_2
          rwa [Real.rpow_two] at h
        calc ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m) := h
          _ ≤ C * (1 + ‖z‖^2) := C_one_add_le_C_one_add hC_pos hm2
          _ ≤ (C + C) * (1 + ‖z‖^2) := C_one_add_le_doubleC_one_add hC_nn (sq_nonneg _)
    exact gaussianIBP g i hg hg_growth_quad hg_grad_growth_quad
  · -- Case m > 2
    push Not at hm_le_2

    have h_resample : ∀ f : (Fin n → ℝ) → ℝ,
        Measurable f →
        Integrable f γn →
        (∀ z, Integrable (fun t => f (Function.update z i t))
          (ProbabilityTheory.gaussianReal 0 1)) →
        ∫ z, f z ∂γn = ∫ z, ∫ t, f (Function.update z i t)
          ∂(ProbabilityTheory.gaussianReal 0 1) ∂γn := fun f' hf_meas hf_int_full hf_int =>
      integral_gaussianPi_resample i f' hf_meas hf_int_full hf_int

    have h_update_norm : ∀ z : Fin n → ℝ, ∀ t : ℝ, ‖Function.update z i t‖^2 ≤ ‖z‖^2 + t^2 :=
      fun z t => norm_sq_update_le z i t

    have h_update_rpow : ∀ (z : Fin n → ℝ) (t : ℝ), ‖Function.update z i t‖^m ≤ 2^m * (‖z‖^m + |t|^m) :=
      fun z t => norm_rpow_update_le z i t m hm_nn

    have h_mp_i : MeasurePreserving (Function.eval i) γn (ProbabilityTheory.gaussianReal 0 1) :=
      MeasureTheory.measurePreserving_eval (μ := fun _ => ProbabilityTheory.gaussianReal 0 1) i

    -- LHS Fubini: ∫ z, z i * g z ∂γn = ∫ z, ∫ t, t * g(update z i t) dγ¹ dγn
    have h_lhs_fubini : ∫ z, z i * g z ∂γn =
        ∫ z, ∫ t, t * g (Function.update z i t) ∂(ProbabilityTheory.gaussianReal 0 1) ∂γn := by
      rw [h_resample (fun z => z i * g z)]
      · congr 1; ext z; congr 1; ext t; simp only [Function.update_self]
      · apply Measurable.mul; exact measurable_pi_apply i; exact hg.continuous.measurable
      · -- integrability of `z ↦ z i * g z`
        have hC_nonneg : 0 ≤ C := nonneg_of_pos hC_pos
        have h_meas : AEStronglyMeasurable (fun z => z i * g z) γn :=
          (measurable_pi_apply i).aestronglyMeasurable.mul hg.continuous.measurable.aestronglyMeasurable
        -- Dominate by polynomials in the coordinates: ‖z‖^m ≤ n + ∑_j |z j|^k for an integer
        -- exponent k, and each |z j|^k is integrable for the product Gaussian.
        have hn_pos : 0 < n := Fin.pos i
        have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
        have h_coord_pow_int : ∀ j : Fin n, ∀ k : ℕ, Integrable (fun z : Fin n → ℝ => |z j|^k) γn :=
          fun j k => integrable_coord_abs_pow_gaussianPi j k
        let k : ℕ := Nat.ceil m + 1
        have hk_pos : 0 < k := Nat.succ_pos _
        have hk_ge_m : (k : ℝ) > m := ceil_add_one_gt' m
        -- Dominating function: C * (1 + n) * (1 + ∑_j |z j|^k) * (1 + ∑_j |z j|^k)
        -- This bounds |z i| * (1 + ‖z‖^m) since |z i| ≤ 1 + |z i|^k and ‖z‖^m ≤ n + ∑|z j|^k
        have h_dom_int : Integrable (fun z : Fin n → ℝ => C * (1 + n : ℝ) * (1 + ∑ j, |z j|^k)^2) γn := by
          refine Integrable.const_mul
            (f := fun z : Fin n → ℝ => (1 + ∑ j, |z j|^k)^2) ?_ (C * (1 + n))
          have h1 : Integrable (fun z => (1 + ∑ j : Fin n, |z j|^k)^2) γn := by
            -- Use bound: (1 + S)^2 ≤ 2(1 + S^2) and S^2 ≤ n * ∑ a_j^2 (Cauchy-Schwarz)
            -- So (1 + ∑|z j|^k)^2 ≤ 2(1 + n * ∑|z j|^{2k}) ≤ 2n * (1 + ∑|z j|^{2k}) for n ≥ 1
            have hbound : ∀ z : Fin n → ℝ, (1 + ∑ j : Fin n, |z j|^k)^2 ≤
                (2 * n : ℝ) * (1 + ∑ j : Fin n, |z j|^(2*k)) := fun z =>
              sq_one_add_sum_abs_pow_le hn_pos z k
            have hint2k : Integrable (fun z => (2 * n : ℝ) * (1 + ∑ j : Fin n, |z j|^(2*k))) γn := by
              refine Integrable.const_mul
                (f := fun z : Fin n → ℝ => 1 + ∑ j, |z j|^(2*k)) ?_ (2 * n)
              refine Integrable.add
                (g := fun z : Fin n → ℝ => ∑ j, |z j|^(2*k)) (integrable_const 1) ?_
              exact integrable_finsetSum _ (fun j _ => h_coord_pow_int j (2*k))
            apply Integrable.mono' hint2k
            · have hmeas_sum : Measurable (fun z : Fin n → ℝ => ∑ j : Fin n, |z j|^k) :=
                Finset.measurable_sum _ (fun j _ =>
                  ((measurable_pi_apply j).norm).pow_const k)
              exact (measurable_const.add hmeas_sum).pow_const 2 |>.aestronglyMeasurable
            · filter_upwards with z
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact hbound z
          exact h1
        apply Integrable.mono' h_dom_int h_meas
        filter_upwards with z
        have h_gz : |g z| ≤ C * (1 + ‖z‖^m) := by
          calc |g z| = ‖g z‖ := (Real.norm_eq_abs _).symm
            _ ≤ C * (1 + ‖z‖^m) := hg_growth' z
        -- ‖z‖^m ≤ 1 + ‖z‖^k ≤ 1 + ∑|z j|^k (via sup norm)
        have h_norm_final : ‖z‖^m ≤ 1 + ∑ j : Fin n, |z j|^k :=
          pi_norm_rpow_le_one_add_sum_abs_pow hn_pos hm_nn hk_ge_m.le z
        have hk_ge_1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero _)
        have h_zi_bound : |z i| ≤ 1 + |z i|^k := abs_le_one_add_abs_pow hk_ge_1 (z i)
        have h_zi_sum : |z i|^k ≤ ∑ j : Fin n, |z j|^k := by
          apply Finset.single_le_sum (f := fun j => |z j|^k)
          · intro j _; exact pow_nonneg (abs_nonneg _) k
          · exact Finset.mem_univ i
        have hsum_nn : 0 ≤ ∑ j : Fin n, |z j|^k := Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) k)
        have hn_pos' : 1 ≤ (n : ℝ) := by exact_mod_cast hn_pos
        calc ‖z i * g z‖ = |z i * g z| := Real.norm_eq_abs _
          _ = |z i| * |g z| := abs_mul _ _
          _ ≤ |z i| * (C * (1 + ‖z‖^m)) := mul_le_mul_of_nonneg_left h_gz (abs_nonneg _)
          _ ≤ |z i| * (C * (1 + (1 + ∑ j, |z j|^k))) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              apply mul_le_mul_of_nonneg_left _ hC_nonneg
              exact one_add_le_one_add_one_add h_norm_final
          _ = C * |z i| * (2 + ∑ j, |z j|^k) := by ring
          _ ≤ C * (1 + |z i|^k) * (2 + ∑ j, |z j|^k) := by
              apply mul_le_mul_of_nonneg_right _ (two_add_sum_nonneg hsum_nn)
              apply mul_le_mul_of_nonneg_left h_zi_bound hC_nonneg
          _ ≤ C * (1 + ∑ j, |z j|^k) * (2 + ∑ j, |z j|^k) := by
              apply mul_le_mul_of_nonneg_right _ (two_add_sum_nonneg hsum_nn)
              apply mul_le_mul_of_nonneg_left _ hC_nonneg
              exact one_add_le_one_add_of_le h_zi_sum
          _ ≤ C * (1 + ∑ j, |z j|^k) * ((1 + n) * (1 + ∑ j, |z j|^k)) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC_nonneg (one_add_nonneg hsum_nn))
              exact two_add_le_one_add_n_mul_one_add hn_pos _ hsum_nn
          _ = C * (1 + n) * (1 + ∑ j, |z j|^k)^2 := by ring
      · intro w
        -- Integrability of t ↦ t * g(update w i t)
        have h_eq : (fun t => (Function.update w i t) i * g (Function.update w i t)) =
                    (fun t => t * g (Function.update w i t)) := by
          ext t; simp only [Function.update_self]
        rw [h_eq]
        have h_meas : AEStronglyMeasurable (fun t => t * g (Function.update w i t))
            (ProbabilityTheory.gaussianReal 0 1) := by
          apply AEStronglyMeasurable.mul aestronglyMeasurable_id
          apply Continuous.aestronglyMeasurable
          exact hg.continuous.comp (continuous_const.update i continuous_id)
        -- Bound: |t * g(update w i t)| ≤ C * |t| * (1 + ‖update w i t‖^m)
        --        ≤ C * |t| * (1 + 2^m * (‖w‖^m + |t|^m))
        -- Use K = C * (1 + 2^m) * (1 + ‖w‖^m) as the dominating constant
        let K := C * (1 + (2 : ℝ)^m) * (1 + ‖w‖^m)
        have h2m_nn : 0 ≤ (2 : ℝ)^m := two_rpow_nonneg m
        have hw_rpow_nn : 0 ≤ ‖w‖^m := Real.rpow_nonneg (norm_nonneg _) m
        have hK_nn : 0 ≤ K := poly_K_nonneg (nonneg_of_pos hC_pos) hw_rpow_nn
        let k : ℕ := Nat.ceil m + 1
        have h_poly_int : Integrable (fun t => K * (|t| + |t|^k)) (ProbabilityTheory.gaussianReal 0 1) := by
          refine Integrable.const_mul (f := fun t : ℝ => |t| + |t|^k) ?_ K
          refine Integrable.add (g := fun t : ℝ => |t|^k) ?_ ?_
          · have h1 := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1
            exact Integrable.norm (h1.integrable le_rfl)
          · simpa only [Real.rpow_natCast] using
              integrable_abs_rpow_gaussianReal (m := k) (Nat.cast_nonneg k)
        apply Integrable.mono' h_poly_int h_meas
        filter_upwards with t
        have h_gz : |g (Function.update w i t)| ≤ C * (1 + ‖Function.update w i t‖^m) := by
          calc |g (Function.update w i t)| = ‖g (Function.update w i t)‖ := (Real.norm_eq_abs _).symm
            _ ≤ C * (1 + ‖Function.update w i t‖^m) := hg_growth' _
        have h_up_rpow := h_update_rpow w t
        have ht_rpow_nn : 0 ≤ |t|^m := Real.rpow_nonneg (abs_nonneg _) m
        have hk_ge_m : (k : ℝ) > m := by simp only [k, Nat.cast_add, Nat.cast_one]; exact ceil_add_one_gt m
        have hk_ge_1m : 1 + m ≤ (k : ℝ) := by simp only [k, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil m]
        have ht_pow_bound : |t| * |t|^m ≤ |t| + |t|^k := abs_mul_abs_rpow_le_abs_add_pow hm_nn hk_ge_1m
        have htk_nn : 0 ≤ |t|^k := pow_nonneg (abs_nonneg _) k
        have ht_nn : 0 ≤ |t| := abs_nonneg _
        have hC_nn : 0 ≤ C := nonneg_of_pos hC_pos
        have h_main := t_mul_g_update_bound hC_nn h2m_nn ht_nn hw_rpow_nn ht_rpow_nn htk_nn
            h_gz (h_update_rpow w t) ht_pow_bound
        calc ‖t * g (Function.update w i t)‖
            = |t| * |g (Function.update w i t)| := by simp [Real.norm_eq_abs]
          _ ≤ C * (1 + (2 : ℝ)^m) * (1 + ‖w‖^m) * (|t| + |t|^k) := h_main
          _ = K * (|t| + |t|^k) := by ring

    -- RHS Fubini: ∫ z, gradient' g z i ∂γn = ∫ z, ∫ t, gradient' g (update z i t) i dγ¹ dγn
    have h_rhs_fubini : ∫ z, gradient' g z i ∂γn =
        ∫ z, ∫ t, gradient' g (Function.update z i t) i ∂(ProbabilityTheory.gaussianReal 0 1) ∂γn := by
      have heq : (fun z => gradient' g z i) = (fun z => gradient' g (Function.update z i (z i)) i) := by
        ext z; congr 1; exact (Function.update_eq_self i z).symm
      rw [heq, h_resample (fun z => gradient' g (Function.update z i (z i)) i)]
      · congr 1; ext z; congr 1; ext t; congr 1
        simp only [Function.update_self, Function.update_idem]
      · have h_simp : (fun z => gradient' g (Function.update z i (z i)) i) = (fun z => gradient' g z i) := by
          ext z; congr 1; exact Function.update_eq_self i z
        rw [h_simp]
        have h_grad_eq : (fun z => gradient' g z i) = (fun z => fderiv ℝ g z (Pi.single i 1)) :=
          funext fun z => Gaussian.gradient'_apply_eq_fderiv_pi_single g z hg.differentiableAt i
        rw [h_grad_eq]; exact measurable_fderiv_apply_const ℝ g (Pi.single i 1)
      · -- Integrability of `z ↦ ∂ᵢ g(z)`
        have h_simp : (fun z => gradient' g (Function.update z i (z i)) i) = (fun z => gradient' g z i) := by
          ext z; congr 1; exact Function.update_eq_self i z
        rw [h_simp]
        have h_grad_eq : (fun z => gradient' g z i) = (fun z => fderiv ℝ g z (Pi.single i 1)) :=
          funext fun z => Gaussian.gradient'_apply_eq_fderiv_pi_single g z hg.differentiableAt i
        rw [h_grad_eq]
        have h_meas : AEStronglyMeasurable (fun z => fderiv ℝ g z (Pi.single i 1)) γn :=
          (measurable_fderiv_apply_const ℝ g (Pi.single i 1)).aestronglyMeasurable
        -- |fderiv ℝ g z (Pi.single i 1)| ≤ ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m)
        let k : ℕ := Nat.ceil m + 1
        have h_coord_pow_int : ∀ j : Fin n, Integrable (fun z : Fin n → ℝ => |z j|^k) γn :=
          fun j => integrable_coord_abs_pow_gaussianPi j k
        have h_dom_int : Integrable (fun z : Fin n → ℝ => C * ((n : ℝ) + 1) * (1 + ∑ j, |z j|^k)) γn := by
          refine Integrable.const_mul
            (f := fun z : Fin n → ℝ => 1 + ∑ j, |z j|^k) ?_ (C * ((n : ℝ) + 1))
          refine Integrable.add
            (g := fun z : Fin n → ℝ => ∑ j, |z j|^k) (integrable_const 1) ?_
          exact integrable_finsetSum _ (fun j _ => h_coord_pow_int j)
        apply Integrable.mono' h_dom_int h_meas
        filter_upwards with z
        have h_fderiv : |fderiv ℝ g z (Pi.single i 1)| ≤ ‖fderiv ℝ g z‖ := by
          have h1 : |fderiv ℝ g z (Pi.single i 1)| = ‖fderiv ℝ g z (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
          rw [h1]
          have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ g z) ((Pi.single i (1 : ℝ)) : Fin n → ℝ)
          calc ‖fderiv ℝ g z (Pi.single i 1)‖ ≤ ‖fderiv ℝ g z‖ * ‖(Pi.single i (1:ℝ) : Fin n → ℝ)‖ := h2
            _ = ‖fderiv ℝ g z‖ := by rw [pi_single_one_norm, mul_one]
        have h_fderiv_bound : ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m) := hg_grad_growth' z
        -- Same bound as for g: ‖fderiv g z‖ ≤ C * n * (1 + ∑_j |z j|^k)
        have hk_ge_m : (k : ℝ) > m := ceil_add_one_gt' m
        have h_norm_pow : ‖z‖^m ≤ n + ∑ j : Fin n, |z j|^k := by
          by_cases hn : n = 0
          · subst hn; exact i.elim0
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          have h1 : ‖z‖^m ≤ 1 + ∑ j : Fin n, |z j|^k :=
            pi_norm_rpow_le_one_add_sum_abs_pow (Nat.one_le_iff_ne_zero.mpr hn) hm_nn hk_ge_m.le z
          have hn_ge_1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          exact rpow_le_n_add_sum_of_le_one_add h1 hn_ge_1
        have hC_nn : 0 ≤ C := nonneg_of_pos hC_pos
        calc ‖fderiv ℝ g z (Pi.single i 1)‖ = |fderiv ℝ g z (Pi.single i 1)| := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ g z‖ := h_fderiv
          _ ≤ C * (1 + ‖z‖^m) := h_fderiv_bound
          _ ≤ C * (1 + n + ∑ j, |z j|^k) := by
              apply mul_le_mul_of_nonneg_left _ hC_nn
              have h := one_add_le_one_add_of_le h_norm_pow
              linarith
          _ ≤ C * ((n : ℝ) + 1) * (1 + ∑ j, |z j|^k) := by
              have hsum_nn : 0 ≤ ∑ j : Fin n, |z j|^k := Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) k)
              have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
              exact C_mul_one_n_sum_le hC_nn hn_nn hsum_nn
      · intro z
        have h_simp : (fun t => gradient' g (Function.update (Function.update z i t) i
              ((Function.update z i t) i)) i) = (fun t => gradient' g (Function.update z i t) i) := by
          ext t; simp only [Function.update_self, Function.update_idem]
        rw [h_simp]
        have h_meas : AEStronglyMeasurable
            (fun t => gradient' g (Function.update z i t) i) (ProbabilityTheory.gaussianReal 0 1) := by
          have h_chain : ∀ t, gradient' g (Function.update z i t) i =
              fderiv ℝ g (Function.update z i t) (Pi.single i 1) :=
            fun t => Gaussian.gradient'_apply_eq_fderiv_pi_single g _ hg.differentiableAt i
          simp only [h_chain]
          have h_fderiv_meas : Measurable (fun w => fderiv ℝ g w (Pi.single i 1)) :=
            measurable_fderiv_apply_const ℝ g (Pi.single i 1)
          have h_update_meas : Measurable (fun t : ℝ => Function.update z i t) :=
            measurable_update z (a := i)
          exact (h_fderiv_meas.comp h_update_meas).aestronglyMeasurable
        have h2m_nn : 0 ≤ (2 : ℝ)^m := two_rpow_nonneg m
        have hw_rpow_nn : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg _) m
        let K := C * 2 * (1 + (2 : ℝ)^m) * (1 + ‖z‖^m)
        have hC_nn : 0 ≤ C := nonneg_of_pos hC_pos
        have hK_nn : 0 ≤ K := K2_nonneg hC_nn hw_rpow_nn
        let k : ℕ := Nat.ceil m + 1
        have h_poly_int : Integrable (fun t => K * (1 + |t|^k)) (ProbabilityTheory.gaussianReal 0 1) := by
          refine Integrable.const_mul (f := fun t : ℝ => 1 + |t|^k) ?_ K
          refine Integrable.add (g := fun t : ℝ => |t|^k) (integrable_const 1) ?_
          simpa only [Real.rpow_natCast] using
            integrable_abs_rpow_gaussianReal (m := k) (Nat.cast_nonneg k)
        apply Integrable.mono' h_poly_int h_meas
        filter_upwards with t
        have h_chain : gradient' g (Function.update z i t) i =
            fderiv ℝ g (Function.update z i t) (Pi.single i 1) :=
          Gaussian.gradient'_apply_eq_fderiv_pi_single g _ hg.differentiableAt i
        have h_fderiv : |fderiv ℝ g (Function.update z i t) (Pi.single i 1)| ≤ ‖fderiv ℝ g (Function.update z i t)‖ := by
          have h1 : |fderiv ℝ g (Function.update z i t) (Pi.single i 1)| =
              ‖fderiv ℝ g (Function.update z i t) (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
          rw [h1]
          have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ g (Function.update z i t)) ((Pi.single i (1:ℝ)) : Fin n → ℝ)
          calc ‖fderiv ℝ g (Function.update z i t) (Pi.single i 1)‖
              ≤ ‖fderiv ℝ g (Function.update z i t)‖ * ‖(Pi.single i (1:ℝ) : Fin n → ℝ)‖ := h2
            _ = ‖fderiv ℝ g (Function.update z i t)‖ := by rw [pi_single_one_norm, mul_one]
        have h_fderiv_bound : ‖fderiv ℝ g (Function.update z i t)‖ ≤ C * (1 + ‖Function.update z i t‖^m) :=
          hg_grad_growth' _
        have h_up_rpow := h_update_rpow z t
        have h2m_nn : 0 ≤ (2 : ℝ)^m := two_rpow_nonneg m
        have hw_rpow_nn : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg _) m
        have ht_rpow_nn : 0 ≤ |t|^m := Real.rpow_nonneg (abs_nonneg _) m
        have hk_ge_m : (k : ℝ) > m := ceil_add_one_gt' m
        have h1 : |t|^m ≤ 1 + |t|^k := rpow_le_one_add_pow hm_nn hk_ge_m.le |t| (abs_nonneg _)
        have hC_nn : 0 ≤ C := nonneg_of_pos hC_pos
        calc ‖gradient' g (Function.update z i t) i‖
            = |gradient' g (Function.update z i t) i| := (Real.norm_eq_abs _).symm
          _ = |fderiv ℝ g (Function.update z i t) (Pi.single i 1)| := by rw [h_chain]
          _ ≤ ‖fderiv ℝ g (Function.update z i t)‖ := h_fderiv
          _ ≤ C * (1 + ‖Function.update z i t‖^m) := h_fderiv_bound
          _ ≤ C * (1 + (2 : ℝ)^m * (‖z‖^m + |t|^m)) := by
              apply mul_le_mul_of_nonneg_left _ hC_nn
              linarith [h_up_rpow]
          _ ≤ K * (1 + |t|^k) := by
              have htk_nn : 0 ≤ |t|^k := pow_nonneg (abs_nonneg _) k
              have h1plus2m : 1 ≤ 1 + (2 : ℝ)^m := one_le_one_add_two_rpow m
              have hstep1 : 1 + (2 : ℝ)^m * (‖z‖^m + |t|^m) ≤ (1 + (2 : ℝ)^m) * (1 + ‖z‖^m + |t|^m) :=
                step1_expansion h2m_nn hw_rpow_nn ht_rpow_nn
              have hstep2 : 1 + ‖z‖^m + |t|^m ≤ (1 + ‖z‖^m) * (1 + |t|^m) :=
                step2_expansion hw_rpow_nn ht_rpow_nn
              -- (1 + |t|^m) ≤ 2 * (1 + |t|^k) since |t|^m ≤ 1 + |t|^k
              have hstep3 : 1 + |t|^m ≤ 2 * (1 + |t|^k) := step3_one_add_am_le_two h1 htk_nn
              calc C * (1 + (2 : ℝ)^m * (‖z‖^m + |t|^m))
                  ≤ C * ((1 + (2 : ℝ)^m) * (1 + ‖z‖^m + |t|^m)) := by
                    apply mul_le_mul_of_nonneg_left hstep1 hC_nn
                _ ≤ C * ((1 + (2 : ℝ)^m) * ((1 + ‖z‖^m) * (1 + |t|^m))) := by
                    apply mul_le_mul_of_nonneg_left _ hC_nn
                    apply mul_le_mul_of_nonneg_left hstep2
                    exact one_add_two_rpow_nonneg m
                _ ≤ C * ((1 + (2 : ℝ)^m) * ((1 + ‖z‖^m) * (2 * (1 + |t|^k)))) := by
                    apply mul_le_mul_of_nonneg_left _ hC_nn
                    apply mul_le_mul_of_nonneg_left _ (one_add_two_rpow_nonneg m)
                    apply mul_le_mul_of_nonneg_left hstep3 (one_add_nonneg hw_rpow_nn)
                _ = C * 2 * (1 + (2 : ℝ)^m) * (1 + ‖z‖^m) * (1 + |t|^k) := by ring
                _ = K * (1 + |t|^k) := by ring

    rw [h_lhs_fubini, h_rhs_fubini]

    -- Apply gaussianIBP_1d_poly to each section
    have h_section_ibp : ∀ z, ∫ t, t * g (Function.update z i t) ∂(ProbabilityTheory.gaussianReal 0 1) =
        ∫ t, gradient' g (Function.update z i t) i ∂(ProbabilityTheory.gaussianReal 0 1) := by
      intro z
      let g_z : ℝ → ℝ := fun t => g (Function.update z i t)
      have hg_z_diff : Differentiable ℝ g_z := fun t =>
        DifferentiableAt.comp t hg.differentiableAt (hasDerivAt_update z i t).differentiableAt
      have hg_z_growth : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
          ∀ t, |g_z t| + |deriv g_z t| ≤ C' * (1 + |t|^m') * Real.exp (t^2 / 4) := by
        use 2 * C * 2^m * (1 + ‖z‖^m), m
        refine ⟨?_, hm_nn, ?_⟩
        · have h2m_pos : 0 < (2 : ℝ)^m := two_rpow_pos m
          have hz_nn : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg _) m
          have hC_pos' : 0 < C := two_sum_pos hC₀_pos hC₁_pos
          have h1plus : 0 < 1 + ‖z‖^m := one_add_rpow_pos hz_nn
          positivity
        · intro t
          have hC_nn : 0 ≤ C := nonneg_of_pos hC_pos
          have h_exp_ge_one : Real.exp (t^2 / 4) ≥ 1 := Real.one_le_exp (by positivity)
          have h_gz_bound : |g_z t| ≤ C * (1 + 2^m * (‖z‖^m + |t|^m)) := by
            have h1 := hg_growth' (Function.update z i t)
            have h2 := h_update_rpow z t
            calc |g_z t| = ‖g (Function.update z i t)‖ := Real.norm_eq_abs _
              _ ≤ C * (1 + ‖Function.update z i t‖^m) := h1
              _ ≤ C * (1 + 2^m * (‖z‖^m + |t|^m)) := by
                  apply mul_le_mul_of_nonneg_left _ hC_nn
                  exact nlinarith_up_rpow_bound h2
          have h_deriv_bound : |deriv g_z t| ≤ C * (1 + 2^m * (‖z‖^m + |t|^m)) := by
            have h_deriv_le : ‖deriv g_z t‖ ≤ ‖fderiv ℝ g (Function.update z i t)‖ := by
              have hf1 : DifferentiableAt ℝ g (Function.update z i t) := hg.differentiableAt
              have hf2 : DifferentiableAt ℝ (fun s => Function.update z i s) t :=
                (hasDerivAt_update z i t).differentiableAt
              have h_chain : fderiv ℝ (g ∘ (fun s => Function.update z i s)) t =
                  (fderiv ℝ g (Function.update z i t)).comp (fderiv ℝ (fun s => Function.update z i s) t) :=
                fderiv_comp t hf1 hf2
              have h_inner_fderiv : fderiv ℝ (fun s => Function.update z i s) t =
                  ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ)) := fderiv_update z t
              calc ‖deriv g_z t‖ = ‖fderiv ℝ g_z t 1‖ := by rw [fderiv_apply_one_eq_deriv]
                _ = ‖fderiv ℝ (g ∘ (fun s => Function.update z i s)) t 1‖ := rfl
                _ = ‖(fderiv ℝ g (Function.update z i t)).comp
                      (fderiv ℝ (fun s => Function.update z i s) t) 1‖ := by rw [h_chain]
                _ = ‖(fderiv ℝ g (Function.update z i t)).comp
                      (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) 1‖ := by
                    rw [h_inner_fderiv]
                _ = ‖fderiv ℝ g (Function.update z i t) (Pi.single i 1)‖ := by
                    simp only [ContinuousLinearMap.comp_apply, clm_pi_single_id_apply_one]
                _ ≤ ‖fderiv ℝ g (Function.update z i t)‖ * ‖(Pi.single i (1:ℝ) : Fin n → ℝ)‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ = ‖fderiv ℝ g (Function.update z i t)‖ := by rw [pi_single_one_norm, mul_one]
            have h1 := hg_grad_growth' (Function.update z i t)
            have h2 := h_update_rpow z t
            calc |deriv g_z t| = ‖deriv g_z t‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ g (Function.update z i t)‖ := h_deriv_le
              _ ≤ C * (1 + ‖Function.update z i t‖^m) := h1
              _ ≤ C * (1 + 2^m * (‖z‖^m + |t|^m)) := by
                  apply mul_le_mul_of_nonneg_left _ hC_nn
                  exact nlinarith_up_rpow_bound h2
          have h2m_nn : 0 ≤ (2 : ℝ)^m := two_rpow_nonneg m
          have hw_rpow_nn : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg _) m
          have ht_rpow_nn : 0 ≤ |t|^m := Real.rpow_nonneg (abs_nonneg _) m
          have h_sum : |g_z t| + |deriv g_z t| ≤ 2 * C * (1 + 2^m * (‖z‖^m + |t|^m)) := by
            linarith [h_gz_bound, h_deriv_bound]
          exact section_ibp_calc_chain hC_nn hm_nn hw_rpow_nn ht_rpow_nn h_sum h_exp_ge_one
      have h_ibp := gaussianIBP_1d_poly g_z hg_z_diff hg_z_growth
      have h_deriv_eq_grad : ∀ t, deriv g_z t = gradient' g (Function.update z i t) i := by
        intro t; unfold gradient'
        simp only [Function.update_idem, Function.update_self]
        rw [← fderiv_apply_one_eq_deriv]; rfl
      simp only [h_deriv_eq_grad] at h_ibp
      exact h_ibp

    congr 1; ext z; exact h_section_ibp z




end Gaussian
