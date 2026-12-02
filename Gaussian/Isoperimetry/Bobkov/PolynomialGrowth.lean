import Gaussian.Isoperimetry.Bobkov.Weights
import Gaussian.BakryLedoux.Growth.Lift
import Gaussian.Isoperimetry.Euclidean.GradNorm
import Gaussian.Isoperimetry.PolynomialNorms
import Gaussian.BakryLedoux.Growth.EHessOU
import Gaussian.BakryLedoux.Growth.EThirdDerivOU
import Gaussian.BakryLedoux.Derivatives.IteratedThirdBound
open Finset

/-!
# Polynomial growth of the O-U generator and the Bobkov velocity

For `t > 0`, `u = P_t f` (the Ornstein–Uhlenbeck semigroup applied to a `C⁵` function `f` with
values in `[0, 1]` whose derivatives up to order four grow at most polynomially) and
`L = Δ - x·∇`, this file bounds by `C (1 + ‖x‖^m)`:

* `ouGeneratorEuc_polynomial_growth`: `|Lu(x)|`;
* `eGrad_ouGeneratorEuc_polynomial_growth`, `gradNorm_ouGeneratorEuc_polynomial_growth`: the
  partial derivatives of `Lu` and the Euclidean norm of its gradient;
* `bobkovVelocityWeight_polynomial_growth`: the Bobkov velocity times the weight
  `1 / √(I(u)² + |∇u|²)`, when `f` takes values in `[ε, 1 - ε]`.

These bounds give the integrability needed in the Bakry–Ledoux proof of Bobkov's inequality.
The file also contains elementary inequalities for polynomial-growth bounds
(`polyGrowth_one_add_mul`, `linear_times_polyGrowth`, `polyGrowth_le_of_le_constants`).
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics
open BobkovHelpers

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 600000 in
/-- The O-U generator of `u = P_t f` grows at most polynomially: for `t > 0` and a `C⁵` function `f`
with values in `[0, 1]` such that `f` and its derivatives up to order four grow at most
polynomially, there are `C > 0` and `m ≥ 0` with `|Lu(x)| ≤ C (1 + ‖x‖^m)`. -/
lemma ouGeneratorEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) :
    ∃ CLu mLu : ℝ, 0 < CLu ∧ 0 ≤ mLu ∧
      ∀ x, |ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x| ≤ CLu * (1 + ‖x.ofLp‖^mLu) := by
  set u := ornsteinUhlenbeckEuc n t f with hu_def
  have hu_smooth : ContDiff ℝ 4 u := ornsteinUhlenbeckEuc_contDiff_higher f hf_smooth
    hf_growth hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth t
  have hu_c1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
  have hu_c2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)

  obtain ⟨Cf, mf, hCf, hmf, hf_grad⟩ := hf_grad_growth
  obtain ⟨Ch, mh, hCh, hmh, hf_hess⟩ := hf_hess_growth

  -- Gradient growth for u
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
  obtain ⟨Cu, hCu_gt_one, hu_grad_bd⟩ := eGrad_ornsteinUhlenbeckEuc_polynomial_growth f
    hf_range01 hf_c2 t ht Cf mf hCf hmf hf_grad

  -- Hessian growth for u
  have hf_c3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num)
  have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m) :=
    ⟨Cf, mf, hCf, hmf, hf_grad⟩
  obtain ⟨C'h, hC'h_pos, hu_hess_bd⟩ := eHess_ornsteinUhlenbeckEuc_polynomial_growth f
    hf_range01 hf_c3 t ht hf_grad_growth' Ch mh hCh hmh hf_hess

  -- ‖D¹u‖ bound from eGrad
  have hD1_bound : ∀ x, ‖fderiv ℝ u x‖ ≤ (Cu * Real.sqrt n + 1) * (1 + ‖x.ofLp‖^mf) := fun x => by
    have hCu_pos : 0 < Cu := lt_trans zero_lt_one hCu_gt_one
    have h_coord_bound : ∀ i, |eGrad u x i| ≤ Cu * (1 + ‖x.ofLp‖^mf) := fun i => by
      simp only [u]
      calc |eGrad (ornsteinUhlenbeckEuc n t f) x i|
          = ‖eGrad (ornsteinUhlenbeckEuc n t f) x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ Cu * (1 + ‖x.ofLp‖^mf) := hu_grad_bd i x
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu_c1.differentiable one_ne_zero).differentiableAt
    have hB_nonneg : 0 ≤ Cu * (1 + ‖x.ofLp‖ ^ mf) := by positivity
    have h_eGradNorm_bound :
        eGradNorm u x ≤ Real.sqrt n * (Cu * (1 + ‖x.ofLp‖ ^ mf)) := by
      simpa [eGradNorm] using
        sqrt_sum_sq_le_sqrt_n_mul (n := n) (a := fun i => eGrad u x i) hB_nonneg
          h_coord_bound
    calc ‖fderiv ℝ u x‖
        ≤ eGradNorm u x := norm_fderiv_le_eGradNorm u x hu_diff
      _ ≤ Real.sqrt n * (Cu * (1 + ‖x.ofLp‖ ^ mf)) := h_eGradNorm_bound
      _ = Real.sqrt n * Cu * (1 + ‖x.ofLp‖ ^ mf) := by ring
      _ ≤ (Cu * Real.sqrt n + 1) * (1 + ‖x.ofLp‖^mf) := by
          have h := mul_mul_le_add_one_mul (Real.sqrt n) Cu _ (one_plus_norm_rpow_nonneg x.ofLp mf)
          linarith

  -- ‖D²u‖ bound from eHess
  have hD2_bound : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ (↑n * C'h + 1) * (1 + ‖x.ofLp‖^mh) := fun x => by
    have h_eHess_bound : ∀ i j, |eHess u x i j| ≤ C'h * (1 + ‖x.ofLp‖^mh) := fun i j => by
      simp only [eHess, u]
      calc |eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j|
          = ‖eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j‖ := (Real.norm_eq_abs _).symm
        _ ≤ C'h * (1 + ‖x.ofLp‖^mh) := hu_hess_bd i j x
    have h_iter := iteratedFDeriv_2_le_n_mul_max_eHess u hu_c2 x
      (C'h * (1 + ‖x.ofLp‖^mh)) (by positivity) h_eHess_bound
    have h_norm :
        ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [h_norm] at h_iter
    have hx_rpow_nn : 0 ≤ ‖x.ofLp‖^mh := norm_rpow_nonneg x.ofLp mh
    have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ↑n * (C'h * (1 + ‖x.ofLp‖^mh)) := h_iter
      _ ≤ (↑n * C'h + 1) * (1 + ‖x.ofLp‖^mh) :=
        mul_mul_le_add_one_mul n C'h _ (one_plus_norm_rpow_nonneg x.ofLp mh)

  set M : ℝ := max mf mh + 1
  have hM_ge_one : (1 : ℝ) ≤ M := by
    have hmax_nn : 0 ≤ max mf mh := le_max_of_le_left hmf
    linarith
  have hM_nn : 0 ≤ M := le_trans (by norm_num : (0 : ℝ) ≤ 1) hM_ge_one
  set C1' := Cu * Real.sqrt n + 1
  set C2' := ↑n * C'h + 1
  have hC1'_pos : 0 < C1' := by positivity
  have hC2'_pos : 0 < C2' := by positivity
  -- Use (n+1)^2 factor to accommodate the n * √n drift term
  set CLu := 4 * (↑n + 1)^2 * (C1' + C2' + 1)

  refine ⟨CLu, 2 * M, by positivity, by nlinarith [hM_nn], fun x => ?_⟩
  have hx_nn : 0 ≤ ‖x.ofLp‖ := norm_nonneg _
  have hmf_le : mf ≤ M := le_trans (le_max_left mf mh) (by linarith)
  have hmh_le : mh ≤ M := le_trans (le_max_right mf mh) (by linarith)

  -- Lift bounds to common exponent M
  have hD1_M : ‖fderiv ℝ u x‖ ≤ 2 * C1' * (1 + ‖x.ofLp‖^M) :=
    polyGrowth_lift_exponent (hD1_bound x) hx_nn (le_of_lt hC1'_pos) hmf hM_nn hmf_le
  have hD2_M : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * C2' * (1 + ‖x.ofLp‖^M) :=
    polyGrowth_lift_exponent (hD2_bound x) hx_nn (le_of_lt hC2'_pos) hmh hM_nn hmh_le

  -- Lift to exponent 2*M for the drift term
  have h_one_add_M_le : 1 + ‖x.ofLp‖^M ≤ 2 * (1 + ‖x.ofLp‖^(2 * M)) := by
    have := polyGrowth_lift_exponent (a := 1 + ‖x.ofLp‖^M) (C := (1 : ℝ)) (t := ‖x.ofLp‖)
      (m₁ := M) (m := 2 * M)
      (by simp only [one_mul, le_refl])
      hx_nn (by norm_num) hM_nn (by linarith) (by linarith)
    simpa [mul_assoc] using this

  have h_drift : ‖x.ofLp‖ * (1 + ‖x.ofLp‖^M) ≤ 2 * (1 + ‖x.ofLp‖^(2 * M)) := by
    have hm'_ge_one : (1 : ℝ) ≤ 2 * M := by linarith
    have hx_le : ‖x.ofLp‖ ≤ 1 + ‖x.ofLp‖^(2 * M) :=
      rpow_le_one_add_rpow_of_exponent_ge_one (t := ‖x.ofLp‖) hx_nn hm'_ge_one
    have hxm_le : ‖x.ofLp‖^(M + 1) ≤ 1 + ‖x.ofLp‖^(2 * M) := by
      have h_exp : M + 1 ≤ 2 * M := by linarith
      by_cases hx1 : ‖x.ofLp‖ ≤ 1
      · have : ‖x.ofLp‖^(M + 1) ≤ 1 := Real.rpow_le_one hx_nn hx1 (by linarith [hM_nn])
        linarith [Real.rpow_nonneg hx_nn (2 * M)]
      · have hx1' : 1 ≤ ‖x.ofLp‖ := le_of_lt (lt_of_not_ge hx1)
        have : ‖x.ofLp‖^(M + 1) ≤ ‖x.ofLp‖^(2 * M) :=
          Real.rpow_le_rpow_of_exponent_le hx1' h_exp
        linarith [Real.rpow_nonneg hx_nn (2 * M)]
    have hx_mul : ‖x.ofLp‖ * ‖x.ofLp‖^M = ‖x.ofLp‖^(M + 1) := by
      by_cases hx0 : ‖x.ofLp‖ = 0
      · have hne : M + 1 ≠ 0 := by linarith
        simp [hx0, Real.zero_rpow hne]
      · have hxpos : 0 < ‖x.ofLp‖ := lt_of_le_of_ne hx_nn (Ne.symm hx0)
        calc ‖x.ofLp‖ * ‖x.ofLp‖^M
            = ‖x.ofLp‖^(1 : ℝ) * ‖x.ofLp‖^M := by simp [Real.rpow_one]
          _ = ‖x.ofLp‖^(1 + M) := by simpa [Real.rpow_one] using (Real.rpow_add hxpos 1 M).symm
          _ = ‖x.ofLp‖^(M + 1) := by ring_nf
    calc ‖x.ofLp‖ * (1 + ‖x.ofLp‖^M)
        = ‖x.ofLp‖ + ‖x.ofLp‖ * ‖x.ofLp‖^M := by ring
      _ = ‖x.ofLp‖ + ‖x.ofLp‖^(M + 1) := by simp [hx_mul]
      _ ≤ (1 + ‖x.ofLp‖^(2 * M)) + (1 + ‖x.ofLp‖^(2 * M)) := by gcongr
      _ = 2 * (1 + ‖x.ofLp‖^(2 * M)) := by ring

  have hu_diff_at : ∀ x, DifferentiableAt ℝ u x :=
    fun x => (hu_c1.differentiable one_ne_zero).differentiableAt
  have hL := ouGeneratorEuc_norm_le u x (hu_diff_at x)
  -- Use ‖x‖ ≤ √n * ‖x.ofLp‖ (L2 norm ≤ √n * sup norm) for the drift term
  have h_L2_le_sup : ‖x‖ ≤ Real.sqrt n * ‖x.ofLp‖ := GaussianSpaceEuc_norm_le_sqrt_n_mul_sup x
  set nsqrt := (↑n : ℝ) * Real.sqrt n with hnsqrt_def
  have hnsqrt_pos : 0 ≤ nsqrt := by positivity
  calc |ouGeneratorEuc u x| = ‖ouGeneratorEuc u x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ↑n * ‖fderiv ℝ (fderiv ℝ u) x‖ + ↑n * ‖x‖ * ‖fderiv ℝ u x‖ := hL
    _ ≤ ↑n * ‖fderiv ℝ (fderiv ℝ u) x‖ + ↑n * (Real.sqrt n * ‖x.ofLp‖) * ‖fderiv ℝ u x‖ := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        gcongr
    _ = ↑n * ‖fderiv ℝ (fderiv ℝ u) x‖ + nsqrt * ‖x.ofLp‖ * ‖fderiv ℝ u x‖ := by ring
    _ ≤ ↑n * (2 * C2' * (1 + ‖x.ofLp‖^M)) + nsqrt * ‖x.ofLp‖ * (2 * C1' * (1 + ‖x.ofLp‖^M)) := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        gcongr
    _ ≤ (4 * ↑n * C2') * (1 + ‖x.ofLp‖^(2 * M)) + (4 * nsqrt * C1') * (1 + ‖x.ofLp‖^(2 * M)) := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hC1 : 0 ≤ C1' := le_of_lt hC1'_pos
        have hC2 : 0 ≤ C2' := le_of_lt hC2'_pos
        have h1' : ↑n * (2 * C2' * (1 + ‖x.ofLp‖^M)) ≤ (4 * ↑n * C2') * (1 + ‖x.ofLp‖^(2 * M)) := by
          have hfac : 0 ≤ ↑n * (2 * C2') := by positivity
          calc ↑n * (2 * C2' * (1 + ‖x.ofLp‖^M))
              = ↑n * (2 * C2') * (1 + ‖x.ofLp‖^M) := by ring
            _ ≤ ↑n * (2 * C2') * (2 * (1 + ‖x.ofLp‖^(2 * M))) := by
                apply mul_le_mul_of_nonneg_left h_one_add_M_le hfac
            _ = (4 * ↑n * C2') * (1 + ‖x.ofLp‖^(2 * M)) := by ring
        have h2' : nsqrt * ‖x.ofLp‖ * (2 * C1' * (1 + ‖x.ofLp‖^M)) ≤
            (4 * nsqrt * C1') * (1 + ‖x.ofLp‖^(2 * M)) := by
          have hfac : 0 ≤ nsqrt * (2 * C1') := by positivity
          calc nsqrt * ‖x.ofLp‖ * (2 * C1' * (1 + ‖x.ofLp‖^M))
              = nsqrt * (2 * C1') * (‖x.ofLp‖ * (1 + ‖x.ofLp‖^M)) := by ring
            _ ≤ nsqrt * (2 * C1') * (2 * (1 + ‖x.ofLp‖^(2 * M))) := by
                apply mul_le_mul_of_nonneg_left h_drift hfac
            _ = (4 * nsqrt * C1') * (1 + ‖x.ofLp‖^(2 * M)) := by ring
        linarith
    _ ≤ CLu * (1 + ‖x.ofLp‖^(2 * M)) := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsqrt : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
        have hnsqrt_le : nsqrt ≤ (↑n + 1)^2 := nat_mul_sqrt_le_succ_sq n
        have hcoef : 4 * ↑n * C2' + 4 * nsqrt * C1' ≤ CLu := by
          simp only [CLu]
          -- 4 * n * C2' ≤ 4 * (n+1)^2 * C2' ≤ 4 * (n+1)^2 * (C1' + C2' + 1)
          -- 4 * nsqrt * C1' ≤ 4 * (n+1)^2 * C1' ≤ 4 * (n+1)^2 * (C1' + C2' + 1)
          have hn1 : 0 ≤ (↑n + 1 : ℝ)^2 := sq_nonneg _
          have h_n_le : (↑n : ℝ) ≤ (↑n + 1)^2 := nat_le_succ_sq n
          have h1 : 4 * ↑n * C2' ≤ 4 * (↑n + 1)^2 * C2' := by nlinarith [hC2'_pos.le]
          have h2 : 4 * nsqrt * C1' ≤ 4 * (↑n + 1)^2 * C1' := by nlinarith [hC1'_pos.le]
          have h3 : 4 * (↑n + 1)^2 * C2' ≤ 4 * (↑n + 1)^2 * (C1' + C2' + 1) := by nlinarith [hC1'_pos.le]
          have h4 : 4 * (↑n + 1)^2 * C1' ≤ 4 * (↑n + 1)^2 * (C1' + C2' + 1) := by nlinarith [hC2'_pos.le]
          linarith
        have hxnonneg : 0 ≤ 1 + ‖x.ofLp‖^(2 * M) := by positivity
        nlinarith [hcoef, hxnonneg]

/-- `√n ≤ n + 1` for natural numbers. -/
lemma sqrt_nat_le_add_one (n : ℕ) : Real.sqrt n ≤ n + 1 := by
  have hn_cast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hn : n = 0
  · simp [hn]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h_le : (n : ℝ) ≤ (n : ℝ)^2 := by
      have : n ≤ n^2 := Nat.le_self_pow (by omega) n
      exact_mod_cast this
    calc Real.sqrt (n : ℝ)
        ≤ (n : ℝ) := by
          rw [Real.sqrt_le_left hn_cast]
          exact h_le
      _ ≤ (n : ℝ) + 1 := by linarith

/-- Product of polynomial growth factors: `(1 + t^a)(1 + t^b) ≤ 4(1 + t^(a+b))` for `t ≥ 0`,
`a ≥ 0`, `b ≥ 0`.

- If `t ≤ 1`: `(1+t^a)(1+t^b) ≤ 4`
- If `t > 1`: `t^a, t^b ≤ t^(a+b)` and `t^a * t^b = t^(a+b)` -/
lemma polyGrowth_one_add_mul {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + t^a) * (1 + t^b) ≤ 4 * (1 + t^(a + b)) := by
  have hta : 0 ≤ t^a := Real.rpow_nonneg ht a
  have htb : 0 ≤ t^b := Real.rpow_nonneg ht b
  have htab : 0 ≤ t^(a+b) := Real.rpow_nonneg ht (a + b)
  by_cases ht1 : t ≤ 1
  · -- For t ≤ 1: t^a ≤ 1 and t^b ≤ 1, so (1+t^a)(1+t^b) ≤ 4
    have ha1 : t^a ≤ 1 := Real.rpow_le_one ht ht1 ha
    have hb1 : t^b ≤ 1 := Real.rpow_le_one ht ht1 hb
    have h1 : (1 + t^a) * (1 + t^b) ≤ 2 * 2 := by nlinarith
    have h2 : (4 : ℝ) ≤ 4 * (1 + t^(a+b)) := by nlinarith
    linarith
  · -- For t > 1: t^a * t^b = t^(a+b) and t^a, t^b ≤ t^(a+b)
    push Not at ht1
    have ht_pos : 0 < t := by linarith
    have hab_eq : t^a * t^b = t^(a+b) := (Real.rpow_add ht_pos a b).symm
    have ha_le : t^a ≤ t^(a+b) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (by linarith)
    have hb_le : t^b ≤ t^(a+b) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (by linarith)
    calc (1 + t^a) * (1 + t^b)
        = 1 + t^a + t^b + t^a * t^b := by ring
      _ = 1 + t^a + t^b + t^(a+b) := by rw [hab_eq]
      _ ≤ 1 + t^(a+b) + t^(a+b) + t^(a+b) := by linarith
      _ = 1 + 3 * t^(a+b) := by ring
      _ ≤ 4 * (1 + t^(a+b)) := by linarith

/-- Linear factor times polynomial growth gives polynomial growth with increased exponent.
`t * (1 + t^m) ≤ 2 * (1 + t^(m+1))` when `t ≥ 0` and `m ≥ 0`. -/
lemma linear_times_polyGrowth {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    t * (1 + t^m) ≤ 2 * (1 + t^(m + 1)) := by
  have h_rpow_m : 0 ≤ t^m := Real.rpow_nonneg ht m
  have h_rpow_m1 : 0 ≤ t^(m + 1) := Real.rpow_nonneg ht (m + 1)
  by_cases ht1 : t ≤ 1
  · -- When t ≤ 1: t * (1 + t^m) ≤ 1 * 2 = 2 ≤ 2 * (1 + t^(m+1))
    have h1 : t^m ≤ 1 := Real.rpow_le_one ht ht1 hm
    have h2 : t * (1 + t^m) ≤ 1 * 2 := by nlinarith
    calc t * (1 + t^m) ≤ 2 := by linarith
      _ ≤ 2 * (1 + t^(m + 1)) := by nlinarith
  · -- When t > 1: t * (1 + t^m) = t + t^(m+1) ≤ t^(m+1) + t^(m+1) = 2*t^(m+1)
    push Not at ht1
    have ht_pos : 0 < t := by linarith
    have h_t_lt_t_m1 : t ≤ t^(m + 1) := by
      have h1 : t^(1 : ℝ) = t := Real.rpow_one t
      have h2 : t^(1 : ℝ) ≤ t^(m + 1) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (by linarith)
      rw [h1] at h2; exact h2
    have h_t_rpow : t * t^m = t^(m + 1) := by
      have := Real.rpow_add ht_pos 1 m
      simp only [Real.rpow_one] at this
      rw [add_comm] at this
      exact this.symm
    calc t * (1 + t^m) = t + t * t^m := by ring
      _ = t + t^(m + 1) := by rw [h_t_rpow]
      _ ≤ t^(m + 1) + t^(m + 1) := by linarith
      _ = 2 * t^(m + 1) := by ring
      _ ≤ 2 * (1 + t^(m + 1)) := by linarith

/-- Sum of coordinate products bounded by norm times sum.
`|∑_j x_j * a_j| ≤ ‖x‖ * √(∑_j a_j²)` by Cauchy-Schwarz. -/
lemma sum_coord_mul_le_norm_mul {n : ℕ} (x : GaussianSpaceEuc n) (a : Fin n → ℝ) :
    |∑ j : Fin n, x.ofLp j * a j| ≤ ‖x‖ * Real.sqrt (∑ j : Fin n, (a j)^2) := by
  have hCS : ∑ j : Fin n, x.ofLp j * a j ≤
      Real.sqrt (∑ j : Fin n, (x.ofLp j)^2) * Real.sqrt (∑ j : Fin n, (a j)^2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => x.ofLp j) (fun j => a j)
  have hCS_neg : -(∑ j : Fin n, x.ofLp j * a j) ≤
      Real.sqrt (∑ j : Fin n, (x.ofLp j)^2) * Real.sqrt (∑ j : Fin n, (a j)^2) := by
    have h_neg : ∑ j : Fin n, (-x.ofLp j) * a j ≤
        Real.sqrt (∑ j : Fin n, (-x.ofLp j)^2) * Real.sqrt (∑ j : Fin n, (a j)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => -x.ofLp j) (fun j => a j)
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h_neg
    linarith
  have h_abs : |∑ j : Fin n, x.ofLp j * a j| ≤
      Real.sqrt (∑ j : Fin n, (x.ofLp j)^2) * Real.sqrt (∑ j : Fin n, (a j)^2) := abs_le.mpr ⟨by linarith, hCS⟩
  -- √(∑ (x_j)²) = ‖x‖ for GaussianSpaceEuc (L2 norm)
  have h_norm_eq : Real.sqrt (∑ j : Fin n, (x.ofLp j)^2) = ‖x‖ := by
    have h1 : ‖x‖ = Real.sqrt (∑ j : Fin n, ‖x.ofLp j‖^2) := EuclideanSpace.norm_eq x
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  calc |∑ j : Fin n, x.ofLp j * a j|
      ≤ Real.sqrt (∑ j : Fin n, (x.ofLp j)^2) * Real.sqrt (∑ j : Fin n, (a j)^2) := h_abs
    _ = ‖x‖ * Real.sqrt (∑ j : Fin n, (a j)^2) := by rw [h_norm_eq]

/-- Transitivity of polynomial growth bounds with constant and exponent increase.

If `a ≤ C₁ * (1 + t^m₁)` and `C₁ ≤ C₂` and `m₁ ≤ m₂`, then `a ≤ 2 * C₂ * (1 + t^m₂)`. -/
lemma polyGrowth_le_of_le_constants {a C₁ C₂ t m₁ m₂ : ℝ}
    (ha : a ≤ C₁ * (1 + t^m₁))
    (ht : 0 ≤ t) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hC_le : C₁ ≤ C₂) (hm_le : m₁ ≤ m₂) :
    a ≤ 2 * C₂ * (1 + t^m₂) := by
  have h1 : a ≤ C₂ * (1 + t^m₁) := by
    calc a ≤ C₁ * (1 + t^m₁) := ha
      _ ≤ C₂ * (1 + t^m₁) := by
          apply mul_le_mul_of_nonneg_right hC_le
          have : 0 ≤ t^m₁ := Real.rpow_nonneg ht m₁
          linarith
  exact polyGrowth_lift_exponent h1 ht hC₂ hm₁ hm₂ hm_le
set_option maxHeartbeats 600000
/-- The partial derivatives of the O-U generator of `u = P_t f` grow at most polynomially: under the
hypotheses of `ouGeneratorEuc_polynomial_growth`, there are `C > 0` and `m ≥ 0` with
`|∂ₖ(Lu)(x)| ≤ C (1 + ‖x‖^m)` for all `k` and `x`. -/
lemma eGrad_ouGeneratorEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ k x, |eGrad (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f)) x k| ≤ C * (1 + ‖x.ofLp‖^m) := by
  classical
  set u : GaussianSpaceEuc n → ℝ := ornsteinUhlenbeckEuc n t f
  have hu_smooth : ContDiff ℝ 4 u :=
    ornsteinUhlenbeckEuc_contDiff_higher f hf_smooth hf_growth hf_grad_growth hf_hess_growth
      hf_third_growth hf_fourth_growth t
  have hu_c2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)
  have hu_c3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)

  obtain ⟨Cf, mf, hCf, hmf, hf_bounds⟩ := hf_growth
  obtain ⟨Cgrad, mgrad, hCgrad, hmgrad, hgrad_bounds⟩ := hf_grad_growth
  obtain ⟨Chess, mhess, hChess, hmhess, hhess_bounds⟩ := hf_hess_growth
  obtain ⟨Cthird, mthird, hCthird, hmthird, hthird_bounds⟩ := hf_third_growth
  obtain ⟨Cfourth, mfourth, hCfourth, hmfourth, hfourth_bounds⟩ := hf_fourth_growth

  -- Growth bounds for derivatives of `u = P_t f`.
  have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
  obtain ⟨Cu_grad, hCu_grad_gt_one, hu_grad⟩ :=
    eGrad_ornsteinUhlenbeckEuc_polynomial_growth f hf_range hf_smooth2 t ht
      Cgrad mgrad hCgrad hmgrad hgrad_bounds
  have hCu_grad_pos : 0 < Cu_grad := by linarith

  have hf_smooth3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num)
  obtain ⟨Cu_hess, hCu_hess_pos, hu_hess⟩ :=
    eHess_ornsteinUhlenbeckEuc_polynomial_growth f hf_range hf_smooth3 t ht
      ⟨Cgrad, mgrad, hCgrad, hmgrad, hgrad_bounds⟩
      Chess mhess hChess hmhess hhess_bounds
  have hCu_hess_pos' : 0 < Cu_hess := hCu_hess_pos

  obtain ⟨Cu_third, hCu_third_pos, hu_third⟩ :=
    eThirdDeriv_ornsteinUhlenbeckEuc_polynomial_growth f hf_range hf_smooth t ht
      ⟨Cf, mf, hCf, hmf, hf_bounds⟩ ⟨Cgrad, mgrad, hCgrad, hmgrad, hgrad_bounds⟩
      ⟨Chess, mhess, hChess, hmhess, hhess_bounds⟩ ⟨Cthird, mthird, hCthird, hmthird, hthird_bounds⟩
      ⟨Cfourth, mfourth, hCfourth, hmfourth, hfourth_bounds⟩
      Cthird mthird hCthird hmthird hthird_bounds
  have hCu_third_pos' : 0 < Cu_third := hCu_third_pos

  -- Choose a single exponent dominating the three contributions.
  set m : ℝ := max mgrad (max (mhess + 1) mthird)
  have hm : 0 ≤ m := le_trans hmgrad (le_max_left _ _)
  have hm_mgrad : mgrad ≤ m := le_max_left _ _
  have hm_mhess1 : mhess + 1 ≤ m :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_mthird : mthird ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)

  -- An explicit constant dominating the three contributions.
  set C : ℝ :=
    2 * ((n : ℝ)^4 * Cu_third + (n : ℝ) * Real.sqrt n * Cu_grad +
      2 * (n : ℝ)^3 * Real.sqrt n * Cu_hess) + 1
  refine ⟨C, m, by simp [C]; positivity, hm, ?_⟩
  intro k x
  have ht' : 0 ≤ ‖x.ofLp‖ := norm_nonneg _

  -- `|∂ₖ(Lu)(x)| ≤ ‖D(Lu)(x)‖`.
  have hLu_c1 : ContDiff ℝ 1 (ouGeneratorEuc u) := by
    have hu_c3' : ContDiff ℝ (1 + 2) u := by
      change ContDiff ℝ 3 u
      exact hu_c3
    exact ouGeneratorEuc_contDiff (n := n) (k := (1 : ℕ∞)) u hu_c3'
  have hLu_diff : DifferentiableAt ℝ (ouGeneratorEuc u) x :=
    (hLu_c1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have h_coord_le : |eGrad (ouGeneratorEuc u) x k| ≤ ‖fderiv ℝ (ouGeneratorEuc u) x‖ :=
    eGrad_le_fderiv_norm (ouGeneratorEuc u) x k hLu_diff

  -- Bound `‖Du(x)‖` by the coordinate gradient' bounds.
  have hDu : ‖fderiv ℝ u x‖ ≤ Real.sqrt n * (Cu_grad * (1 + ‖x.ofLp‖^mgrad)) := by
    have hB_nonneg : 0 ≤ Cu_grad * (1 + ‖x.ofLp‖^mgrad) := by positivity
    have h_coord : ∀ i : Fin n, |eGrad u x i| ≤ Cu_grad * (1 + ‖x.ofLp‖^mgrad) := fun i => by
      simpa [u, Real.norm_eq_abs] using hu_grad i x
    have h_eGradNorm :
        eGradNorm u x ≤ Real.sqrt n * (Cu_grad * (1 + ‖x.ofLp‖^mgrad)) := by
      simpa [eGradNorm] using
        sqrt_sum_sq_le_sqrt_n_mul (n := n) (a := fun i => eGrad u x i) hB_nonneg h_coord
    have hu_c1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu_c1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    exact le_trans (norm_fderiv_le_eGradNorm u x hu_diff) h_eGradNorm

  -- Bound `‖D²u(x)‖` by Hessian coordinate bounds.
  have hD2 : ‖iteratedFDeriv ℝ 2 u x‖ ≤ (n : ℝ) * (Cu_hess * (1 + ‖x.ofLp‖^mhess)) := by
    have hC2 : 0 ≤ Cu_hess * (1 + ‖x.ofLp‖^mhess) := by positivity
    have h_eHess : ∀ i j : Fin n, |eHess u x i j| ≤ Cu_hess * (1 + ‖x.ofLp‖^mhess) := by
      intro i j
      change |eGrad (fun z => eGrad u z i) x j| ≤ Cu_hess * (1 + ‖x.ofLp‖^mhess)
      simpa [u, Real.norm_eq_abs] using hu_hess i j x
    simpa using
      iteratedFDeriv_2_le_n_mul_max_eHess (n := n) u hu_c2 x (Cu_hess * (1 + ‖x.ofLp‖^mhess)) hC2 h_eHess

  -- Bound `‖D³u(x)‖` by third derivative coordinate bounds.
  have hD3 : ‖iteratedFDeriv ℝ 3 u x‖ ≤ (n : ℝ)^2 * (Cu_third * (1 + ‖x.ofLp‖^mthird)) := by
    have hC3 : 0 ≤ Cu_third * (1 + ‖x.ofLp‖^mthird) := by positivity
    have h_eThird : ∀ i j k : Fin n, |eThirdDeriv u x i j k| ≤ Cu_third * (1 + ‖x.ofLp‖^mthird) := by
      intro i j k
      simpa [u] using hu_third i j k x
    simpa using
      iteratedFDeriv_3_le_n_sq_mul_max_eThirdDeriv (n := n) u hu_c3 x (Cu_third * (1 + ‖x.ofLp‖^mthird)) hC3 h_eThird

  -- Bound the drift factor `‖x‖ * ‖D²u‖` in terms of `‖x.ofLp‖`.
  have hxD2 : ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤
      2 * Real.sqrt n * (n : ℝ) * Cu_hess * (1 + ‖x.ofLp‖^(mhess + 1)) := by
    have hx_le : ‖x‖ ≤ Real.sqrt n * ‖x.ofLp‖ := GaussianSpaceEuc_norm_le_sqrt_n_mul_sup x
    have hlin : ‖x.ofLp‖ * (1 + ‖x.ofLp‖^mhess) ≤ 2 * (1 + ‖x.ofLp‖^(mhess + 1)) :=
      linear_times_polyGrowth (norm_nonneg _) hmhess
    calc
      ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖
          ≤ (Real.sqrt n * ‖x.ofLp‖) * ‖iteratedFDeriv ℝ 2 u x‖ := by
              gcongr
      _ ≤ (Real.sqrt n * ‖x.ofLp‖) * ((n : ℝ) * (Cu_hess * (1 + ‖x.ofLp‖^mhess))) := by
              have hx_nonneg : 0 ≤ Real.sqrt n * ‖x.ofLp‖ := by positivity
              exact mul_le_mul_of_nonneg_left hD2 hx_nonneg
      _ = Real.sqrt n * (n : ℝ) * Cu_hess * (‖x.ofLp‖ * (1 + ‖x.ofLp‖^mhess)) := by ring
      _ ≤ Real.sqrt n * (n : ℝ) * Cu_hess * (2 * (1 + ‖x.ofLp‖^(mhess + 1))) := by
              gcongr
      _ = 2 * Real.sqrt n * (n : ℝ) * Cu_hess * (1 + ‖x.ofLp‖^(mhess + 1)) := by ring

  -- Combine using the analytic bound on `‖D(Lu)‖`.
  have h_fderiv_Lu := fderiv_ouGeneratorEuc_bound (n := n) u hu_c3 x

  -- Lift each term to the exponent `m`, then sum.
  have h1 :
      (n^2 : ℝ) * ‖iteratedFDeriv ℝ 3 u x‖ ≤ 2 * ((n : ℝ)^4 * Cu_third) * (1 + ‖x.ofLp‖^m) := by
    have h_base :
        (n^2 : ℝ) * ‖iteratedFDeriv ℝ 3 u x‖ ≤ (n : ℝ)^4 * Cu_third * (1 + ‖x.ofLp‖^mthird) := by
      calc (n^2 : ℝ) * ‖iteratedFDeriv ℝ 3 u x‖
          ≤ (n^2 : ℝ) * ((n : ℝ)^2 * (Cu_third * (1 + ‖x.ofLp‖^mthird))) := by
            gcongr
        _ = (n : ℝ)^4 * Cu_third * (1 + ‖x.ofLp‖^mthird) := by ring
    exact polyGrowth_lift_exponent h_base ht' (by positivity) hmthird hm hm_mthird

  have h2 :
      (n : ℝ) * ‖fderiv ℝ u x‖ ≤ 2 * ((n : ℝ) * Real.sqrt n * Cu_grad) * (1 + ‖x.ofLp‖^m) := by
    have h_base :
        (n : ℝ) * ‖fderiv ℝ u x‖ ≤ (n : ℝ) * Real.sqrt n * Cu_grad * (1 + ‖x.ofLp‖^mgrad) := by
      calc (n : ℝ) * ‖fderiv ℝ u x‖
          ≤ (n : ℝ) * (Real.sqrt n * (Cu_grad * (1 + ‖x.ofLp‖^mgrad))) := by gcongr
        _ = (n : ℝ) * Real.sqrt n * Cu_grad * (1 + ‖x.ofLp‖^mgrad) := by ring
    exact polyGrowth_lift_exponent h_base ht' (by positivity) hmgrad hm hm_mgrad

  have h3 :
      (n^2 : ℝ) * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤
        2 * (2 * (n : ℝ)^3 * Real.sqrt n * Cu_hess) * (1 + ‖x.ofLp‖^m) := by
    have h_base :
        (n^2 : ℝ) * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤
          (2 * (n : ℝ)^3 * Real.sqrt n * Cu_hess) * (1 + ‖x.ofLp‖^(mhess + 1)) := by
      have hn2_nn : (0 : ℝ) ≤ n^2 := by positivity
      calc (n^2 : ℝ) * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖
          = (n^2 : ℝ) * (‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖) := by ring
        _ ≤ (n^2 : ℝ) * (2 * Real.sqrt n * (n : ℝ) * Cu_hess * (1 + ‖x.ofLp‖^(mhess + 1))) := by
            exact mul_le_mul_of_nonneg_left hxD2 hn2_nn
        _ = (2 * (n : ℝ)^3 * Real.sqrt n * Cu_hess) * (1 + ‖x.ofLp‖^(mhess + 1)) := by ring
    exact polyGrowth_lift_exponent h_base ht' (by positivity) (by linarith) hm hm_mhess1

  have h_fderiv_bound : ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤ C * (1 + ‖x.ofLp‖^m) := by
    have h_raw :
        ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤
          (n^2 : ℝ) * ‖iteratedFDeriv ℝ 3 u x‖ + (n : ℝ) * ‖fderiv ℝ u x‖ +
            (n^2 : ℝ) * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by
      simpa using h_fderiv_Lu
    have hpos : 0 ≤ (1 + ‖x.ofLp‖^m) := one_plus_norm_rpow_nonneg x.ofLp m
    calc
      ‖fderiv ℝ (ouGeneratorEuc u) x‖
          ≤ (n^2 : ℝ) * ‖iteratedFDeriv ℝ 3 u x‖ + (n : ℝ) * ‖fderiv ℝ u x‖ +
              (n^2 : ℝ) * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := h_raw
      _ ≤ (2 * ((n : ℝ)^4 * Cu_third) * (1 + ‖x.ofLp‖^m)) +
            (2 * ((n : ℝ) * Real.sqrt n * Cu_grad) * (1 + ‖x.ofLp‖^m)) +
            (2 * (2 * (n : ℝ)^3 * Real.sqrt n * Cu_hess) * (1 + ‖x.ofLp‖^m)) := by
              nlinarith [h1, h2, h3]
      _ = (2 * ((n : ℝ)^4 * Cu_third + (n : ℝ) * Real.sqrt n * Cu_grad +
            2 * (n : ℝ)^3 * Real.sqrt n * Cu_hess)) * (1 + ‖x.ofLp‖^m) := by ring
      _ ≤ (2 * ((n : ℝ)^4 * Cu_third + (n : ℝ) * Real.sqrt n * Cu_grad +
            2 * (n : ℝ)^3 * Real.sqrt n * Cu_hess) + 1) * (1 + ‖x.ofLp‖^m) := by
              nlinarith [hpos]
      _ = C * (1 + ‖x.ofLp‖^m) := by simp [C]

  have : |eGrad (ouGeneratorEuc u) x k| ≤ C * (1 + ‖x.ofLp‖^m) :=
    le_trans h_coord_le h_fderiv_bound
  simpa [u] using this

/-- The gradient of the O-U generator of `u = P_t f` grows at most polynomially: under the
hypotheses of `ouGeneratorEuc_polynomial_growth`, `√(∑ᵢ (∂ᵢ(Lu)(x))²) ≤ C (1 + ‖x‖^m)` for some
`C > 0` and `m ≥ 0`. It combines the coordinate bounds of
`eGrad_ouGeneratorEuc_polynomial_growth`. -/
lemma gradNorm_ouGeneratorEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f)) x i)^2) ≤
        C * (1 + ‖x.ofLp‖^m) := by
  obtain ⟨C_coord, m_coord, hC_coord, hm_coord, h_coord⟩ :=
    eGrad_ouGeneratorEuc_polynomial_growth f hf_smooth hf_range hf_growth hf_grad_growth
      hf_hess_growth hf_third_growth hf_fourth_growth t ht
  refine ⟨(n + 1) * C_coord, m_coord, by positivity, hm_coord, fun x => ?_⟩
  have hC_nn : 0 ≤ C_coord * (1 + ‖x.ofLp‖^m_coord) := by positivity
  have h_abs : ∀ k, |eGrad (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f)) x k| ≤
      C_coord * (1 + ‖x.ofLp‖^m_coord) := fun k => h_coord k x
  calc Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f)) x i)^2)
      ≤ Real.sqrt n * (C_coord * (1 + ‖x.ofLp‖^m_coord)) :=
        sqrt_sum_sq_le_sqrt_n_mul hC_nn h_abs
    _ ≤ (n + 1) * (C_coord * (1 + ‖x.ofLp‖^m_coord)) := by
        apply mul_le_mul_of_nonneg_right (sqrt_nat_le_add_one n) hC_nn
    _ = (↑n + 1) * C_coord * (1 + ‖x.ofLp‖^m_coord) := by ring

set_option maxHeartbeats 400000 in
/-- The Bobkov velocity times the weight grows at most polynomially: if `f` is `C⁵` with values in
`[ε, 1 - ε]` for some `0 < ε ≤ 1/2`, and `f` and its derivatives up to order four grow at most
polynomially, then for `t > 0` there are `C > 0` and `m ≥ 0` with
`|bobkovVelocityWeightEuc f t x| ≤ C (1 + ‖x‖^m)`.

The values of `u = P_t f` also lie in `[ε, 1 - ε]`, so the weight `1/√(I(u)² + |∇u|²)` is bounded
(`I(u) ≥ I(ε) > 0`) and `|Φ⁻¹(u)|` is bounded; the velocity `I(u) (-Φ⁻¹(u)) Lu + ⟨∇u, ∇Lu⟩` grows
polynomially by `ouGeneratorEuc_polynomial_growth`, `gradNorm_ouGeneratorEuc_polynomial_growth`
and Cauchy–Schwarz. -/
lemma bobkovVelocityWeight_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hf_uniform_interior : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x,
      |bobkovVelocityWeightEuc f t x| ≤ C * (1 + ‖x.ofLp‖^m) := by
  -- Step 1: From uniform interior bounds on f, derive uniform interior bounds on u_t = P_t f
  obtain ⟨ε, hε_pos, hε_half, hf_unif⟩ := hf_uniform_interior
  have hu_unif : ∀ x, ε ≤ ornsteinUhlenbeckEuc n t f x ∧ ornsteinUhlenbeckEuc n t f x ≤ 1 - ε := by
    intro x
    constructor
    · -- Lower bound: P_t f ≥ ε (since f ≥ ε and P_t preserves lower bounds)
      have hf_meas := hf_smooth.continuous.measurable
      exact ornsteinUhlenbeckEuc_ge_of_forall_ge f ε hf_meas
        (fun y => (hf_unif y).1)
        (fun y => (hf_unif y).2.trans (by linarith : 1 - ε ≤ 1))
        t x
    · -- Upper bound: P_t f ≤ 1 - ε
      have hf_meas := hf_smooth.continuous.measurable
      exact ornsteinUhlenbeckEuc_le_of_forall_le f (1 - ε) hf_meas
        (fun y => (hf_unif y).1.trans' (le_of_lt hε_pos))
        (fun y => (hf_unif y).2)
        t x

  -- Step 2: Weight is bounded when u ∈ [ε, 1-ε]
  have h_weight_bound : ∃ B : ℝ, 0 < B ∧ ∀ x,
      |bobkovWeightEuc (ornsteinUhlenbeckEuc n t f) x| ≤ B :=
    bobkovWeight_bounded_of_uniform_interior (n := n) (ornsteinUhlenbeckEuc n t f) ε
      hε_pos hε_half hu_unif

  -- Step 3: Velocity has polynomial growth
  have h_vel_poly : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, |bobkovVelocity f t x| ≤ C * (1 + ‖x.ofLp‖^m) := by
    -- bobkovVelocity = I * I' * Lu + ⟨∇u, ∇Lu⟩ where u = P_t f
    classical
    set u := ornsteinUhlenbeckEuc n t f with hu_def

    have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
      ⟨le_of_lt (hf_interior x).1, le_of_lt (hf_interior x).2⟩
    have hu_smooth : ContDiff ℝ 4 u := ornsteinUhlenbeckEuc_contDiff_higher f hf_smooth
      hf_growth hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth t

    -- Part 1: Bound I = gaussianIsoProfile(u x) by 1
    have hI_bound : ∀ x, |gaussianIsoProfile (u x)| ≤ 1 := fun _ => gaussianIsoProfile_abs_le_one

    -- Part 2: Bound I' = -stdNormalQuantile(u x) by a constant
    -- Since u ∈ [ε, 1-ε], |Φ⁻¹(u)| ≤ max(|Φ⁻¹(ε)|, |Φ⁻¹(1-ε)|) = |Φ⁻¹(ε)| (by symmetry)
    have hI'_bound : ∃ B_I' : ℝ, 0 < B_I' ∧ ∀ x, |stdNormalQuantile (u x)| ≤ B_I' := by
      simpa [u] using
        stdNormalQuantile_bounded_of_uniform_interior (n := n) (ornsteinUhlenbeckEuc n t f) ε
          hε_pos hε_half hu_unif
    obtain ⟨B_I', hB_I'_pos, hI'_bd⟩ := hI'_bound

    -- Part 3: polynomial growth of Lu, from `ouGeneratorEuc_polynomial_growth`
    have h_Lu_poly := ouGeneratorEuc_polynomial_growth f hf_smooth hf_range01
      hf_growth hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth t ht
    obtain ⟨CLu, mLu, hCLu, hmLu, hLu_bd⟩ := h_Lu_poly

    -- Part 4: Polynomial growth for ⟨∇u, ∇Lu⟩
    -- |⟨∇u, ∇Lu⟩| ≤ ‖∇u‖ · ‖∇Lu‖ via Cauchy-Schwarz
    -- Both ‖∇u‖ and ‖∇Lu‖ have polynomial growth (via the semigroup smoothing bounds),
    -- so their product also has polynomial growth.
    have h_grad_dot_poly : ∃ Cg mg : ℝ, 0 < Cg ∧ 0 ≤ mg ∧
        ∀ x, |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i| ≤ Cg * (1 + ‖x.ofLp‖^mg) := by
      -- Step 1: Get polynomial growth for ‖∇u‖
      obtain ⟨Cf, mf, hCf, hmf, hf_grad⟩ := hf_grad_growth
      have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      obtain ⟨Cu, hCu_gt_one, hu_grad_bd⟩ := eGrad_ornsteinUhlenbeckEuc_polynomial_growth f
        hf_range01 hf_c2 t ht Cf mf hCf hmf hf_grad

      -- Step 2: polynomial growth of ‖∇(Lu)‖, `gradNorm_ouGeneratorEuc_polynomial_growth`.
      have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m) :=
        ⟨Cf, mf, hCf, hmf, hf_grad⟩
      obtain ⟨C_Lu, m_Lu, hC_Lu, hm_Lu, hLu_grad_bd⟩ :=
        gradNorm_ouGeneratorEuc_polynomial_growth f hf_smooth hf_range01
          hf_growth hf_grad_growth' hf_hess_growth hf_third_growth hf_fourth_growth t ht

      -- Step 3: the constant and exponent of the product bound
      set Cgrad := 4 * (Real.sqrt n * Cu) * C_Lu + 1 with hCgrad_def
      set mgrad := mf + m_Lu with hmgrad_def
      have hCgrad_pos : 0 < Cgrad := by simp [Cgrad]; positivity
      have hmgrad_nn : 0 ≤ mgrad := by simp [mgrad]; linarith [hmf, hm_Lu]

      refine ⟨Cgrad, mgrad, hCgrad_pos, hmgrad_nn, fun x => ?_⟩
      have hx_nn : 0 ≤ ‖x.ofLp‖ := norm_nonneg _

      -- Step 4: Cauchy-Schwarz bound
      have hCS : |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i| ≤
          Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) *
          Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc u) x i)^2) := by
        have h_pos :
            ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i ≤
              Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) *
                Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc u) x i)^2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i => eGrad u x i) (fun i => eGrad (ouGeneratorEuc u) x i)
        have h_neg_raw :
            ∑ i : Fin n, (-eGrad u x i) * eGrad (ouGeneratorEuc u) x i ≤
              Real.sqrt (∑ i : Fin n, (-eGrad u x i)^2) *
                Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc u) x i)^2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i => -eGrad u x i) (fun i => eGrad (ouGeneratorEuc u) x i)
        have h_neg :
            -(∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) ≤
              Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) *
                Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc u) x i)^2) := by
          simpa [Finset.sum_neg_distrib, neg_mul, neg_sq] using h_neg_raw
        exact abs_le.mpr ⟨by linarith, h_pos⟩

      -- Step 5: Bound ‖∇u‖ = √(∑ (eGrad u x i)²) ≤ √n * Cu * (1 + ‖x‖^mf)
      have h_grad_u_bound : Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) ≤
          Real.sqrt n * Cu * (1 + ‖x.ofLp‖^mf) := by
        have h_each : ∀ i : Fin n, (eGrad u x i)^2 ≤ (Cu * (1 + ‖x.ofLp‖^mf))^2 := fun i => by
          have h := hu_grad_bd i x
          have hCu_nn : 0 ≤ Cu * (1 + ‖x.ofLp‖^mf) := by positivity
          have h_abs : |eGrad u x i| ≤ Cu * (1 + ‖x.ofLp‖^mf) := by
            simpa [Real.norm_eq_abs] using h
          have h_lower : -(Cu * (1 + ‖x.ofLp‖^mf)) ≤ eGrad u x i := neg_le_of_abs_le h_abs
          have h_upper : eGrad u x i ≤ Cu * (1 + ‖x.ofLp‖^mf) := le_trans (le_abs_self _) h_abs
          exact sq_le_sq' h_lower h_upper
        have h_sum : ∑ i : Fin n, (eGrad u x i)^2 ≤ n * (Cu * (1 + ‖x.ofLp‖^mf))^2 := by
          calc ∑ i : Fin n, (eGrad u x i)^2
              ≤ ∑ _i : Fin n, (Cu * (1 + ‖x.ofLp‖^mf))^2 :=
                  Finset.sum_le_sum (fun i _ => h_each i)
            _ = n * (Cu * (1 + ‖x.ofLp‖^mf))^2 := by simp [Finset.sum_const]
        calc Real.sqrt (∑ i : Fin n, (eGrad u x i)^2)
            ≤ Real.sqrt (n * (Cu * (1 + ‖x.ofLp‖^mf))^2) := Real.sqrt_le_sqrt h_sum
          _ = Real.sqrt n * |Cu * (1 + ‖x.ofLp‖^mf)| := by
              rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]
          _ = Real.sqrt n * Cu * (1 + ‖x.ofLp‖^mf) := by
              rw [abs_of_nonneg (by positivity)]
              ring

      -- Step 6: Bound ‖∇(Lu)‖ using the lemma from Step 2.
      have h_grad_Lu_bound : Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc u) x i)^2) ≤
          C_Lu * (1 + ‖x.ofLp‖^m_Lu) :=
        hLu_grad_bd x

      have h_one_add_mul :
          (1 + ‖x.ofLp‖^mf) * (1 + ‖x.ofLp‖^m_Lu) ≤ 4 * (1 + ‖x.ofLp‖^(mf + m_Lu)) :=
        polyGrowth_one_add_mul hx_nn hmf hm_Lu
      calc |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i|
          ≤ Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) *
            Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc u) x i)^2) := hCS
        _ ≤ (Real.sqrt n * Cu * (1 + ‖x.ofLp‖^mf)) *
            (C_Lu * (1 + ‖x.ofLp‖^m_Lu)) := by
              apply mul_le_mul h_grad_u_bound h_grad_Lu_bound (Real.sqrt_nonneg _)
              positivity
        _ = (Real.sqrt n * Cu * C_Lu) * ((1 + ‖x.ofLp‖^mf) * (1 + ‖x.ofLp‖^m_Lu)) := by ring
        _ ≤ (Real.sqrt n * Cu * C_Lu) * (4 * (1 + ‖x.ofLp‖^(mf + m_Lu))) := by
              apply mul_le_mul_of_nonneg_left h_one_add_mul (by positivity)
        _ = 4 * (Real.sqrt n * Cu) * C_Lu * (1 + ‖x.ofLp‖^(mf + m_Lu)) := by ring
        _ ≤ Cgrad * (1 + ‖x.ofLp‖^mgrad) := by
              have hnonneg : 0 ≤ (1 + ‖x.ofLp‖^mgrad) := by positivity
              have : 4 * (Real.sqrt n * Cu) * C_Lu * (1 + ‖x.ofLp‖^(mf + m_Lu))
                  = (4 * (Real.sqrt n * Cu) * C_Lu) * (1 + ‖x.ofLp‖^mgrad) := by
                    simp [mgrad, mul_assoc, mul_left_comm, mul_comm]
              -- Absorb the constant into `Cgrad = 4*(√n*Cu)*C_Lu + 1`.
              have hC_le : (4 * (Real.sqrt n * Cu) * C_Lu) ≤ Cgrad := by
                simp [Cgrad]
              simpa [this] using mul_le_mul_of_nonneg_right hC_le hnonneg

    obtain ⟨Cg, mg, hCg, hmg, hg_bd⟩ := h_grad_dot_poly

    -- Part 5: Combine all bounds
    -- bobkovVelocity = I * I' * Lu + ⟨∇u, ∇Lu⟩
    -- |velocity| ≤ |I| · |I'| · |Lu| + |⟨∇u, ∇Lu⟩|
    --           ≤ 1 · B_I' · CLu(1+‖x‖^mLu) + Cg(1+‖x‖^mg)

    set m_final := max mLu mg
    have hm_final : 0 ≤ m_final := le_max_of_le_left hmLu
    -- We need a factor of 4 to account for the two uses of polyGrowth_lift_exponent (each adds factor 2)
    set C_final := 4 * (B_I' * CLu + Cg + 1)

    refine ⟨C_final, m_final, by positivity, hm_final, fun x => ?_⟩
    have hx_nn : 0 ≤ ‖x.ofLp‖ := norm_nonneg _

    simp only [bobkovVelocity]
    set I := gaussianIsoProfile (u x)
    set v := stdNormalQuantile (u x)
    set I' := -v
    set Lu := ouGeneratorEuc u x
    set gradDot := ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i

    have hLu_x : |Lu| ≤ CLu * (1 + ‖x.ofLp‖^mLu) := hLu_bd x
    have hgradDot_x : |gradDot| ≤ Cg * (1 + ‖x.ofLp‖^mg) := hg_bd x

    -- Lift to common exponent using polyGrowth_lift_exponent
    have hLu_m : B_I' * |Lu| ≤ 2 * (B_I' * CLu) * (1 + ‖x.ofLp‖^m_final) := by
      have h1 : B_I' * |Lu| ≤ B_I' * (CLu * (1 + ‖x.ofLp‖^mLu)) := by
        apply mul_le_mul_of_nonneg_left hLu_x (le_of_lt hB_I'_pos)
      have h2 : B_I' * (CLu * (1 + ‖x.ofLp‖^mLu)) = (B_I' * CLu) * (1 + ‖x.ofLp‖^mLu) := by ring
      rw [h2] at h1
      exact polyGrowth_lift_exponent h1 hx_nn (by positivity) hmLu hm_final (le_max_left _ _)

    have hgradDot_m : |gradDot| ≤ 2 * Cg * (1 + ‖x.ofLp‖^m_final) :=
      polyGrowth_lift_exponent hgradDot_x hx_nn (le_of_lt hCg) hmg hm_final (le_max_right _ _)

    -- Triangle inequality
    calc |I * I' * Lu + gradDot| ≤ |I * I' * Lu| + |gradDot| := abs_add_le _ _
      _ = |I| * |I'| * |Lu| + |gradDot| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * B_I' * |Lu| + |gradDot| := by
          gcongr
          · exact hI_bound x
          · simp only [I', abs_neg]; exact hI'_bd x
      _ = B_I' * |Lu| + |gradDot| := by ring
      _ ≤ 2 * (B_I' * CLu) * (1 + ‖x.ofLp‖^m_final) + 2 * Cg * (1 + ‖x.ofLp‖^m_final) := by
          linarith [hLu_m, hgradDot_m]
      _ = 2 * (B_I' * CLu + Cg) * (1 + ‖x.ofLp‖^m_final) := by ring
      _ ≤ C_final * (1 + ‖x.ofLp‖^m_final) := by
          simp only [C_final]
          have h_coef : 2 * (B_I' * CLu + Cg) ≤ 4 * (B_I' * CLu + Cg + 1) :=
            two_mul_le_four_mul_succ _ (by positivity)
          nlinarith [h_coef, one_plus_norm_rpow_nonneg x.ofLp m_final]

  -- Step 4: Combine
  obtain ⟨B, hB_pos, h_wt⟩ := h_weight_bound
  obtain ⟨C_vel, m_vel, hC_vel, hm_vel, h_vel⟩ := h_vel_poly
  use B * C_vel, m_vel, by positivity, hm_vel
  intro x
  calc |bobkovVelocityWeightEuc f t x|
      = |bobkovVelocity f t x| * |bobkovWeightEuc (ornsteinUhlenbeckEuc n t f) x| := by
          rw [bobkovVelocityWeightEuc, abs_mul]
    _ ≤ (C_vel * (1 + ‖x.ofLp‖^m_vel)) * B := by
        apply mul_le_mul (h_vel x) (h_wt x) (abs_nonneg _)
        exact mul_nonneg (le_of_lt hC_vel) (one_plus_norm_rpow_nonneg x.ofLp m_vel)
    _ = B * C_vel * (1 + ‖x.ofLp‖^m_vel) := by ring


end Gaussian
