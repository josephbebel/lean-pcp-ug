import Gaussian.RobustBorell.Slope.PoincareBridge
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounding the time shift `|timeOfSlope L - t|` by the slope error

In Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, the time `t` is
chosen so that the slope `L` (roughly `‖E[∇v_t]‖₂`) is close to `k_t t`. The time-shift step
needs `|t' - t| ≤ min (t/2) (1/2)` for the matching-slope time `t' = timeOfSlope L`.

This file proves that if `L` is close to `k_t t`, then `timeOfSlope L` is close to `t`, with an
explicit Lipschitz constant `2 / k_t t` from the mean value inequality
(`abs_timeOfSlope_sub_le_of_abs_sub_le_half`, `timeOfSlope_shift_small_of_abs_sub_le`). That `L`
is close to `k_t t` is not proved here.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-! ## Basic calculus for `timeOfSlope` -/

lemma hasDerivAt_timeOfSlope {L : ℝ} (hL : L ≠ 0) :
    HasDerivAt timeOfSlope (-(1 / (L * (L ^ 2 + 1)))) L := by
  -- Differentiate `(1/2) * log (1 + 1/(L^2))`.
  have hpow : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (2 * L) L := by
    simpa using (hasDerivAt_pow 2 L)
  have hinv : HasDerivAt (fun x : ℝ => 1 / (x ^ (2 : ℕ))) (-(2 * L) / (L ^ (2 : ℕ)) ^ 2) L := by
    -- `1/(x^2) = (x^2)⁻¹` and differentiate via `inv`.
    have h := hpow.inv (by simpa using pow_ne_zero 2 hL)
    have hfun : (fun x : ℝ => 1 / (x ^ (2 : ℕ))) = (fun x : ℝ => x ^ (2 : ℕ))⁻¹ := by
      funext x
      simp [Pi.inv_apply, one_div]
    rw [hfun]
    exact h
  have hadd :
      HasDerivAt (fun x : ℝ => 1 + 1 / (x ^ (2 : ℕ))) (-(2 * L) / (L ^ (2 : ℕ)) ^ 2) L := by
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 L := hasDerivAt_const L (1 : ℝ)
    have hfun :
        (fun x : ℝ => 1 + 1 / (x ^ (2 : ℕ))) =
          (fun _ : ℝ => (1 : ℝ)) + fun x : ℝ => 1 / (x ^ (2 : ℕ)) := by
      funext x
      simp [Pi.add_apply]
    rw [hfun]
    simpa using h1.add hinv
  have hlog :
      HasDerivAt (fun x : ℝ => Real.log (1 + 1 / (x ^ (2 : ℕ))))
        ((1 + 1 / (L ^ (2 : ℕ)))⁻¹ * (-(2 * L) / (L ^ (2 : ℕ)) ^ 2)) L := by
    -- `Real.hasDerivAt_log` needs a nonzero input; here it is strictly positive.
    have hne : (1 + 1 / (L ^ (2 : ℕ))) ≠ 0 := by
      have hpos : 0 < (1 + 1 / (L ^ (2 : ℕ))) := by
        have hL2 : 0 < (L ^ (2 : ℕ)) := by
          simpa using sq_pos_of_pos (abs_pos.2 hL)
        have : 0 < (1 / (L ^ (2 : ℕ))) := by positivity
        linarith
      exact ne_of_gt hpos
    change HasDerivAt
      (Real.log ∘ fun x : ℝ => 1 + 1 / (x ^ (2 : ℕ)))
      ((1 + 1 / (L ^ (2 : ℕ)))⁻¹ * (-(2 * L) / (L ^ (2 : ℕ)) ^ 2)) L
    exact (Real.hasDerivAt_log hne).comp L hadd
  -- Multiply by `1/2` and simplify.
  have hmul : HasDerivAt timeOfSlope ((1 / 2 : ℝ) * ((1 + 1 / (L ^ (2 : ℕ)))⁻¹ *
        (-(2 * L) / (L ^ (2 : ℕ)) ^ 2))) L := by
    unfold timeOfSlope
    exact hlog.const_mul (1 / 2 : ℝ)
  -- Reduce the derivative to `-(1 / (L * (L^2 + 1)))`.
  have hL2ne : (L ^ (2 : ℕ)) ≠ 0 := by simpa using pow_ne_zero 2 hL
  have heq : (1 / 2 : ℝ) * ((1 + 1 / (L ^ (2 : ℕ)))⁻¹ * (-(2 * L) / (L ^ (2 : ℕ)) ^ 2)) =
      (-(1 / (L * (L ^ 2 + 1)))) := by
    field_simp [hL, hL2ne]
  rwa [heq] at hmul

lemma deriv_timeOfSlope {L : ℝ} (hL : L ≠ 0) :
    deriv timeOfSlope L = (-(1 / (L * (L ^ 2 + 1)))) :=
  (hasDerivAt_timeOfSlope (L := L) hL).deriv

/-! ## Mean-value bound and “small shift” corollary -/

lemma timeOfSlope_k_t (t : ℝ) (ht : 0 < t) : timeOfSlope (k_t t) = t := by
  -- Direct computation from the explicit formulas, using `t > 0` so `k_t t = 1/√(exp(2t)-1)`.
  have hkpos : 0 < k_t t := k_t_pos t ht
  have hkne : k_t t ≠ 0 := hkpos.ne'
  have hDpos : 0 < Real.exp (2 * t) - 1 := exp_two_t_sub_one_pos t ht
  have hDne : Real.exp (2 * t) - 1 ≠ 0 := hDpos.ne'
  have hk : k_t t = 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
    unfold k_t k_t'
    simp [ht.not_ge]
  have hk_sq : (k_t t) ^ 2 = 1 / (Real.exp (2 * t) - 1) := by
    rw [hk]
    have hsqrt_ne : Real.sqrt (Real.exp (2 * t) - 1) ≠ 0 := Real.sqrt_ne_zero'.2 hDpos
    field_simp [pow_two, hsqrt_ne]
    exact (Real.sq_sqrt (le_of_lt hDpos)).symm
  have h_inv_sq : 1 / (k_t t) ^ 2 = Real.exp (2 * t) - 1 := by
    rw [hk_sq]
    field_simp [hDne]
  have h_arg : 1 + 1 / (k_t t) ^ 2 = Real.exp (2 * t) := by
    linarith [h_inv_sq]
  have hlog : Real.log (1 + 1 / (k_t t) ^ 2) = 2 * t := by
    rw [h_arg]
    exact Real.log_exp (2 * t)
  unfold timeOfSlope
  rw [hlog]
  ring

lemma timeOfSlope_le_timeOfSlope_of_le
    {L1 L2 : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hL : L1 ≤ L2) :
    timeOfSlope L2 ≤ timeOfSlope L1 := by
  -- `timeOfSlope` is antitone on `(0,∞)` since `L ↦ 1 + 1/L^2` is antitone.
  have hL1_sq_pos : 0 < L1 ^ 2 := sq_pos_of_pos hL1
  have hL2_sq_pos : 0 < L2 ^ 2 := sq_pos_of_pos hL2
  have hsq : L1 ^ 2 ≤ L2 ^ 2 := by
    have hL1' : 0 ≤ L1 := le_of_lt hL1
    simpa [pow_two] using (mul_self_le_mul_self hL1' hL)
  have h_inv : (1 : ℝ) / (L2 ^ 2) ≤ 1 / (L1 ^ 2) :=
    one_div_le_one_div_of_le hL1_sq_pos hsq
  have h_add : 1 + (1 : ℝ) / (L2 ^ 2) ≤ 1 + 1 / (L1 ^ 2) := by linarith
  have hlog :
      Real.log (1 + (1 : ℝ) / (L2 ^ 2)) ≤ Real.log (1 + 1 / (L1 ^ 2)) :=
    Real.log_le_log (by positivity) h_add
  have := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
  simpa [timeOfSlope, mul_assoc] using this

/-- If `0 < t`, `0 < L` and `|L - k_t t| ≤ k_t t / 2`, then
`|timeOfSlope L - t| ≤ (2 / k_t t) · |L - k_t t|`. -/
lemma abs_timeOfSlope_sub_le_of_abs_sub_le_half
    {t L : ℝ} (ht : 0 < t)
    (hLpos : 0 < L)
    (hclose : |L - k_t t| ≤ (k_t t) / 2) :
    |timeOfSlope L - t| ≤ (2 / (k_t t)) * |L - k_t t| := by
  -- Use MVT on the interval `[(k_t t)/2, (3/2)*(k_t t)]`.
  have hkpos : 0 < k_t t := k_t_pos t ht
  have hkne : k_t t ≠ 0 := hkpos.ne'
  have hL_ne : L ≠ 0 := hLpos.ne'
  have hmid : (k_t t) / 2 ≤ L ∧ L ≤ (3 / 2 : ℝ) * (k_t t) := by
    have h1 : (k_t t) / 2 ≤ L := by
      -- From `|L - k_t t| ≤ (k_t t)/2`, we get `L ≥ k_t t - (k_t t)/2 = (k_t t)/2`.
      have hab : -(k_t t / 2) ≤ L - k_t t := by
        have := neg_abs_le (L - k_t t)
        linarith
      linarith
    have h2 : L ≤ (3 / 2 : ℝ) * (k_t t) := by
      -- From `|L - k_t t| ≤ (k_t t)/2`, we get `L ≤ k_t t + (k_t t)/2 = (3/2)*(k_t t)`.
      have hab : L - k_t t ≤ k_t t / 2 := by
        have := le_abs_self (L - k_t t)
        linarith
      linarith
    exact ⟨h1, h2⟩

  have hk_in : (k_t t) ∈ Set.Icc ((k_t t) / 2) ((3 / 2 : ℝ) * (k_t t)) := by
    refine ⟨?_, ?_⟩
    · linarith
    · nlinarith [hkpos]
  have hL_in : L ∈ Set.Icc ((k_t t) / 2) ((3 / 2 : ℝ) * (k_t t)) := ⟨hmid.1, hmid.2⟩

  -- Bound the derivative on the interval by `2/(k_t t)`.
  have h_deriv_bound :
      ∀ x ∈ Set.Icc ((k_t t) / 2) ((3 / 2 : ℝ) * (k_t t)),
        ‖deriv timeOfSlope x‖ ≤ (2 / (k_t t)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by nlinarith [hkpos]) hx.1
    have hxne : x ≠ 0 := hxpos.ne'
    -- `|deriv| = 1 / (x*(x^2+1)) ≤ 1/x ≤ 2/(k_t t)` since `x ≥ (k_t t)/2`.
    have hderiv :
        ‖deriv timeOfSlope x‖ = (1 / (x * (x ^ 2 + 1))) := by
      have hdeq : deriv timeOfSlope x = (-(1 / (x * (x ^ 2 + 1)))) := deriv_timeOfSlope (L := x) hxne
      rw [hdeq, Real.norm_eq_abs, abs_neg]
      have harg_pos : 0 < 1 / (x * (x ^ 2 + 1)) := by positivity
      exact abs_of_pos harg_pos
    rw [hderiv]
    have h1 : (1 / (x * (x ^ 2 + 1))) ≤ (1 / x) := by
      have hx0 : 0 < x := hxpos
      have hx2 : 1 ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg x]
      have hx_mul : x ≤ x * (x ^ 2 + 1) := by
        have : 1 ≤ x ^ 2 + 1 := hx2
        nlinarith [mul_le_mul_of_nonneg_left this hx0.le]
      have hx_mul_pos : 0 < x * (x ^ 2 + 1) := by positivity
      -- Invert inequality `x ≤ x*(x^2+1)`.
      exact one_div_le_one_div_of_le hx0 hx_mul
    have h2 : (1 / x) ≤ (2 / (k_t t)) := by
      -- from `x ≥ (k_t t)/2`
      have hx_ge : (k_t t) / 2 ≤ x := hx.1
      have hk2_pos : 0 < (k_t t) / 2 := by linarith
      have hle : (1 / x) ≤ 1 / ((k_t t) / 2) :=
        one_div_le_one_div_of_le hk2_pos hx_ge
      calc 1 / x ≤ 1 / ((k_t t) / 2) := hle
        _ = 2 / (k_t t) := by field_simp
    exact le_trans h1 h2

  -- Apply the mean value inequality with `x = k_t t` and `y = L`.
  have h_mvt :
      ‖timeOfSlope L - timeOfSlope (k_t t)‖ ≤ (2 / (k_t t)) * ‖L - k_t t‖ := by
    -- `timeOfSlope` is differentiable at all nonzero points, in particular on our positive interval.
    have hdiff :
        ∀ x ∈ Set.Icc ((k_t t) / 2) ((3 / 2 : ℝ) * (k_t t)), DifferentiableAt ℝ timeOfSlope x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le (by nlinarith [hkpos]) hx.1
      exact (hasDerivAt_timeOfSlope (L := x) hxpos.ne').differentiableAt
    have hconv : Convex ℝ (Set.Icc ((k_t t) / 2) ((3 / 2 : ℝ) * (k_t t))) := convex_Icc _ _
    exact hconv.norm_image_sub_le_of_norm_deriv_le hdiff h_deriv_bound hk_in hL_in

  have ht_inv : timeOfSlope (k_t t) = t := timeOfSlope_k_t (t := t) ht

  have : |timeOfSlope L - t| ≤ (2 / (k_t t)) * |L - k_t t| := by
    simpa [Real.norm_eq_abs, ht_inv] using h_mvt
  exact this

/-- If `0 < t`, `0 < L` and `|L - k_t t| ≤ (k_t t / 2) · min (t/2) (1/2)`, then the time shift
satisfies `|timeOfSlope L - t| ≤ min (t/2) (1/2)`. -/
lemma timeOfSlope_shift_small_of_abs_sub_le
    {t L : ℝ} (ht : 0 < t)
    (hLpos : 0 < L)
    (hclose : |L - k_t t| ≤ (k_t t) / 2 * min (t / 2) (1 / 2)) :
    |timeOfSlope L - t| ≤ min (t / 2) (1 / 2) := by
  have hkpos : 0 < k_t t := k_t_pos t ht
  have hclose' : |L - k_t t| ≤ (k_t t) / 2 := by
    have : min (t / 2) (1 / 2) ≤ 1 / 2 := by exact min_le_right _ _
    have hk : 0 ≤ (k_t t) / 2 := by nlinarith [hkpos]
    have hmul := mul_le_mul_of_nonneg_left this hk
    have h1 : (k_t t) / 2 * min (t / 2) (1 / 2) ≤ (k_t t) / 2 * (1 / 2 : ℝ) := by
      simpa [mul_assoc] using hmul
    have h2 : (k_t t) / 2 * (1 / 2 : ℝ) ≤ (k_t t) / 2 := by nlinarith [hk]
    exact le_trans hclose (le_trans h1 h2)
  have hbound :=
    abs_timeOfSlope_sub_le_of_abs_sub_le_half (t := t) (L := L) ht hLpos hclose'
  -- Use the stronger hypothesis to absorb the prefactor.
  have hkne : k_t t ≠ 0 := hkpos.ne'
  calc
    |timeOfSlope L - t| ≤ (2 / (k_t t)) * |L - k_t t| := hbound
    _ ≤ (2 / (k_t t)) * ((k_t t) / 2 * min (t / 2) (1 / 2)) := by gcongr
    _ = min (t / 2) (1 / 2) := by
      field_simp [hkne]

end

end Gaussian.RobustBorell
