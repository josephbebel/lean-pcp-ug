import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.J.Range
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! # Coefficient algebra and the chain rule along the `R_t` path

Elementary inequalities for `a² + b² - 2ρab` with `0 < ρ < 1` (for instance
`(1 - ρ)(a² + b²) ≤ a² + b² - 2ρ^k ab`), differentiability of `borellJ` in each argument, and
the chain rule for `s ↦ J(P_s f(x), P_s g(y))`. -/

/-- `a² + b² ≥ 2ab`, from `(a - b)² ≥ 0`. -/
lemma sq_add_sq_ge_two_mul (a b : ℝ) : a^2 + b^2 ≥ 2 * a * b := by
  have h : (a - b)^2 ≥ 0 := sq_nonneg _
  calc a^2 + b^2 = (a - b)^2 + 2 * a * b := by ring
    _ ≥ 0 + 2 * a * b := by linarith
    _ = 2 * a * b := by ring

/-- For `0 < ρ < 1`: `(1 - ρ)(a² + b²) ≤ a² + b² - 2ρab`. -/
lemma correlated_coeff_bound (a b ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (1 - ρ) * (a^2 + b^2) ≤ a^2 + b^2 - 2 * ρ * a * b := by
  have hρ_pos : 0 < ρ := hρ.1
  -- Rearrange: need ρ(a² + b²) ≥ 2ρab, i.e., a² + b² ≥ 2ab (when ρ > 0)
  have h1 : a^2 + b^2 ≥ 2 * a * b := sq_add_sq_ge_two_mul a b
  have h2 : ρ * (a^2 + b^2) ≥ ρ * (2 * a * b) := by
    apply mul_le_mul_of_nonneg_left h1 (le_of_lt hρ_pos)
  calc (1 - ρ) * (a^2 + b^2)
      = a^2 + b^2 - ρ * (a^2 + b^2) := by ring
    _ ≤ a^2 + b^2 - ρ * (2 * a * b) := by linarith
    _ = a^2 + b^2 - 2 * ρ * a * b := by ring

/-- For `0 < ρ < 1`: `a² + b² ≤ (a² + b² - 2ρab) / (1 - ρ)`. -/
lemma coeff_bound_div (a b ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    a^2 + b^2 ≤ (a^2 + b^2 - 2 * ρ * a * b) / (1 - ρ) := by
  have h1_minus_ρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  rw [le_div_iff₀' h1_minus_ρ_pos]
  exact correlated_coeff_bound a b ρ hρ

/-- For `0 < ρ < 1` and `k ≥ 1`, `ρ^k ≤ ρ`. -/
lemma pow_le_self_of_lt_one {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ρ^k ≤ ρ := by
  cases k with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp
    | succ m ih =>
      calc ρ^(m + 2) = ρ^(m + 1) * ρ := by ring
        _ ≤ ρ * ρ := by
          apply mul_le_mul_of_nonneg_right
          · exact ih (by omega)
          · exact le_of_lt hρ_pos
        _ ≤ 1 * ρ := by
          apply mul_le_mul_of_nonneg_right (le_of_lt hρ_lt) (le_of_lt hρ_pos)
        _ = ρ := by ring

/-- For `0 < ρ < 1` and `k ≥ 1`, `1 - ρ ≤ 1 - ρ^k`. -/
lemma one_minus_pow_ge (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (k : ℕ) (hk : 1 ≤ k) :
    1 - ρ ≤ 1 - ρ^k := by
  have h := pow_le_self_of_lt_one hρ.1 hρ.2 hk
  linarith

/-- For `0 < ρ ≤ 1`, `a² + b² - 2ρab ≥ 0`: when `ab ≥ 0` it is at least `(a - b)²`, and when
`ab < 0` it exceeds `a² + b²`. -/
lemma correlated_numerator_nonneg (a b ρ : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1) :
    0 ≤ a^2 + b^2 - 2 * ρ * a * b := by
  by_cases hab : a * b ≥ 0
  · -- When ab ≥ 0: a² + b² - 2ρab ≥ a² + b² - 2ab = (a-b)² ≥ 0
    have h1 : 2 * ρ * a * b ≤ 2 * a * b := by
      calc 2 * ρ * a * b = 2 * ρ * (a * b) := by ring
        _ ≤ 2 * 1 * (a * b) := by
          apply mul_le_mul_of_nonneg_right _ hab
          exact mul_le_mul_of_nonneg_left hρ.2 (by norm_num : (0:ℝ) ≤ 2)
        _ = 2 * a * b := by ring
    have h2 : a^2 + b^2 - 2 * a * b ≥ 0 := by nlinarith [sq_nonneg (a - b)]
    linarith
  · -- When ab < 0: -2ρab > 0, so a² + b² - 2ρab > a² + b² ≥ 0
    push Not at hab
    have h1 : 2 * ρ * a * b < 0 := by
      have : ρ * (a * b) < 0 := mul_neg_of_pos_of_neg hρ.1 hab
      linarith
    have h2 : a^2 + b^2 ≥ 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    linarith

/-- For `0 < ρ < 1` and `k ≥ 1`: `a² + b² ≤ (a² + b² - 2ρ^k ab) / (1 - ρ)`.

Apply `coeff_bound_div` with `ρ^k` to get `a² + b² ≤ (a² + b² - 2ρ^k ab)/(1 - ρ^k)`; the
numerator is nonnegative and `1 - ρ ≤ 1 - ρ^k`, so the denominator can be replaced by `1 - ρ`. -/
lemma coeff_bound_pow_div (a b ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (k : ℕ) (hk : 1 ≤ k) :
    a^2 + b^2 ≤ (a^2 + b^2 - 2 * ρ^k * a * b) / (1 - ρ) := by
  have h1_minus_ρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have hρk_pos : 0 < ρ^k := pow_pos hρ.1 k
  have hρk_lt_one : ρ^k < 1 := by
    calc ρ^k ≤ ρ := pow_le_self_of_lt_one hρ.1 hρ.2 hk
      _ < 1 := hρ.2
  have hρk : 0 < ρ^k ∧ ρ^k < 1 := ⟨hρk_pos, hρk_lt_one⟩
  have h1_minus_ρk_pos : 0 < 1 - ρ^k := by linarith [hρk_lt_one]

  -- Step 1: Apply coeff_bound_div with ρ^k
  have h_step1 : a^2 + b^2 ≤ (a^2 + b^2 - 2 * ρ^k * a * b) / (1 - ρ^k) :=
    coeff_bound_div a b (ρ^k) hρk

  -- Step 2: The numerator is nonnegative
  have h_num_nonneg : 0 ≤ a^2 + b^2 - 2 * ρ^k * a * b :=
    correlated_numerator_nonneg a b (ρ^k) ⟨hρk_pos, le_of_lt hρk_lt_one⟩

  -- Step 3: `1 - ρ ≤ 1 - ρ^k`, since `ρ^k ≤ ρ`
  have h_denom : 1 - ρ ≤ 1 - ρ^k := one_minus_pow_ge ρ hρ k hk

  -- Step 4: `X/(1-ρ^k) ≤ X/(1-ρ)` for `X ≥ 0` and `0 < 1-ρ ≤ 1-ρ^k`
  calc a^2 + b^2
      ≤ (a^2 + b^2 - 2 * ρ^k * a * b) / (1 - ρ^k) := h_step1
    _ ≤ (a^2 + b^2 - 2 * ρ^k * a * b) / (1 - ρ) := by
        apply div_le_div_of_nonneg_left h_num_nonneg h1_minus_ρ_pos h_denom

/-- `borellJ` is differentiable in its first argument at points of `(0, 1)²`, for `|ρ| < 1`. -/
lemma borellJ_differentiableAt_x (x y ρ : ℝ) (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    DifferentiableAt ℝ (fun u => borellJ u y ρ) x :=
  (borellJ_hasDerivAt_x x y ρ hρ hx hy).differentiableAt

/-- `borellJ` is differentiable in its second argument at points of `(0, 1)²`, for `|ρ| < 1`. -/
lemma borellJ_differentiableAt_y (x y ρ : ℝ) (hρ : |ρ| < 1)
      (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
      DifferentiableAt ℝ (fun v => borellJ x v ρ) y :=
    (borellJ_hasDerivAt_y x y ρ hρ hx hy).differentiableAt

/-! ### The chain rule for `s ↦ J(P_s f(x), P_s g(y))` -/

section R_t_deriv_helpers

variable {n : ℕ}

/-- Chain rule for `s ↦ borellJ(P_s f(x), P_s g(y))` at `s > 0`, when `P_s f(x)` and
`P_s g(y)` lie in `(0, 1)`:

  `d/ds J(P_s f(x), P_s g(y)) = ∂J/∂u · d/ds P_s f(x) + ∂J/∂v · d/ds P_s g(y)`.
-/
lemma hasDerivAt_borellJ_ornsteinUhlenbeck
    (f g : (Fin n → ℝ) → ℝ) (s ρ : ℝ) (x y : Fin n → ℝ)
    (hρ_abs : |ρ| < 1)
    (hPf_s : 0 < ornsteinUhlenbeck' n s f x ∧ ornsteinUhlenbeck' n s f x < 1)
    (hPg_s : 0 < ornsteinUhlenbeck' n s g y ∧ ornsteinUhlenbeck' n s g y < 1)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 1)
    (hs : 0 < s)
    (hf_smooth : ContDiff ℝ 3 f) (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i z, ‖gradient' f z i‖ ≤ C * (1 + ‖z‖^m))
    (hg_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i z, ‖gradient' g z i‖ ≤ C * (1 + ‖z‖^m)) :
    let u₀ := ornsteinUhlenbeck' n s f x
    let v₀ := ornsteinUhlenbeck' n s g y
    let dx := deriv (fun u => borellJ u v₀ ρ) u₀
    let dy := deriv (fun v => borellJ u₀ v ρ) v₀
    let du := deriv (fun s' => ornsteinUhlenbeck' n s' f x) s
    let dv := deriv (fun s' => ornsteinUhlenbeck' n s' g y) s
    HasDerivAt (fun s' => borellJ (ornsteinUhlenbeck' n s' f x) (ornsteinUhlenbeck' n s' g y) ρ)
               (dx * du + dy * dv) s := by
  intro u₀ v₀ dx dy du dv
  -- Get the derivative of borellJ with respect to each argument
  have hJ_x := borellJ_hasDerivAt_x u₀ v₀ ρ hρ_abs hPf_s hPg_s
  have hJ_y := borellJ_hasDerivAt_y u₀ v₀ ρ hρ_abs hPf_s hPg_s
  -- Get the time derivatives of P_s f and P_s g
  have hPf_deriv := ornsteinUhlenbeck'_hasDerivAt_t f s x hf hs hf_smooth hf_grad
  have hPg_deriv := ornsteinUhlenbeck'_hasDerivAt_t g s y hg hs hg_smooth hg_grad
  -- Build the pair function s ↦ (P_s f, P_s g)
  have h_pair : HasDerivAt (fun s' => (ornsteinUhlenbeck' n s' f x, ornsteinUhlenbeck' n s' g y))
                           (du, dv) s := by
    convert hPf_deriv.prodMk hPg_deriv using 2
    · exact hPf_deriv.deriv
    · exact hPg_deriv.deriv
  -- Construct the Fréchet derivative L of borellJ at (u₀, v₀)
  let L : ℝ × ℝ →L[ℝ] ℝ := dx • ContinuousLinearMap.fst ℝ ℝ ℝ +
                            dy • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h_J_fderiv : HasFDerivAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) L (u₀, v₀) := by
    have hdx : dx = stdNormalCDF ((stdNormalQuantile v₀ - ρ * stdNormalQuantile u₀) /
                                   Real.sqrt (1 - ρ^2)) := by
      simpa [dx] using (borellJ_partial_x u₀ v₀ ρ hρ_abs hPf_s hPg_s)
    have hdy : dy = stdNormalCDF ((stdNormalQuantile u₀ - ρ * stdNormalQuantile v₀) /
                                   Real.sqrt (1 - ρ^2)) := by
      simpa [dy] using (borellJ_partial_y u₀ v₀ ρ hρ_abs hPf_s hPg_s)
    simpa [L, hdx, hdy] using (borellJ_hasFDerivAt u₀ v₀ ρ hρ_abs hPf_s hPg_s)
  -- Compose using chain rule
  have h_L_apply : L (du, dv) = dx * du + dy * dv := by
    simp only [L, add_apply, smul_apply,
               ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [← h_L_apply]
  exact h_J_fderiv.comp_hasDerivAt s h_pair


end R_t_deriv_helpers

end Gaussian
