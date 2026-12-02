import UniqueGames.EldanMoshkovitz.Polynomial.Lipschitz
import UniqueGames.EldanMoshkovitz.AnalyticSpecs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar radial argument estimate in §6.3

§6.3 of Eldan–Moshkovitz (ECCC TR20-093) compares the two arguments of `h` in the residual
term.  After the common `Γ₁` and the radial scale are factored out, the algebraic estimate needed
is

```text
|sqrt (1 - θ₁²) / sqrt (1 + u²) - 1| ≤ θ₁² + u²,
```

where later `u = Γ₁ / |Γ₃|`.  This file proves that inequality (`abs_sqrt_ratio_sub_one_le`),
its rescaled form for the two radial arguments (`abs_radial_argument_sub_le`), and the resulting
bound (24) on the difference of a polynomial at the two arguments
(`abs_eval_radial_argument_sub_le`).  It also defines the radial polynomial model
`x ↦ p(x_i √n / |x|)` of §6.3 and proves that it is `0`-homogeneous.
-/

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## The radial polynomial model -/

/-- The radial polynomial model `x ↦ p(x_i √n / |x|)` of §6.3.  At the origin the quotient takes
its Lean value (zero), so the definition is total; Gaussian and sphere statements use that the
origin is a null set. -/
def radialPolynomialFunction {n : ℕ} (p : Polynomial ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  p.eval (x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x))

lemma radial_dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma radial_dotProduct_smul_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i, c * x i * (c * x i)) = ∑ i, c ^ 2 * (x i * x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = c ^ 2 * ∑ i, x i * x i := by
      rw [Finset.mul_sum]

lemma radialPolynomialArgument_smul {n : ℕ} (c : ℝ) (hc : 0 < c)
    (i : Fin n) (x : Fin n → ℝ) :
    (c • x) i * Real.sqrt (n : ℝ) /
        Real.sqrt ((c • x) ⬝ᵥ (c • x)) =
      x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x) := by
  rw [radial_dotProduct_smul_smul]
  have hsqrt : Real.sqrt (c ^ 2 * (x ⬝ᵥ x)) =
      c * Real.sqrt (x ⬝ᵥ x) := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc]
  rw [hsqrt]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hzero : Real.sqrt (x ⬝ᵥ x) = 0
  · simp [hzero]
  · field_simp

/-- The radial model is `0`-homogeneous, the first structural property used when §6.3 replaces
an arbitrary source by a one-variable radial polynomial. -/
lemma radialPolynomialFunction_isZeroHomogeneous {n : ℕ} (p : Polynomial ℝ) (i : Fin n) :
    IsZeroHomogeneous (radialPolynomialFunction p i) := by
  intro c hc x
  unfold radialPolynomialFunction
  rw [radialPolynomialArgument_smul c hc i x]

lemma radialPolynomialFunction_on_unit {n : ℕ} (p : Polynomial ℝ) (i : Fin n)
    {x : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) :
    radialPolynomialFunction p i x = p.eval (x i * Real.sqrt (n : ℝ)) := by
  unfold radialPolynomialFunction
  rw [hx, Real.sqrt_one, div_one]

/-- The two presentations of the radial argument used in §6.3 agree:
`x_i √n / |x| = x_i / √(|x|²/n)`.  The residual estimates use the second form. -/
lemma radialPolynomialArgument_eq_div {n : ℕ} (hn : 0 < n)
    (i : Fin n) (x : Fin n → ℝ) :
    x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x) =
      x i / Real.sqrt ((x ⬝ᵥ x) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdot : 0 ≤ x ⬝ᵥ x := radial_dotProduct_self_nonneg x
  have hsqrtN : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hsqrt : Real.sqrt ((x ⬝ᵥ x) / (n : ℝ)) =
      Real.sqrt (x ⬝ᵥ x) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (by positivity)]
  by_cases hz : Real.sqrt (x ⬝ᵥ x) = 0
  · simp [hz]
  · rw [hsqrt]
    field_simp

lemma radialPolynomialFunction_eq_div {n : ℕ} (hn : 0 < n)
    (p : Polynomial ℝ) (i : Fin n) (x : Fin n → ℝ) :
    radialPolynomialFunction p i x =
      p.eval (x i / Real.sqrt ((x ⬝ᵥ x) / (n : ℝ))) := by
  unfold radialPolynomialFunction
  rw [radialPolynomialArgument_eq_div hn i x]

/-- The dimensionless radial loss `|√(1 - θ²) / √(1 + u²) - 1| ≤ θ² + u²` for `θ² ≤ 1`, used
before the polynomial Lipschitz estimate (24). -/
theorem abs_sqrt_ratio_sub_one_le {θ u : ℝ} (hθ : θ ^ 2 ≤ 1) :
    |Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + u ^ 2) - 1| ≤ θ ^ 2 + u ^ 2 := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  have hrad : 0 ≤ 1 - θ ^ 2 := by linarith
  let a : ℝ := Real.sqrt (1 - θ ^ 2)
  let b : ℝ := Real.sqrt (1 + u ^ 2)
  have ha0 : 0 ≤ a := by
    exact Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = 1 - θ ^ 2 := by
    dsimp [a]
    exact Real.sq_sqrt hrad
  have ha1 : a ≤ 1 := by
    nlinarith [ha_sq]
  have hb0 : 0 ≤ b := by
    exact Real.sqrt_nonneg _
  have hb_sq : b ^ 2 = 1 + u ^ 2 := by
    dsimp [b]
    exact Real.sq_sqrt (by linarith)
  have hb1 : 1 ≤ b := by
    nlinarith [hb_sq]
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hratio : a / b ≤ 1 := by
    apply (div_le_iff₀ hbpos).2
    linarith
  have hratio_abs : |a / b - 1| = 1 - a / b := by
    rw [abs_of_nonpos (sub_nonpos.mpr hratio)]
    ring
  have ha_loss : 1 - a ≤ θ ^ 2 := by
    have hprod : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
    nlinarith [ha_sq, hprod]
  have hb_inv_le : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hb_inv_nonneg : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0
  have hb_loss_nonneg : 0 ≤ 1 - b⁻¹ := by linarith
  have hb_loss : 1 - b⁻¹ ≤ u ^ 2 := by
    have hfactor : 1 - b⁻¹ = (b - 1) / b := by
      field_simp [ne_of_gt hbpos]
    have hquot : b⁻¹ ≤ b + 1 := by linarith
    have hmul : (b - 1) / b ≤ (b - 1) * (b + 1) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hquot (by linarith)
    rw [hfactor]
    calc
      (b - 1) / b ≤ (b - 1) * (b + 1) := hmul
      _ = u ^ 2 := by nlinarith [hb_sq]
  have hsplit : 1 - a / b = (1 - a) + a * (1 - b⁻¹) := by
    field_simp [ne_of_gt hbpos]
    ring
  rw [show Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + u ^ 2) - 1 = a / b - 1 by
    rfl, hratio_abs, hsplit]
  calc
    (1 - a) + a * (1 - b⁻¹) ≤ θ ^ 2 + a * (1 - b⁻¹) :=
      add_le_add_left ha_loss _
    _ ≤ θ ^ 2 + (1 - b⁻¹) := by
      simpa using (mul_le_mul_of_nonneg_right ha1 hb_loss_nonneg)
    _ ≤ θ ^ 2 + u ^ 2 := add_le_add_right hb_loss (θ ^ 2)

/-- The difference of the two radial arguments in the residual terms of §6.3, with the paper's
`√((·) / n)` normalization:
`|√(1 - θ²) a / √((a² + r²)/n) - a / √(r²/n)| ≤ (√n |a| / r)(θ² + (a/r)²)` for `r > 0`, `θ² ≤ 1`. -/
theorem abs_radial_argument_sub_le {n : ℕ} (hn : 0 < n) {θ a r : ℝ} (hr : 0 < r)
    (hθ : θ ^ 2 ≤ 1) :
    |Real.sqrt (1 - θ ^ 2) * a / Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)) -
        a / Real.sqrt (r ^ 2 / (n : ℝ))| ≤
      Real.sqrt (n : ℝ) * |a| / r * (θ ^ 2 + (a / r) ^ 2) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hsum : a ^ 2 + r ^ 2 = r ^ 2 * (1 + (a / r) ^ 2) := by
    field_simp [ne_of_gt hr]
    ring
  have hsqrt_sum : Real.sqrt (a ^ 2 + r ^ 2) =
      r * Real.sqrt (1 + (a / r) ^ 2) := by
    rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hden_sum : Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)) =
      Real.sqrt (a ^ 2 + r ^ 2) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (add_nonneg (sq_nonneg a) (sq_nonneg r)) _
  have hden_r : Real.sqrt (r ^ 2 / (n : ℝ)) =
      Real.sqrt (r ^ 2) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (sq_nonneg r) _
  have hratio_pos : 0 < Real.sqrt (1 + (a / r) ^ 2) := by
    apply Real.sqrt_pos.2
    positivity
  have harg :
      Real.sqrt (1 - θ ^ 2) * a / Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)) -
          a / Real.sqrt (r ^ 2 / (n : ℝ)) =
        Real.sqrt (n : ℝ) * (a / r) *
          (Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2) - 1) := by
    rw [hden_sum, hden_r, hsqrt_sum, Real.sqrt_sq hr.le]
    field_simp [ne_of_gt hnsqrtpos, ne_of_gt hr, ne_of_gt hratio_pos]
  calc
    |Real.sqrt (1 - θ ^ 2) * a / Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)) -
          a / Real.sqrt (r ^ 2 / (n : ℝ))| =
        |Real.sqrt (n : ℝ) * (a / r) *
          (Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2) - 1)| :=
      congrArg abs harg
    _ = Real.sqrt (n : ℝ) * |a| / r *
          |Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2) - 1| := by
      rw [abs_mul, abs_mul, abs_of_pos hnsqrtpos, abs_div, abs_of_pos hr]
      ring
    _ ≤ Real.sqrt (n : ℝ) * |a| / r * (θ ^ 2 + (a / r) ^ 2) := by
      exact mul_le_mul_of_nonneg_left (abs_sqrt_ratio_sub_one_le hθ) (by positivity)

/-- Equation (24) at the two radial arguments occurring in `T_res` and `T'_res`: the difference of
`p` at the two arguments is at most `absCoeffSum p · deg p · (1 + |a / √(r²/n)|)^{deg p}` times
the bound of `abs_radial_argument_sub_le`.  The base of the power is the unperturbed argument
`a / √(r²/n)`. -/
theorem abs_eval_radial_argument_sub_le (p : Polynomial ℝ) {n : ℕ} (hn : 0 < n)
    {θ a r : ℝ} (hr : 0 < r) (hθ : θ ^ 2 ≤ 1) :
    |p.eval (Real.sqrt (1 - θ ^ 2) * a /
        Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))) -
      p.eval (a / Real.sqrt (r ^ 2 / (n : ℝ)))| ≤
      absCoeffSum p * (p.natDegree : ℝ) *
          (1 + |a / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree *
        (Real.sqrt (n : ℝ) * |a| / r * (θ ^ 2 + (a / r) ^ 2)) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hsum : a ^ 2 + r ^ 2 = r ^ 2 * (1 + (a / r) ^ 2) := by
    field_simp [ne_of_gt hr]
    ring
  have hsqrt_sum : Real.sqrt (a ^ 2 + r ^ 2) =
      r * Real.sqrt (1 + (a / r) ^ 2) := by
    rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hden_sum : Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)) =
      Real.sqrt (a ^ 2 + r ^ 2) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (add_nonneg (sq_nonneg a) (sq_nonneg r)) _
  have hden_r : Real.sqrt (r ^ 2 / (n : ℝ)) =
      Real.sqrt (r ^ 2) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (sq_nonneg r) _
  have hratio_pos : 0 < Real.sqrt (1 + (a / r) ^ 2) := by
    apply Real.sqrt_pos.2
    positivity
  have htheta_nonneg : 0 ≤ 1 - θ ^ 2 := by linarith
  have htheta_sqrt_nonneg : 0 ≤ Real.sqrt (1 - θ ^ 2) := Real.sqrt_nonneg _
  have htheta_sqrt_le_one : Real.sqrt (1 - θ ^ 2) ≤ 1 := by
    have hsquare : (Real.sqrt (1 - θ ^ 2)) ^ 2 = 1 - θ ^ 2 :=
      Real.sq_sqrt htheta_nonneg
    nlinarith
  have hratio_ge_one : 1 ≤ Real.sqrt (1 + (a / r) ^ 2) := by
    have hsquare : (Real.sqrt (1 + (a / r) ^ 2)) ^ 2 = 1 + (a / r) ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hratio_nonneg :
      0 ≤ Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2) :=
    div_nonneg htheta_sqrt_nonneg (le_of_lt hratio_pos)
  have hratio_le :
      Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hratio_pos).2
    linarith
  have hy :
      Real.sqrt (1 - θ ^ 2) * a / Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)) =
        Real.sqrt (n : ℝ) * (a / r) *
          (Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2)) := by
    rw [hden_sum, hsqrt_sum]
    field_simp [ne_of_gt hnsqrtpos, ne_of_gt hr, ne_of_gt hratio_pos]
  have hx :
      a / Real.sqrt (r ^ 2 / (n : ℝ)) = Real.sqrt (n : ℝ) * (a / r) := by
    rw [hden_r, Real.sqrt_sq hr.le]
    field_simp [ne_of_gt hnsqrtpos, ne_of_gt hr]
  have hendpoint :
      |Real.sqrt (1 - θ ^ 2) * a /
          Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))| ≤
        |a / Real.sqrt (r ^ 2 / (n : ℝ))| := by
    calc
      |Real.sqrt (1 - θ ^ 2) * a /
          Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))| =
          |Real.sqrt (n : ℝ) * (a / r) *
            (Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2))| := by
        rw [hy]
      _ = |Real.sqrt (n : ℝ) * (a / r)| *
          |Real.sqrt (1 - θ ^ 2) / Real.sqrt (1 + (a / r) ^ 2)| := by
        rw [abs_mul]
      _ ≤ |Real.sqrt (n : ℝ) * (a / r)| * 1 := by
        exact mul_le_mul_of_nonneg_left
          (by simpa [abs_of_nonneg hratio_nonneg] using hratio_le) (abs_nonneg _)
      _ = |Real.sqrt (n : ℝ) * (a / r)| := by ring
      _ = |a / Real.sqrt (r ^ 2 / (n : ℝ))| := by rw [hx]
  have hmax :
      max
          |Real.sqrt (1 - θ ^ 2) * a /
            Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))|
          |a / Real.sqrt (r ^ 2 / (n : ℝ))| =
        |a / Real.sqrt (r ^ 2 / (n : ℝ))| :=
    max_eq_right hendpoint
  have hpoly := abs_eval_sub_eval_le p
    (Real.sqrt (1 - θ ^ 2) * a /
      Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)))
    (a / Real.sqrt (r ^ 2 / (n : ℝ)))
  rw [hmax] at hpoly
  have hfactor :
      0 ≤ absCoeffSum p * (p.natDegree : ℝ) *
        (1 + |a / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree := by
    exact mul_nonneg
      (mul_nonneg (absCoeffSum_nonneg p) (Nat.cast_nonneg _))
      (pow_nonneg (by positivity) _)
  calc
    |p.eval (Real.sqrt (1 - θ ^ 2) * a /
        Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))) -
      p.eval (a / Real.sqrt (r ^ 2 / (n : ℝ)))| ≤
        absCoeffSum p * (p.natDegree : ℝ) *
          (1 + |a / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree *
            |Real.sqrt (1 - θ ^ 2) * a /
              Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ)) -
              a / Real.sqrt (r ^ 2 / (n : ℝ))| := hpoly
    _ ≤ absCoeffSum p * (p.natDegree : ℝ) *
          (1 + |a / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ p.natDegree *
        (Real.sqrt (n : ℝ) * |a| / r * (θ ^ 2 + (a / r) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (abs_radial_argument_sub_le hn hr hθ) hfactor

end

end UniqueGames.EldanMoshkovitz
