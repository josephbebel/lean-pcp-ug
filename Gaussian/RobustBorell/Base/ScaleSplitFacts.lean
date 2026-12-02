import Gaussian.RobustBorell.CdfAffine.Facts

/-!
# Elementary inequalities for the deficit scale

Small real inequalities about `δ / sqrt(1 - ρ)` and its powers for `0 < ρ < 1`, and the trivial
bounds `‖f - cdfAffine 0 0‖₁ ≤ A * x^p` (and `≤ δ + A * x^p`) when the right-hand side is at least
one, for `[0,1]`-valued `f`.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

lemma sqrt_one_sub_pos {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : 0 < Real.sqrt (1 - ρ) := by
  apply Real.sqrt_pos.2
  linarith [hρ.2]

lemma sqrt_one_sub_lt_one {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : Real.sqrt (1 - ρ) < 1 := by
  have hnonneg : 0 ≤ 1 - ρ := by linarith [hρ.2]
  nlinarith [Real.sq_sqrt hnonneg, hρ.1]

lemma self_le_div_sqrt_one_sub {ρ δ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 ≤ δ) :
    δ ≤ δ / Real.sqrt (1 - ρ) := by
  have hsqrt_pos := sqrt_one_sub_pos hρ
  have hsqrt_lt := sqrt_one_sub_lt_one hρ
  refine (le_div_iff₀ hsqrt_pos).2 ?_
  have hsqrt_le_one : Real.sqrt (1 - ρ) ≤ 1 := le_of_lt hsqrt_lt
  have hmul_le : δ * Real.sqrt (1 - ρ) ≤ δ * 1 := by
    exact mul_le_mul_of_nonneg_left hsqrt_le_one hδ
  simpa using hmul_le

lemma self_le_two_mul_div_sqrt_one_sub {ρ δ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 ≤ δ) :
    δ ≤ (2 * δ) / Real.sqrt (1 - ρ) := by
  have hstep : δ ≤ 2 * δ := by nlinarith
  exact le_trans hstep (self_le_div_sqrt_one_sub hρ (by nlinarith : 0 ≤ 2 * δ))

lemma div_sqrt_one_sub_le_of_le {ρ x y : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (hxy : x ≤ y) :
    x / Real.sqrt (1 - ρ) ≤ y / Real.sqrt (1 - ρ) := by
  have hsqrt_pos := sqrt_one_sub_pos hρ
  exact div_le_div_of_nonneg_right hxy hsqrt_pos.le

lemma rpow_div_sqrt_one_sub_le_of_le {ρ x y p : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) :
    (x / Real.sqrt (1 - ρ)) ^ p ≤ (y / Real.sqrt (1 - ρ)) ^ p := by
  have hsqrt_pos := sqrt_one_sub_pos hρ
  have hdiv_le := div_sqrt_one_sub_le_of_le hρ hxy
  exact Real.rpow_le_rpow
    (by exact div_nonneg hx hsqrt_pos.le)
    hdiv_le hp

lemma rpow_antitone_of_pos_le_one {x p q : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hpq : p ≤ q) :
    x ^ q ≤ x ^ p := by
  simpa using Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq

lemma one_le_mul_rpow_of_one_le {A x p : ℝ}
    (hA : 1 ≤ A) (hx : 1 ≤ x) (hp : 0 ≤ p) :
    1 ≤ A * x ^ p := by
  have hpow : 1 ≤ x ^ p := by
    simpa using Real.one_le_rpow hx hp
  have hA_nonneg : 0 ≤ A := by linarith
  have hmul :
      (1 : ℝ) * (1 : ℝ) ≤ A * x ^ p :=
    mul_le_mul hA hpow (by norm_num) hA_nonneg
  simpa using hmul

lemma one_le_add_mul_rpow_of_pos_of_one_le {δ A x p : ℝ}
    (hδ : 0 < δ) (hA : 1 ≤ A) (hx : 1 ≤ x) (hp : 0 ≤ p) :
    1 ≤ δ + A * x ^ p := by
  have hmul : 1 ≤ A * x ^ p := one_le_mul_rpow_of_one_le hA hx hp
  linarith

/-- For measurable `[0,1]`-valued `f`, `A ≥ 1`, `x ≥ 1` and `p ≥ 0`,
`‖f - cdfAffine 0 0‖₁ ≤ A * x^p`, since the left side is at most `1`. -/
lemma gaussianL1Distance'_le_mul_rpow_of_range01_cdfAffine_zero_zero
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_meas : Measurable f)
    {A x p : ℝ} (hA : 1 ≤ A) (hx : 1 ≤ x) (hp : 0 ≤ p) :
    gaussianL1Distance' n f (cdfAffine (n := n) 0 0) ≤ A * x ^ p := by
  have hL1_le_one :
      gaussianL1Distance' n f (cdfAffine (n := n) 0 0) ≤ 1 :=
    gaussianL1Distance'_le_one_of_range01_cdfAffine_zero_zero
      (n := n) (f := f) hf_range hf_meas
  exact le_trans hL1_le_one (one_le_mul_rpow_of_one_le hA hx hp)

/-- For measurable `[0,1]`-valued `f`, `δ > 0`, `A ≥ 1`, `x ≥ 1` and `p ≥ 0`,
`‖f - cdfAffine 0 0‖₁ ≤ δ + A * x^p`, since the left side is at most `1`. -/
lemma gaussianL1Distance'_le_add_mul_rpow_of_range01_cdfAffine_zero_zero
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_meas : Measurable f)
    {δ A x p : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A) (hx : 1 ≤ x) (hp : 0 ≤ p) :
    gaussianL1Distance' n f (cdfAffine (n := n) 0 0) ≤ δ + A * x ^ p := by
  have hL1_le_one :
      gaussianL1Distance' n f (cdfAffine (n := n) 0 0) ≤ 1 :=
    gaussianL1Distance'_le_one_of_range01_cdfAffine_zero_zero
      (n := n) (f := f) hf_range hf_meas
  exact le_trans hL1_le_one (one_le_add_mul_rpow_of_pos_of_one_le hδ hA hx hp)

end

end OneFunc

end Gaussian.RobustBorell
