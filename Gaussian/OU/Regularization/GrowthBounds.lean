import Gaussian.OU.Regularization.ExpBounds
import Gaussian.OU.Differentiation.Block
import Gaussian.Calculus.Arithmetic
open Finset

/-!
# Elementary bounds for the Ornstein–Uhlenbeck regularization

Elementary inequalities used in the growth and domination estimates for the Ornstein–Uhlenbeck
kernel `ouKernelDensity` and the regularization: powers `(1 + ‖x‖ + ‖y‖)^k` bounded by products
of exponentials on a ball, the growth constants `growthIntegralConst` and `growthAmplitudeConst`,
nonnegativity of products, norms of basis vectors, and positivity of the kernel.
-/

namespace Gaussian.Regularization

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

/-! ## Polynomial powers bounded by exponential products

A version for every exponent `k` of `norm_poly_sq_le_prod_exp_bound` and
`norm_poly_cube_le_prod_exp_bound`.
-/

/-- For `x ∈ ball(x₀, 1)`, `(1 + ‖x‖ + ‖y‖)^k ≤ (1 + ‖x₀‖ + 1)^k * (∏ exp(k*|yᵢ|))`.

The cases `k = 2` and `k = 3` are `norm_poly_sq_le_prod_exp_bound` and
`norm_poly_cube_le_prod_exp_bound`. -/
lemma norm_poly_pow_le_prod_exp_bound {n : ℕ} {x₀ x y : Fin n → ℝ}
    (hx : x ∈ Metric.ball x₀ 1) (k : ℕ) :
    (1 + ‖x‖ + ‖y‖)^k ≤ (1 + ‖x₀‖ + 1)^k * (∏ i : Fin n, Real.exp (k * |y i|)) := by
  have h := norm_poly_le_prod_exp_bound' (x₀ := x₀) (x := x) (y := y) hx
  have hlhs_nonneg : 0 ≤ 1 + ‖x‖ + ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hpow : (1 + ‖x‖ + ‖y‖)^k ≤ ((1 + ‖x₀‖ + 1) * ∏ i : Fin n, Real.exp (1 * |y i|))^k :=
    pow_le_pow_left₀ hlhs_nonneg h k
  calc (1 + ‖x‖ + ‖y‖)^k
      ≤ ((1 + ‖x₀‖ + 1) * ∏ i : Fin n, Real.exp (1 * |y i|))^k := hpow
    _ = (1 + ‖x₀‖ + 1)^k * (∏ i : Fin n, Real.exp (1 * |y i|))^k := by simp [mul_pow]
    _ = (1 + ‖x₀‖ + 1)^k * (∏ i : Fin n, Real.exp (k * |y i|)) := by
        congr 1
        rw [← Finset.prod_pow]
        congr 1 with i
        have hx' : Real.exp (1 * |y i|) ^ k = Real.exp ((k : ℕ) * (1 * |y i|)) := by
          simpa using (Real.exp_natCast_mul k (1 * |y i|)).symm
        simpa [mul_assoc, mul_left_comm, mul_comm] using hx'

/-- `norm_poly_pow_le_prod_exp_bound` with the exponent written as the real number `(k : ℝ)`. -/
lemma norm_poly_rpow_le_prod_exp_bound {n : ℕ} {x₀ x y : Fin n → ℝ}
    (hx : x ∈ Metric.ball x₀ 1) (k : ℕ) :
    (1 + ‖x‖ + ‖y‖)^k ≤ (1 + ‖x₀‖ + 1)^k * (∏ i : Fin n, Real.exp ((k : ℝ) * |y i|)) := by
  exact norm_poly_pow_le_prod_exp_bound (y := y) hx k

/-! ## Growth constants

Constants of the form used in the proofs of `ornsteinUhlenbeck'_grad_growth_of_bdd`,
`ornsteinUhlenbeck'_hess_growth_of_bdd` and `ornsteinUhlenbeck'_third_growth_of_bdd`: the Gaussian
moment `K_m = ∫ (1 + ‖z‖^m) dγ_n` and the amplitude `A_m = 1 + 2^m (|ρ|^m + |σ|^m)`.
-/

/-- The Gaussian moment `K_m = ∫ (1 + ‖z‖^m) dγ_n(z)` under the standard Gaussian on
`Fin n → ℝ`. -/
noncomputable def growthIntegralConst {n : ℕ} (m : ℝ) : ℝ :=
  ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ m) ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- The amplitude `A_m = 1 + 2^m (|ρ(t)|^m + |σ(t)|^m)` with `ρ(t) = ouRho t` and
`σ(t) = ouSigma t`. -/
noncomputable def growthAmplitudeConst (t : ℝ) (m : ℝ) : ℝ :=
  1 + (2 : ℝ) ^ m * (|ouRho t| ^ m + |ouSigma t| ^ m)

/-- The integral constant is nonnegative. -/
lemma growthIntegralConst_nonneg {n : ℕ} (m : ℝ) : 0 ≤ growthIntegralConst (n := n) m := by
  unfold growthIntegralConst
  apply MeasureTheory.integral_nonneg
  intro z
  have h : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
  have : (1 : ℝ) + ‖z‖ ^ m ≥ 0 := by linarith
  exact this

/-- The amplitude constant is nonnegative. -/
lemma growthAmplitudeConst_nonneg (t : ℝ) (m : ℝ) : 0 ≤ growthAmplitudeConst t m := by
  unfold growthAmplitudeConst
  have h1 : 0 ≤ |ouRho t| ^ m := Real.rpow_nonneg (abs_nonneg _) m
  have h2 : 0 ≤ |ouSigma t| ^ m := Real.rpow_nonneg (abs_nonneg _) m
  have h3 : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m
  linarith [mul_nonneg h3 (add_nonneg h1 h2)]

/-- For `Cbase ≥ 0` and `y ≥ 0`, `Cbase * (1 + y)^2 ≤ (1 + 2*Cbase) * (1 + y^2)`. -/
lemma growth_bound_final_form (Cbase : ℝ) (hCbase : 0 ≤ Cbase) (y : ℝ) (hy : 0 ≤ y) :
    Cbase * (1 + y) ^ 2 ≤ (1 + 2 * Cbase) * (1 + y ^ 2) := by
  have hpow : (1 + y) ^ 2 ≤ 2 * (1 + y ^ 2) := by
    have hsq : 0 ≤ (y - 1) ^ 2 := sq_nonneg (y - 1)
    nlinarith [hsq]
  have h1 : Cbase * (1 + y) ^ 2 ≤ Cbase * (2 * (1 + y ^ 2)) := mul_le_mul_of_nonneg_left hpow hCbase
  have h2 : Cbase * (2 * (1 + y ^ 2)) = (2 * Cbase) * (1 + y ^ 2) := by ring
  have h3 : (2 * Cbase) * (1 + y ^ 2) ≤ (1 + 2 * Cbase) * (1 + y ^ 2) := by
    have hnonneg : 0 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
    have hC : 2 * Cbase ≤ 1 + 2 * Cbase := by linarith
    exact mul_le_mul_of_nonneg_right hC hnonneg
  linarith

/-- For `Cbase ≥ 0` and `y ≥ 0`, `Cbase * (1 + y^m)^2 ≤ (1 + 2*Cbase) * (1 + y^(2m))`. -/
lemma growth_bound_final_form_rpow (Cbase : ℝ) (hCbase : 0 ≤ Cbase) (y : ℝ) (hy : 0 ≤ y) (m : ℕ) :
    Cbase * (1 + y ^ m) ^ 2 ≤ (1 + 2 * Cbase) * (1 + y ^ (2 * m)) := by
  let r := y ^ m
  have hr : 0 ≤ r := pow_nonneg hy m
  have hpow_eq : (y ^ m) ^ 2 = y ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  have h := growth_bound_final_form Cbase hCbase r hr
  simp only [r] at h
  calc
    Cbase * (1 + y ^ m) ^ 2 ≤ (1 + 2 * Cbase) * (1 + (y ^ m) ^ 2) := h
    _ = (1 + 2 * Cbase) * (1 + y ^ (2 * m)) := by rw [hpow_eq]

/-! ## Neighbourhood and almost-everywhere statements -/

/-- If `pred x y` holds for all `x ∈ ball(x₀, 1)` and all `y`, then eventually near `x₀`, it
holds for all `y`. -/
lemma eventually_ball_forall {n : ℕ} {x₀ : Fin n → ℝ}
    {pred : (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (h : ∀ x ∈ Metric.ball x₀ 1, ∀ y, pred x y) :
    ∀ᶠ x in 𝓝 x₀, ∀ y, pred x y := by
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  exact h x hx

/-- A pointwise statement holds almost everywhere (`ae_of_all`). -/
lemma ae_of_ball_bound {n : ℕ} {pred : (Fin n → ℝ) → Prop}
    (h : ∀ y, pred y) :
    ∀ᵐ y : Fin n → ℝ, pred y :=
  ae_of_all _ h

/-! ## Nonnegativity of products -/

/-- Four-way product nonnegativity. -/
lemma mul_nonneg_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := by
  exact mul_nonneg_four_core ha hb hc hd

/-- Five-way product nonnegativity. -/
lemma mul_nonneg_five {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ a * b * c * d * e := by
  exact mul_nonneg_five_core ha hb hc hd he

/-- Six-way product nonnegativity. -/
lemma mul_nonneg_six {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ a * b * c * d * e * f := by
  exact mul_nonneg_six_core ha hb hc hd he hf

/-! ## Basis vectors and partial derivatives -/

/-- Standard basis vector has norm 1. -/
lemma norm_pi_single_one {n : ℕ} (i : Fin n) :
    ‖Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)‖ = 1 := by
  simpa using Pi.norm_single (ι := Fin n) (G := fun _ : Fin n => ℝ) (i := i) (y := (1 : ℝ))

/-- Gradient component equals fderiv applied to basis vector. -/
lemma gradient_component_eq_fderiv_basis {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {y : Fin n → ℝ} (i : Fin n) (hdiff : DifferentiableAt ℝ f y) :
    gradient' f y i = fderiv ℝ f y (Pi.single i 1) := by
  simpa using gradient_eq_fderiv (n := n) (f := f) (y := y) i hdiff

/-- The entries of a bilinear map on basis vectors are bounded by its operator norm:
`‖f'' eⱼ eᵢ‖ ≤ ‖f''‖`. -/
lemma clm_component_le_opNorm {n : ℕ}
    (f'' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (i j : Fin n) :
    ‖(f'' (Pi.single j 1)) (Pi.single i 1)‖ ≤ ‖f''‖ := by
  let e_i : Fin n → ℝ := Pi.single i 1
  let e_j : Fin n → ℝ := Pi.single j 1
  have he_i : ‖e_i‖ = 1 := norm_pi_single_one i
  have he_j : ‖e_j‖ = 1 := norm_pi_single_one j
  have h1 : ‖f'' e_j‖ ≤ ‖f''‖ * ‖e_j‖ := ContinuousLinearMap.le_opNorm f'' e_j
  have h2 : ‖(f'' e_j) e_i‖ ≤ ‖f'' e_j‖ * ‖e_i‖ := ContinuousLinearMap.le_opNorm (f'' e_j) e_i
  calc ‖(f'' e_j) e_i‖
      ≤ ‖f'' e_j‖ * ‖e_i‖ := h2
    _ ≤ (‖f''‖ * ‖e_j‖) * ‖e_i‖ := by nlinarith [h1, norm_nonneg (f'' e_j), norm_nonneg e_i, norm_nonneg e_j]
    _ = ‖f''‖ := by simp [he_i, he_j]

/-! ## Kernel bounds -/

/-- If `|g y| ≤ M` and `0 ≤ D ≤ poly_factor * K_t(x,y)` with `K_t = ouKernelDensity t`, then
`|g y| * D ≤ M * poly_factor * K_t(x,y)`. -/
lemma derivative_bound_structure {n : ℕ} {t : ℝ}
    {g : (Fin n → ℝ) → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    {x y : Fin n → ℝ}
    {deriv_norm : ℝ} (hderiv : deriv_norm ≥ 0)
    {poly_factor : ℝ}
    (hbound : deriv_norm ≤ poly_factor * ouKernelDensity t x y) :
    |g y| * deriv_norm ≤ M * poly_factor * ouKernelDensity t x y := by
  calc |g y| * deriv_norm
      ≤ M * deriv_norm := by gcongr; exact hM y
    _ ≤ M * (poly_factor * ouKernelDensity t x y) := by gcongr
    _ = M * poly_factor * ouKernelDensity t x y := by ring

/-! ## Miscellaneous inequalities -/

/-- Square a bound: if `0 ≤ f ≤ C * R` then `f² ≤ C² * R²`. -/
lemma sq_norm_le_sq_mul {f : ℝ} {C R : ℝ} (hf : f ≥ 0) (h : f ≤ C * R) :
    f^2 ≤ C^2 * R^2 := by
  have hsq := sq_le_sq' (by linarith) h
  calc f^2 ≤ (C * R)^2 := hsq
    _ = C^2 * R^2 := by ring

/-- The kernel density is nonnegative, so `‖ouKernelDensity t x y‖ = ouKernelDensity t x y`. -/
lemma kernel_norm_eq {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    ‖ouKernelDensity t x y‖ = ouKernelDensity t x y :=
  Real.norm_of_nonneg (ouKernelDensity_nonneg t x y)

/-- `(ouRho t)² ≤ ouRho t + 1` when `t > 0` (so `ouRho t ≤ 1`). -/
lemma ouRho_sq_le_add_one {t : ℝ} (ht : 0 < t) : (ouRho t)^2 ≤ ouRho t + 1 := by
  have hρ_le_1 : ouRho t ≤ 1 := le_of_lt (ouRho_lt_one t ht)
  have hρ := le_of_lt (ouRho_pos t)
  calc (ouRho t)^2 = ouRho t * ouRho t := sq (ouRho t)
    _ ≤ ouRho t * 1 := mul_le_mul_of_nonneg_left hρ_le_1 hρ
    _ = ouRho t := mul_one _
    _ ≤ ouRho t + 1 := le_add_of_nonneg_right (by norm_num)

/-- `1 ≤ (1 + a + b)^m` when `a, b ≥ 0`. -/
lemma one_le_poly_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (1 : ℝ) ≤ (1 + a + b)^m := by
  have hbase : 1 ≤ 1 + a + b := by linarith
  calc (1 : ℝ) = 1^m := (one_pow m).symm
    _ ≤ (1 + a + b)^m := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbase m

/-- `1 ≤ (1 + ‖x‖ + ‖y‖)^m`. -/
lemma one_le_norm_poly_pow {n : ℕ} (x y : Fin n → ℝ) (m : ℕ) :
    (1 : ℝ) ≤ (1 + ‖x‖ + ‖y‖)^m :=
  one_le_poly_pow (norm_nonneg x) (norm_nonneg y) m

/-- `C ≤ C² * (1 + a + b)²` when `C ≥ 1` and `a, b ≥ 0`. -/
lemma const_le_sq_mul_poly_sq {C a b : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C ≤ C^2 * (1 + a + b)^2 := by
  have hpoly : 1 ≤ (1 + a + b)^2 := one_le_poly_pow ha hb 2
  calc C ≤ C * C := by nlinarith
    _ = C^2 := (sq C).symm
    _ = C^2 * 1 := (mul_one _).symm
    _ ≤ C^2 * (1 + a + b)^2 := by nlinarith [sq_nonneg C]

/-- `‖B v w‖ ≤ ‖B‖ * ‖v‖ * ‖w‖` for a continuous bilinear map `B`. -/
lemma bilinear_norm_bound {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (B : E →L[ℝ] (F →L[ℝ] G)) (v : E) (w : F) :
    ‖B v w‖ ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
  calc ‖B v w‖ ≤ ‖B v‖ * ‖w‖ := (B v).le_opNorm w
    _ ≤ (‖B‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _)
    _ = ‖B‖ * ‖v‖ * ‖w‖ := by ring

/-- For `t > 0`, the kernel density is nonnegative and positive. -/
lemma kernel_pos_bundle {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    0 ≤ ouKernelDensity t x y ∧ 0 < ouKernelDensity t x y :=
  ⟨ouKernelDensity_nonneg t x y, ouKernelDensity_pos ht x y⟩

end

end Gaussian.Regularization
