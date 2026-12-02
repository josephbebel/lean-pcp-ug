import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds
import Gaussian.Borell.BivariateIBP.Differentiability

/-!
# Combining the two integration-by-parts terms of `dR_t/dt`

After integration by parts, the two terms of `dR_t/dt` carry the density factors
`φ((w-ρv)/σ) φ(v)` and `φ((v-ρw)/σ) φ(w)`, both equal to `(2π)⁻¹ exp(-Q(v, w))`.
`borell_IBP_combine` adds them to get
`(ρ/(2πσ)) E[exp(-Q(v_t, w_t)) |∇v_t - ∇w_t|²]`, as at the end of the proof of Lemma 2.2 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*. The file also proves the
measurability and integrability of the density-weighted gradient products.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- For `0 < ρ < 1` the Gaussian factor `exp(-(v² + w² - 2ρvw)/(2(1 - ρ²)))` is at most `1`,
since the quadratic form is `(v - ρw)² + (1 - ρ²)w² ≥ 0`. -/
lemma borell_IBP_quadratic_exp_le_one {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (v w : (Fin n → ℝ × ℝ) → ℝ) (xy : Fin n → ℝ × ℝ) :
    Real.exp (-((v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy)) /
      (2 * (1 - ρ^2))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg
  · have hq : (v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy) =
        (v xy - ρ * w xy)^2 + (1 - ρ^2) * (w xy)^2 := by ring
    rw [hq]
    have h1 : 0 ≤ (v xy - ρ * w xy)^2 := sq_nonneg _
    have h2 : 0 ≤ (1 - ρ^2) * (w xy)^2 := by
      apply mul_nonneg
      · nlinarith [sq_nonneg ρ, hρ.2]
      · exact sq_nonneg _
    linarith [h1, h2]
  · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [sq_nonneg ρ, hρ.2]

/-- Measurability of `xy ↦ exp(-Q(v, w)) ∑ᵢ front_i (∇v_i - ∇w_i)` for measurable `v`, `w`
and measurable components of `grad_v`, `grad_w`, `front`. -/
lemma measurable_borell_IBP_density_gradient_product {n : ℕ} (ρ : ℝ)
    (v w : (Fin n → ℝ × ℝ) → ℝ)
    (grad_v grad_w front : (Fin n → ℝ × ℝ) → Fin n → ℝ)
    (hv : Measurable v) (hw : Measurable w)
    (hgrad_v : ∀ i, Measurable (fun xy => grad_v xy i))
    (hgrad_w : ∀ i, Measurable (fun xy => grad_w xy i))
    (hfront : ∀ i, Measurable (fun xy => front xy i)) :
    Measurable (fun xy : Fin n → ℝ × ℝ =>
      Real.exp (-((v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy)) /
        (2 * (1 - ρ^2))) *
        (∑ i, front xy i * (grad_v xy i - grad_w xy i))) := by
  apply Measurable.mul
    (f := fun xy => Real.exp (-((v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy)) /
      (2 * (1 - ρ^2))))
    (g := fun xy => ∑ i, front xy i * (grad_v xy i - grad_w xy i))
  · have hvw : Measurable (fun xy => 2 * ρ * v xy * w xy) :=
      ((hv.const_mul (2 * ρ)).mul hw)
    exact ((((hv.pow_const 2).add (hw.pow_const 2)).sub hvw).neg.div_const
      (2 * (1 - ρ^2))).exp
  · apply Finset.measurable_fun_sum
    intro i _
    exact (hfront i).mul ((hgrad_v i).sub (hgrad_w i))

/-- The integrand `exp(-Q(v, w)) ∑ᵢ front_i (∇v_i - ∇w_i)` is integrable against the `n`-fold
bivariate Gaussian when each summand `front_i (∇v_i - ∇w_i)` grows at most polynomially in
`∑ⱼ (|xⱼ| + |yⱼ|)` (and the integrand is measurable): the exponential factor is at most `1`. -/
lemma integrable_borell_IBP_density_gradient_product {n : ℕ} (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (v w : (Fin n → ℝ × ℝ) → ℝ)
    (grad_v grad_w front : (Fin n → ℝ × ℝ) → Fin n → ℝ)
    (h_term_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ xy i, ‖front xy i * (grad_v xy i - grad_w xy i)‖ ≤
        C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m))
    (h_meas : Measurable (fun xy : Fin n → ℝ × ℝ =>
      Real.exp (-((v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy)) /
        (2 * (1 - ρ^2))) *
        (∑ i, front xy i * (grad_v xy i - grad_w xy i)))) :
    Integrable (fun xy : Fin n → ℝ × ℝ =>
      Real.exp (-((v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy)) /
        (2 * (1 - ρ^2))) *
        (∑ i, front xy i * (grad_v xy i - grad_w xy i)))
      (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let S : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖)
  obtain ⟨C', m', hC'_pos, hm'_nn, h'⟩ := h_term_bound
  let C := (Fintype.card (Fin n) : ℝ) * C' + 1
  have hC_pos : 0 < C := by
    have hn : 0 ≤ (Fintype.card (Fin n) : ℝ) := Nat.cast_nonneg _
    dsimp [C]
    linarith [mul_nonneg hn (le_of_lt hC'_pos)]
  have h_exp_bound : ∀ xy,
      ‖Real.exp (-((v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy)) /
        (2 * (1 - ρ^2)))‖ ≤ 1 := by
    intro xy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact borell_IBP_quadratic_exp_le_one ρ hρ v w xy
  have h_bound : ∀ xy,
      ‖Real.exp (-((v xy)^2 + (w xy)^2 - 2 * ρ * (v xy) * (w xy)) /
          (2 * (1 - ρ^2))) *
        (∑ i, front xy i * (grad_v xy i - grad_w xy i))‖ ≤
      C * (1 + (S xy)^m') := by
    intro xy
    have hS_nn : 0 ≤ S xy := by
      dsimp [S]
      exact sum_norm_nonneg xy
    have h_exp_le_one := h_exp_bound xy
    have h_sum_bound :
        ‖∑ i, front xy i * (grad_v xy i - grad_w xy i)‖ ≤
          (Fintype.card (Fin n) : ℝ) * C' * (1 + (S xy)^m') := by
      calc
        ‖∑ i, front xy i * (grad_v xy i - grad_w xy i)‖ ≤
            ∑ i, ‖front xy i * (grad_v xy i - grad_w xy i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, C' * (1 + (S xy)^m') :=
          Finset.sum_le_sum (fun i _ => by simpa [S] using h' xy i)
        _ = (Fintype.card (Fin n) : ℝ) * (C' * (1 + (S xy)^m')) := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [nsmul_eq_mul]
        _ = (Fintype.card (Fin n) : ℝ) * C' * (1 + (S xy)^m') := by ring
    calc
      ‖Real.exp _ * (∑ i, front xy i * (grad_v xy i - grad_w xy i))‖ ≤
          ‖Real.exp _‖ * ‖∑ i, front xy i * (grad_v xy i - grad_w xy i)‖ :=
        norm_mul_le _ _
      _ ≤ 1 * ‖∑ i, front xy i * (grad_v xy i - grad_w xy i)‖ := by
        exact mul_le_mul_of_nonneg_right h_exp_le_one (norm_nonneg _)
      _ = ‖∑ i, front xy i * (grad_v xy i - grad_w xy i)‖ := one_mul _
      _ ≤ (Fintype.card (Fin n) : ℝ) * C' * (1 + (S xy)^m') := h_sum_bound
      _ ≤ C * (1 + (S xy)^m') := by
        dsimp [C]
        have hpos : 0 < 1 + (S xy)^m' :=
          add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hS_nn _)
        nlinarith
  have h_poly : Integrable (fun xy : Fin n → ℝ × ℝ => C * (1 + (S xy)^m')) μn := by
    dsimp [μn]
    exact integrable_polynomial_bivariateGaussian ρ hρ C m' hm'_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · simpa [S] using h_meas.aestronglyMeasurable
  · filter_upwards with xy
    simpa [S] using h_bound xy

/-- The two integration-by-parts terms of `dR_t/dt` combine into a squared gradient difference:
for `0 < ρ < 1`, `σ = √(1 - ρ²)`, `v = v_t t f`, `w = v_t t g` (evaluated at the two coordinates
of a sample of the `n`-fold bivariate Gaussian with correlation `ρ`),
`(ρ/σ) E[φ((w-ρv)/σ) φ(v) ⟨∇v, ∇v-∇w⟩] - (ρ/σ) E[φ((v-ρw)/σ) φ(w) ⟨∇w, ∇v-∇w⟩]`
equals `(ρ/(2πσ)) E[exp(-Q(v, w)) ‖∇v - ∇w‖²]` with `Q(v, w) = (v² + w² - 2ρvw)/(2(1-ρ²))`.

The proof rewrites both density products as `(2π)⁻¹ exp(-Q(v, w))` with
`bivariate_density_identity` (applied once with the arguments swapped, using the symmetry of `Q`),
and then uses `⟨∇v, ∇v-∇w⟩ - ⟨∇w, ∇v-∇w⟩ = ‖∇v-∇w‖²`. The functions `f`, `g` are `C³`,
uniformly bounded away from `0` and `1`, with polynomially growing derivatives up to order three,
and `t > 0`.
-/
lemma borell_IBP_combine {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (_hf_smooth : ContDiff ℝ 3 f)
    (_hg_smooth : ContDiff ℝ 3 g)
    (_hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (_hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (_hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (_hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (_hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (_hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (_ht : 0 < t) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    let grad_v := fun xy => gradient' (v_t t f) (x_coords xy)
    let grad_w := fun xy => gradient' (v_t t g) (y_coords xy)
    -- the two integration-by-parts terms (`borell_IBP_term1` minus `borell_IBP_term2`)
    (ρ / σ) * ∫ xy, stdNormalPDF ((w xy - ρ * v xy) / σ) * stdNormalPDF (v xy) *
                    (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn -
    (ρ / σ) * ∫ xy, stdNormalPDF ((v xy - ρ * w xy) / σ) * stdNormalPDF (w xy) *
                    (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn =
    -- the squared gradient difference against the common density
    (ρ / (2 * Real.pi * σ)) *
    ∫ xy, Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
          (∑ i, (grad_v xy i - grad_w xy i)^2) ∂μn := by
  intro μn x_coords y_coords σ v w grad_v grad_w
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεf (hf_uniform_interior x).1, lt_of_le_of_lt (hf_uniform_interior x).2 (by linarith)⟩
  have hg_interior : ∀ x, 0 < g x ∧ g x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεg (hg_uniform_interior x).1, lt_of_le_of_lt (hg_uniform_interior x).2 (by linarith)⟩
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩
  have hσ_pos : 0 < σ := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    nlinarith [sq_nonneg ρ, hρ_abs]
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos

  -- Factor out `ρ/σ`
  rw [← mul_sub]

  -- Density identity: `φ((w - ρv)/σ) φ(v) = φ((v - ρw)/σ) φ(w) = (2π)⁻¹ exp(-Q(v, w))`,
  -- with `Q(v, w) = (v² + w² - 2ρvw) / (2(1 - ρ²))`
  have h_density1 : ∀ xy, stdNormalPDF ((w xy - ρ * v xy) / σ) * stdNormalPDF (v xy) =
      (2 * Real.pi)⁻¹ * Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) := by
    intro xy
    have h := bivariate_density_identity (v xy) (w xy) ρ hρ_abs
    simp only [σ] at h ⊢
    convert h using 3
    ring

  have h_density2 : ∀ xy, stdNormalPDF ((v xy - ρ * w xy) / σ) * stdNormalPDF (w xy) =
      (2 * Real.pi)⁻¹ * Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) := by
    intro xy
    have h := bivariate_density_identity (w xy) (v xy) ρ hρ_abs
    simp only [σ] at h ⊢
    -- `Q` is symmetric in `v` and `w`
    convert h using 3
    ring

  -- Substitute the density identities into the integrals
  have h_integral1 : ∫ xy, stdNormalPDF ((w xy - ρ * v xy) / σ) * stdNormalPDF (v xy) *
      (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn =
      ∫ xy, (2 * Real.pi)⁻¹ * Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
      (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
    congr 1
    ext xy
    rw [h_density1 xy]

  have h_integral2 : ∫ xy, stdNormalPDF ((v xy - ρ * w xy) / σ) * stdNormalPDF (w xy) *
      (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn =
      ∫ xy, (2 * Real.pi)⁻¹ * Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
      (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
    congr 1
    ext xy
    rw [h_density2 xy]

  rw [h_integral1, h_integral2]

  -- Pull `(2π)⁻¹` out of each integral

  have h_factor1 : ∫ xy, (2 * Real.pi)⁻¹ * Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
      (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn =
      (2 * Real.pi)⁻¹ * ∫ xy, Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
      (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext xy
    ring

  have h_factor2 : ∫ xy, (2 * Real.pi)⁻¹ * Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
      (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn =
      (2 * Real.pi)⁻¹ * ∫ xy, Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
      (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext xy
    ring

  rw [h_factor1, h_factor2]

  -- `(ρ/σ) (2π)⁻¹ = ρ/(2πσ)`
  have h_coeff : (ρ / σ) * ((2 * Real.pi)⁻¹) = ρ / (2 * Real.pi * σ) := by
    field_simp

  rw [← mul_sub]
  rw [← mul_assoc]
  rw [h_coeff]

  have hf_c2 : ContDiff ℝ 2 f := _hf_smooth.of_le (by norm_num)
  have hg_c2 : ContDiff ℝ 2 g := _hg_smooth.of_le (by norm_num)
  have hv_cont : Continuous (v_t t f) :=
    (contDiff_v_t f t hf hf_interior _ht hf_c2 _hf_grad_growth).continuous
  have hw_cont : Continuous (v_t t g) :=
    (contDiff_v_t g t hg hg_interior _ht hg_c2 _hg_grad_growth).continuous
  have hv_meas : Measurable v :=
    hv_cont.measurable.comp
      (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
  have hw_meas : Measurable w :=
    hw_cont.measurable.comp
      (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
  have hv_t_c2 : ContDiff ℝ 2 (v_t t f) :=
    contDiff_v_t_order2 f t hf hf_interior _ht _hf_smooth _hf_grad_growth _hf_hess_growth
  have hw_t_c2 : ContDiff ℝ 2 (v_t t g) :=
    contDiff_v_t_order2 g t hg hg_interior _ht _hg_smooth _hg_grad_growth _hg_hess_growth
  have hgrad_v_meas : ∀ i, Measurable (fun xy => grad_v xy i) := by
    intro i
    have hgrad_cont : Continuous (fun x => gradient' (v_t t f) x i) :=
      continuous_gradient' (v_t t f) hv_t_c2 i
    have h_coords_cont : Continuous (fun xy : Fin n → ℝ × ℝ => x_coords xy) :=
      continuous_pi (fun j => (continuous_apply j).fst)
    exact (hgrad_cont.comp h_coords_cont).measurable
  have hgrad_w_meas : ∀ i, Measurable (fun xy => grad_w xy i) := by
    intro i
    have hgrad_cont : Continuous (fun x => gradient' (v_t t g) x i) :=
      continuous_gradient' (v_t t g) hw_t_c2 i
    have h_coords_cont : Continuous (fun xy : Fin n → ℝ × ℝ => y_coords xy) :=
      continuous_pi (fun j => (continuous_apply j).snd)
    exact (hgrad_cont.comp h_coords_cont).measurable
  have h_integrand1_meas := measurable_borell_IBP_density_gradient_product ρ v w
    grad_v grad_w grad_v hv_meas hw_meas hgrad_v_meas hgrad_w_meas hgrad_v_meas
  have h_integrand2_meas := measurable_borell_IBP_density_gradient_product ρ v w
    grad_v grad_w grad_w hv_meas hw_meas hgrad_v_meas hgrad_w_meas hgrad_w_meas

  rw [← MeasureTheory.integral_sub]
  · 
    -- `⟨∇v, ∇v-∇w⟩ - ⟨∇w, ∇v-∇w⟩ = ‖∇v - ∇w‖²`

    have h_inner_product_identity : ∀ xy,
        (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) -
        (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) =
        (∑ i, (grad_v xy i - grad_w xy i)^2) := by
      intro xy
      simp only [← Finset.sum_sub_distrib]
      congr 1
      ext i
      ring

    have h_integrand_eq : ∀ xy,
        Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
          (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) -
        Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
          (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) =
        Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
          (∑ i, (grad_v xy i - grad_w xy i)^2) := by
      intro xy
      rw [← mul_sub]
      rw [h_inner_product_identity xy]
    simp_rw [h_integrand_eq]

  · have h_term_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ xy i, ‖grad_v xy i * (grad_v xy i - grad_w xy i)‖ ≤
          C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m) := by
      have hbound := gradient_v_t_integrand_bound f g t ρ hρ
        εf hεf hεf_half hf_uniform_interior
        εg hεg hεg_half hg_uniform_interior
        _hf_smooth _hg_smooth _hf_grad_growth _hg_grad_growth _ht
      obtain ⟨C, m, hC_pos, hm_nn, h'⟩ := hbound
      refine ⟨C, m, hC_pos, hm_nn, ?_⟩
      intro xy i
      calc
        ‖grad_v xy i * (grad_v xy i - grad_w xy i)‖ ≤
            ‖grad_v xy i‖ * ‖grad_v xy i - grad_w xy i‖ := norm_mul_le _ _
        _ ≤ ‖grad_v xy i‖ * (‖grad_v xy i‖ + ‖grad_w xy i‖) := by
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m) := h' xy i
    simpa [μn] using
      (integrable_borell_IBP_density_gradient_product ρ hρ v w grad_v grad_w grad_v
        h_term_bound h_integrand1_meas)

  · have h_term_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ xy i, ‖grad_w xy i * (grad_v xy i - grad_w xy i)‖ ≤
          C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m) := by
      have hbound := gradient_v_t_sum_square_bound f g t ρ hρ
        εf hεf hεf_half hf_uniform_interior
        εg hεg hεg_half hg_uniform_interior
        _hf_smooth _hg_smooth _hf_grad_growth _hg_grad_growth _ht
      obtain ⟨C, m, hC_pos, hm_nn, h'⟩ := hbound
      refine ⟨C, m, hC_pos, hm_nn, ?_⟩
      intro xy i
      have hgv_nn : 0 ≤ ‖grad_v xy i‖ := norm_nonneg _
      have hgw_nn : 0 ≤ ‖grad_w xy i‖ := norm_nonneg _
      have hgw_le_sum : ‖grad_w xy i‖ ≤ ‖grad_v xy i‖ + ‖grad_w xy i‖ :=
        le_add_of_nonneg_left hgv_nn
      calc
        ‖grad_w xy i * (grad_v xy i - grad_w xy i)‖ ≤
            ‖grad_w xy i‖ * ‖grad_v xy i - grad_w xy i‖ := norm_mul_le _ _
        _ ≤ ‖grad_w xy i‖ * (‖grad_v xy i‖ + ‖grad_w xy i‖) := by
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (‖grad_v xy i‖ + ‖grad_w xy i‖) *
            (‖grad_v xy i‖ + ‖grad_w xy i‖) := by
          exact mul_le_mul_of_nonneg_right hgw_le_sum (by linarith)
        _ = (‖grad_v xy i‖ + ‖grad_w xy i‖)^2 := (sq _).symm
        _ ≤ C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m) := h' xy i
    simpa [μn] using
      (integrable_borell_IBP_density_gradient_product ρ hρ v w grad_v grad_w grad_w
        h_term_bound h_integrand2_meas)




end Gaussian
