import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
import Gaussian.NoiseOp.Interval
import Gaussian.NoiseOp.ContDiff
import Gaussian.NoiseOp.GradientBound
import Gaussian.NoiseOp.HessianBound
import Gaussian.OU.Range
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-! # Moments of the standard Gaussian

Moment computations for the standard Gaussian `Z ~ N(0,1)`, used in the integrability estimates
for the Ornstein–Uhlenbeck smoothing in the proof of Gaussian isoperimetry from Borell's
functional inequality:

* `gaussian_first_abs_moment`: `E[|Z|] = √(2/π)`;
* `gaussian_second_moment`, `gaussian_fourth_moment`: `E[Z²] = 1` and `E[Z⁴] = 3`;
* `gaussian_third_abs_moment_le`: `E[|Z|³] ≤ 3`;
* `gaussian_moment_finite`: every absolute moment `E[|Z|^k]` is finite;
* `integrable_poly_times_bdd_gaussian`, `gaussian_product_moment_finite`: for `|f| ≤ 1` on
  `ℝⁿ`, the function `|zᵢ|^k |f(z)|` is integrable and `|E[Zᵢ^k f(Z)]|` is bounded uniformly in
  `f` and `i`.
-/

/-- The standard Gaussian first absolute moment: E[|Z|] = √(2/π). -/
lemma gaussian_first_abs_moment :
    ∫ z : ℝ, |z| ∂ProbabilityTheory.gaussianReal 0 1 = Real.sqrt (2 / Real.pi) := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  -- Step 1: density form
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have h_density : ∫ z, |z| ∂γ = ∫ z, ProbabilityTheory.gaussianPDFReal 0 1 z * |z| := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, mul_comm]
  rw [h_density]
  -- Step 2: gaussianPDFReal 0 1 z = (1/√(2π)) exp(-z²/2)
  have h_pdf : ∀ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z^2 / 2) := by
    intro z
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  simp_rw [h_pdf]
  -- Step 3: factor out the constant
  have h_eq : ∫ z, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z^2 / 2) * |z| =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z, Real.exp (-z^2 / 2) * |z| := by
    simpa [mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := (volume : Measure ℝ))
        (Real.sqrt (2 * Real.pi))⁻¹ (fun z : ℝ => Real.exp (-z ^ 2 / 2) * |z|))
  rw [h_eq]
  -- Step 4: symmetry, ∫ exp(-z²/2) |z| = 2 ∫_{z>0} exp(-z²/2) z
  have h_symm : ∫ z, Real.exp (-z^2 / 2) * |z| = 2 * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z^2 / 2) * z := by
    -- `integral_comp_abs` with f(x) = exp(-x²/2) x: ∫ f(|z|) = 2 ∫_{z>0} f(z)
    let f : ℝ → ℝ := fun x => Real.exp (-x^2 / 2) * x
    have h1 : ∫ z, Real.exp (-z^2 / 2) * |z| = ∫ z, f |z| := by
      congr 1; ext z
      simp only [f, sq_abs]
    rw [h1]
    convert integral_comp_abs (f := f) using 2
  rw [h_symm]
  -- Step 5: ∫_{z>0} exp(-z²/2) z = 1, from the complex Gaussian moment integral
  have h_key : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z^2 / 2) * z = 1 := by
    have hc : (0 : ℝ) < ((1/2 : ℂ)).re := by simp
    have key := integral_mul_cexp_neg_mul_sq hc
    have h_eq : (2 * (1/2 : ℂ))⁻¹ = 1 := by norm_num
    rw [h_eq] at key
    -- the complex integrand is real-valued
    have h_real : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z^2 / 2) * z =
        (∫ z in Set.Ioi (0 : ℝ), (z : ℂ) * Complex.exp (-(1/2 : ℂ) * (z : ℂ)^2)).re := by
      have hint : Integrable (fun z : ℝ => (z : ℂ) * Complex.exp (-(1/2 : ℂ) * (z : ℂ)^2))
          (volume.restrict (Set.Ioi 0)) :=
        (integrable_mul_cexp_neg_mul_sq hc).restrict
      have h_re_eq :
          (∫ z in Set.Ioi (0 : ℝ),
              ((z : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z : ℂ) ^ 2)).re) =
            (∫ z in Set.Ioi (0 : ℝ),
                (z : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z : ℂ) ^ 2)).re := by
        simpa [RCLike.re_to_complex] using integral_re hint
      calc
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2 / 2) * z
            = ∫ z in Set.Ioi (0 : ℝ),
                ((z : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z : ℂ) ^ 2)).re := by
              congr 1
              ext z
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
              -- `-(1/2) z²` is real, so its exponential is real
              have h_eq_ofReal : (-(1 / 2 : ℂ) * (z : ℂ) ^ 2) = ((-z ^ 2 / 2 : ℝ) : ℂ) := by
                simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
                  Complex.ofReal_ofNat]
                ring
              rw [h_eq_ofReal, Complex.exp_ofReal_re]
              ring
        _ = (∫ z in Set.Ioi (0 : ℝ),
              (z : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z : ℂ) ^ 2)).re := by
              simpa using h_re_eq
    rw [h_real, key]
    simp
  rw [h_key]
  -- Step 6: (1/√(2π)) · 2 · 1 = √(2/π)
  have h_final : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * 1) = Real.sqrt (2 / Real.pi) := by
    rw [mul_one]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_inv, mul_comm (Real.sqrt 2)⁻¹]
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv]
    have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    calc (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹ * 2
        = (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt 2)⁻¹ * 2) := by ring
      _ = (Real.sqrt Real.pi)⁻¹ * Real.sqrt 2 := by rw [h2]
      _ = Real.sqrt 2 * (Real.sqrt Real.pi)⁻¹ := by ring
  exact h_final

/-- The standard Gaussian second moment: E[Z²] = 1. -/
lemma gaussian_second_moment :
    ∫ z : ℝ, z^2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
  -- E[Z] = 0, so E[Z²] = Var[Z] = 1
  let μ := ProbabilityTheory.gaussianReal 0 1
  have h_var : ProbabilityTheory.variance id μ = 1 :=
    ProbabilityTheory.variance_id_gaussianReal
  have h_mean : ∫ z : ℝ, z ∂μ = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  have h_aem : AEMeasurable id μ := by measurability
  have key := ProbabilityTheory.variance_of_integral_eq_zero h_aem h_mean
  simp only [id_eq] at key
  rw [← key]
  exact h_var

/-- The standard Gaussian fourth moment: E[Z⁴] = 3. -/
lemma gaussian_fourth_moment :
    ∫ z : ℝ, z^4 ∂ProbabilityTheory.gaussianReal 0 1 = 3 := by
  -- E[Z⁴] is the 4th derivative at 0 of the MGF;
  -- for N(0,1), mgf t = exp(t²/2), whose 4th derivative at 0 is 3
  have h1 : ∫ z, z^4 ∂ProbabilityTheory.gaussianReal 0 1 =
      iteratedDeriv 4 (ProbabilityTheory.mgf (fun x => x) (ProbabilityTheory.gaussianReal 0 1)) 0 := by
    rw [ProbabilityTheory.iteratedDeriv_mgf_zero] <;> simp
  rw [h1, ProbabilityTheory.mgf_fun_id_gaussianReal]
  -- Normalize the exponent `0·t + 1·t²/2` to `t²/2`.
  convert_to iteratedDeriv 4 (fun t : ℝ => Real.exp (t^2 / 2)) 0 = 3
  · congr 1
    ext t
    congr 1
    simp only [zero_mul, zero_add]
    norm_cast
    ring
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (fun s => s^2 / 2) t := fun t => by
    apply DifferentiableAt.div_const; exact differentiableAt_pow 2
  have hdiff_exp : ∀ t : ℝ, DifferentiableAt ℝ (fun s => Real.exp (s^2 / 2)) t := fun t =>
    Real.differentiableAt_exp.comp t (hdiff t)
  -- f(t) = exp(t²/2)
  -- f'(t) = t·exp(t²/2)
  have hderiv1 : ∀ t, HasDerivAt (fun s => Real.exp (s^2 / 2)) (t * Real.exp (t^2 / 2)) t := by
    intro t
    have h := Real.hasDerivAt_exp (t^2 / 2)
    have h2 : HasDerivAt (fun s => s^2 / 2) t t := by
      have hpow := hasDerivAt_pow 2 t
      have hdiv := hpow.div_const 2
      have hcoeff : (2 * t) / 2 = t := by ring
      simpa [hcoeff] using hdiv
    have hraw := h.comp t h2
    change HasDerivAt (Real.exp ∘ fun s : ℝ => s ^ 2 / 2)
      (t * Real.exp (t ^ 2 / 2)) t
    simpa [mul_comm, mul_left_comm, mul_assoc] using hraw
  -- f''(t) = (1 + t²)·exp(t²/2)
  have hderiv2 : ∀ t, HasDerivAt (fun s => s * Real.exp (s^2 / 2))
      ((1 + t^2) * Real.exp (t^2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s => s) 1 t := hasDerivAt_id t
    have h2 := hderiv1 t
    have h3 : HasDerivAt (fun s => Real.exp (s^2 / 2)) (t * Real.exp (t^2 / 2)) t := hderiv1 t
    have hraw := h1.mul h3
    change HasDerivAt ((fun s : ℝ => s) * fun s : ℝ => Real.exp (s ^ 2 / 2))
      ((1 + t ^ 2) * Real.exp (t ^ 2 / 2)) t
    simpa [pow_two, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using hraw
  -- f'''(t) = (3t + t³)·exp(t²/2)
  have hderiv3 : ∀ t, HasDerivAt (fun s => (1 + s^2) * Real.exp (s^2 / 2))
      ((3*t + t^3) * Real.exp (t^2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 + s^2) (2*t) t := by
      have hpow := hasDerivAt_pow 2 t
      have hraw := (hasDerivAt_const t 1).add hpow
      change HasDerivAt ((fun _ : ℝ => 1) + fun s : ℝ => s ^ 2) (2 * t) t
      simpa using hraw
    have h2 := hderiv1 t
    have hraw := h1.mul h2
    change HasDerivAt ((fun s : ℝ => 1 + s ^ 2) * fun s : ℝ => Real.exp (s ^ 2 / 2))
      ((3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) t
    have hcoeff : 2 * t * Real.exp (t ^ 2 / 2) +
        (1 + t ^ 2) * (t * Real.exp (t ^ 2 / 2)) =
        (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
      ring
    simpa [hcoeff] using hraw
  -- f''''(t) = (3 + 6t² + t⁴)·exp(t²/2)
  have hderiv4 : ∀ t, HasDerivAt (fun s => (3*s + s^3) * Real.exp (s^2 / 2))
      ((3 + 6*t^2 + t^4) * Real.exp (t^2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s => 3*s + s^3) (3 + 3*t^2) t := by
      have h1a := hasDerivAt_id t
      have h1b := hasDerivAt_pow 3 t
      simp only [Nat.add_one_sub_one, Nat.cast_ofNat] at h1b
      have hraw := (h1a.const_mul 3).add h1b
      change HasDerivAt ((fun s : ℝ => 3 * s) + fun s : ℝ => s ^ 3) (3 + 3 * t ^ 2) t
      simpa [mul_assoc] using hraw
    have h2 := hderiv1 t
    have hraw := h1.mul h2
    change HasDerivAt ((fun s : ℝ => 3 * s + s ^ 3) * fun s : ℝ => Real.exp (s ^ 2 / 2))
      ((3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2)) t
    have hcoeff : (3 + 3 * t ^ 2) * Real.exp (t ^ 2 / 2) +
        (3 * t + t ^ 3) * (t * Real.exp (t ^ 2 / 2)) =
        (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
      ring
    simpa [hcoeff] using hraw
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have eq1 : deriv (fun t => Real.exp (t^2/2)) = fun t => t * Real.exp (t^2/2) := by
    ext t; exact (hderiv1 t).deriv
  have eq2 : deriv (fun t => t * Real.exp (t^2/2)) = fun t => (1 + t^2) * Real.exp (t^2/2) := by
    ext t; exact (hderiv2 t).deriv
  have eq3 : deriv (fun t => (1 + t^2) * Real.exp (t^2/2)) = fun t => (3*t + t^3) * Real.exp (t^2/2) := by
    ext t; exact (hderiv3 t).deriv
  have eq4 : deriv (fun t => (3*t + t^3) * Real.exp (t^2/2)) = fun t => (3 + 6*t^2 + t^4) * Real.exp (t^2/2) := by
    ext t; exact (hderiv4 t).deriv
  rw [eq1, eq2, eq3, eq4]
  simp only [mul_zero, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  norm_num

/-- The standard Gaussian third absolute moment: E[|Z|³] ≤ 3. -/
lemma gaussian_third_abs_moment_le :
    ∫ z : ℝ, |z|^3 ∂ProbabilityTheory.gaussianReal 0 1 ≤ 3 := by
  -- |z|³ ≤ 1/4 + 3z⁴/4 for all z (equality at z = ±1), so
  -- E[|Z|³] ≤ 1/4 + 3E[Z⁴]/4 = 1/4 + 9/4 < 3
  let γ := ProbabilityTheory.gaussianReal 0 1
  have h_prob : MeasureTheory.IsProbabilityMeasure γ := inferInstance
  have h_int_abs3 : MeasureTheory.Integrable (fun z => |z|^3) γ := by
    apply ProbabilityTheory.integrable_pow_abs_of_mem_interior_integrableExpSet
    rw [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  have h_int_abs4 : MeasureTheory.Integrable (fun z => |z|^4) γ := by
    apply ProbabilityTheory.integrable_pow_abs_of_mem_interior_integrableExpSet
    rw [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  have h_int_pow4 : MeasureTheory.Integrable (fun z => z^4) γ := by
    have : (fun z : ℝ => z^4) = (fun z => |z|^4) := by
      ext z; exact (Even.pow_abs ⟨2, rfl⟩ z).symm
    rw [this]; exact h_int_abs4
  have h_bound : ∀ z : ℝ, |z|^3 ≤ 1/4 + 3/4 * z^4 := by
    intro z
    have h_abs4 : |z|^4 = z^4 := Even.pow_abs ⟨2, rfl⟩ z
    set u := |z| with hu_def
    have hu_nn : 0 ≤ u := abs_nonneg z
    -- with u = |z|: 4u³ ≤ 1 + 3u⁴, as 1 + 3u⁴ - 4u³ has minimum 0 at u = 1
    have h_key : 4 * u^3 ≤ 1 + 3 * u^4 := by
      nlinarith [sq_nonneg (u - 1), sq_nonneg u, sq_nonneg (u^2), pow_nonneg hu_nn 3, pow_nonneg hu_nn 4]
    calc |z|^3 = u^3 := rfl
      _ ≤ (1 + 3 * u^4) / 4 := by linarith
      _ = 1/4 + 3/4 * u^4 := by ring
      _ = 1/4 + 3/4 * |z|^4 := by rw [← hu_def]
      _ = 1/4 + 3/4 * z^4 := by rw [h_abs4]
  have step1 : ∫ z, |z|^3 ∂γ ≤ ∫ z, (1/4 + 3/4 * z^4) ∂γ := by
    apply MeasureTheory.integral_mono h_int_abs3
    · apply MeasureTheory.Integrable.add
      · exact MeasureTheory.integrable_const (1/4 : ℝ)
      · exact h_int_pow4.const_mul (3/4)
    · intro z; exact h_bound z
  have step2 : ∫ z, (1/4 + 3/4 * z^4) ∂γ = 1/4 + 3/4 * (∫ z, z^4 ∂γ) := by
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) (h_int_pow4.const_mul _)]
    rw [MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
    simp only [smul_eq_mul]
    have h_real_one : γ.real Set.univ = 1 := by
      rw [MeasureTheory.Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ]
      simp
    rw [h_real_one, one_mul]
  calc ∫ z, |z|^3 ∂γ ≤ ∫ z, (1/4 + 3/4 * z^4) ∂γ := step1
    _ = 1/4 + 3/4 * (∫ z, z^4 ∂γ) := step2
    _ = 1/4 + 3/4 * 3 := by rw [gaussian_fourth_moment]
    _ = 10/4 := by ring
    _ ≤ 3 := by norm_num

/-- For `|f| ≤ 1` measurable on `ℝⁿ`, the function `z ↦ |z_idx|^k · |f(z)|` is integrable
against the standard Gaussian measure on `ℝⁿ`. -/
lemma integrable_poly_times_bdd_gaussian {n : ℕ} (k : ℕ) (idx : Fin n)
    (f : (Fin n → ℝ) → ℝ) (hf_bdd : ∀ x, |f x| ≤ 1) (hf_meas : Measurable f) :
    MeasureTheory.Integrable
      (fun z : Fin n → ℝ => |z idx|^k * |f z|)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  -- |f| ≤ 1, so |z_idx|^k · |f(z)| ≤ |z_idx|^k which is integrable
  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  have h_int_1d : MeasureTheory.Integrable (fun z ↦ |z|^k) γ := by
    apply ProbabilityTheory.integrable_pow_abs_of_mem_interior_integrableExpSet
    rw [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  have h_int_prod : MeasureTheory.Integrable (fun z : Fin n → ℝ => |z idx|^k) γn := by
    have h := MeasureTheory.integrable_comp_eval (μ := fun _ => γ) (i := idx) h_int_1d
    convert h using 1
  refine h_int_prod.mono' ?_ (Filter.Eventually.of_forall (fun z => ?_))
  · simpa only [Pi.mul_def, Real.norm_eq_abs] using
      (((measurable_pi_apply idx).norm.pow_const k).mul hf_meas.norm).aestronglyMeasurable
  · -- Domination by `|z idx|^k`, since `|f| ≤ 1`
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_abs]
    calc |z idx|^k * |f z| ≤ |z idx|^k * 1 := by
           apply mul_le_mul_of_nonneg_left (hf_bdd _)
           exact pow_nonneg (abs_nonneg _) k
      _ = |z idx|^k := mul_one _

/-- Every absolute moment of a standard Gaussian is finite: for each `k` there is `C > 0` with
`E[|Z|^k] ≤ C`. (The exact value is `E[|Z|^k] = 2^(k/2) Γ((k+1)/2) / √π`.) -/
lemma gaussian_moment_finite (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∫ z : ℝ, |z|^k ∂ProbabilityTheory.gaussianReal 0 1 ≤ C := by
  -- the Gaussian MGF is finite everywhere, so every absolute moment is finite
  have h_int : MeasureTheory.Integrable (fun z ↦ |z|^k) (ProbabilityTheory.gaussianReal 0 1) := by
    apply ProbabilityTheory.integrable_pow_abs_of_mem_interior_integrableExpSet
    simp only [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ,
               Set.mem_univ]
  use (∫ z, |z|^k ∂ProbabilityTheory.gaussianReal 0 1) + 1
  constructor
  · have h_nonneg : 0 ≤ ∫ z, |z|^k ∂ProbabilityTheory.gaussianReal 0 1 :=
      MeasureTheory.integral_nonneg (fun x => pow_nonneg (abs_nonneg x) k)
    linarith
  · linarith

/-- For each `k` and `n` there is `C > 0` such that `|E[Z_idx^k · f(Z)]| ≤ C` for every
`f : ℝⁿ → ℝ` with `|f| ≤ 1` and every coordinate `idx`, where `Z` is standard Gaussian on `ℝⁿ`.
The constant is `E[|Z₁|^k] + 1`. -/
lemma gaussian_product_moment_finite (k : ℕ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin n → ℝ) → ℝ), (∀ x, |f x| ≤ 1) →
    (∀ idx : Fin n, |∫ z : Fin n → ℝ, (z idx)^k * f (fun i => z i)
        ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)| ≤ C) := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  have h_int_1d : MeasureTheory.Integrable (fun z ↦ |z|^k) γ := by
    apply ProbabilityTheory.integrable_pow_abs_of_mem_interior_integrableExpSet
    rw [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  use (∫ z, |z|^k ∂γ) + 1
  constructor
  · have h_nonneg : 0 ≤ ∫ z, |z|^k ∂γ :=
      MeasureTheory.integral_nonneg (fun x => pow_nonneg (abs_nonneg x) k)
    linarith
  · intro f hf idx
    -- Lift to product measure: |z idx|^k is integrable on γn
    have h_int_prod : MeasureTheory.Integrable (fun z : Fin n → ℝ => |z idx|^k) γn := by
      have h := MeasureTheory.integrable_comp_eval (μ := fun _ => γ) (i := idx) h_int_1d
      convert h using 1
    have h_asm : MeasureTheory.AEStronglyMeasurable (fun z : ℝ => |z|^k) γ :=
      h_int_1d.aestronglyMeasurable
    -- |∫ z^k · f| ≤ ∫ |z^k · f| ≤ ∫ |z|^k · |f| ≤ ∫ |z|^k (since |f| ≤ 1)
    calc |∫ z, (z idx)^k * f z ∂γn|
        ≤ ∫ z, |(z idx)^k * f z| ∂γn := MeasureTheory.abs_integral_le_integral_abs
      _ = ∫ z, |z idx|^k * |f z| ∂γn :=
          congrArg (fun h : (Fin n → ℝ) → ℝ => ∫ z, h z ∂γn)
            (funext fun z => by rw [abs_mul, abs_pow])
      _ ≤ ∫ z, |z idx|^k ∂γn := by
          have hle (z : Fin n → ℝ) : |z idx|^k * |f z| ≤ |z idx|^k :=
            mul_le_of_le_one_right (pow_nonneg (abs_nonneg (z idx)) k) (hf z)
          exact MeasureTheory.integral_mono_of_nonneg
            (f := fun z : Fin n → ℝ => |z idx|^k * |f z|)
            (g := fun z : Fin n → ℝ => |z idx|^k)
            (Filter.Eventually.of_forall fun z =>
              mul_nonneg (pow_nonneg (abs_nonneg (z idx)) k) (abs_nonneg (f z)))
            h_int_prod (Filter.Eventually.of_forall hle)
      _ = ∫ z, |z|^k ∂γ :=
        MeasureTheory.integral_comp_eval (μ := fun _ => γ) (i := idx) (f := fun z => |z|^k) h_asm
      _ ≤ (∫ z, |z|^k ∂γ) + 1 := le_add_of_nonneg_right zero_le_one




end Gaussian
