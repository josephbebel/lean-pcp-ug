import Gaussian.OU.PolynomialGrowth.PathBounds
import Gaussian.OU.KernelDerivatives
import Gaussian.IBP.PolyGrowth.Arithmetic
import Gaussian.IBP.PolyGrowth.SectionBounds
import Gaussian.IBP.PolyGrowth.OneDim
import Gaussian.IBP.PolyGrowth.Coordinate
import Gaussian.IBP.PolyGrowth.OUPaths
import Gaussian.CDF.Derivatives
import Gaussian.Calculus.Gradient.Bridge
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Time derivatives of the Ornstein–Uhlenbeck semigroup

Under polynomial growth hypotheses on the derivatives of `f`, the semigroup satisfies
`∂_t P_t f = Δ(P_t f) - ⟨x, ∇(P_t f)⟩` (`ornsteinUhlenbeck_deriv`), obtained by differentiating
under the integral and applying Gaussian integration by parts. The file also gives the time
derivative of `v_t = Φ⁻¹ ∘ P_t f` (`v_t_deriv`).
-/

open Finset

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 600000

/-- `A + B * u ≤ (A + B) * (1 + u)` when `A, B, u ≥ 0`. -/
private lemma add_mul_le_add_mul_one_add (A B u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) :
    A + B * u ≤ (A + B) * (1 + u) := by
  have h : (A + B) * (1 + u) - (A + B * u) = B + A * u := by ring
  have h_nn : 0 ≤ B + A * u := add_nonneg hB (mul_nonneg hA hu)
  linarith

/-- `exp(-t)² = exp(-2t)`. -/
private lemma exp_neg_sq (t : ℝ) : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- If `f` is C³, then `y ↦ gradient' f y i` is C². -/
private lemma contDiff_gradient'_of_contDiff_three {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 3 f) (i : Fin n) : ContDiff ℝ 2 (fun y => gradient' f y i) := by
  have hfderiv_c2 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have h_apply_c2 : ContDiff ℝ 2 (fun y => fderiv ℝ f y (Pi.single i 1)) :=
    hfderiv_c2.clm_apply contDiff_const
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have h_eq : (fun y => gradient' f y i) = fun y => fderiv ℝ f y (Pi.single i 1) := by
    ext y; exact gradient'_apply_eq_fderiv_pi_single f y (hf_diff y) i
  rw [h_eq]; exact h_apply_c2

/-- Chain-rule bound for derivatives along an Ornstein–Uhlenbeck-type path: from
`‖fderiv g z‖ ≤ |σ| * ‖fderiv h (Y z)‖`, `‖fderiv h (Y z)‖ ≤ n * C * (1 + ‖Y z‖^m)` and
`1 + ‖Y z‖^m ≤ 2 * (2K)^m * (1 + ‖z‖^m)`, conclude
`‖fderiv g z‖ ≤ 4 * |σ| * n * C * (2K)^m * (1 + ‖z‖^m)` (stated for real numbers standing for
these norms). -/
private lemma fderiv_chain_poly_bound (σ : ℝ) (n : ℕ) (C K m : ℝ) (fderiv_g fderiv_h Yz_norm z_norm : ℝ)
    (hC_pos : 0 < C) (hK_pos : 0 < K)
    (h_chain : fderiv_g ≤ |σ| * fderiv_h)
    (h_fderiv : fderiv_h ≤ (n : ℝ) * C * (1 + Yz_norm ^ m))
    (h_rpow : 1 + Yz_norm ^ m ≤ 2 * (2 * K) ^ m * (1 + z_norm ^ m))
    (hz_norm_nn : 0 ≤ z_norm) :
    fderiv_g ≤ 4 * |σ| * (n : ℝ) * C * (2 * K) ^ m * (1 + z_norm ^ m) := by
  calc fderiv_g ≤ |σ| * fderiv_h := h_chain
    _ ≤ |σ| * ((n : ℝ) * C * (1 + Yz_norm ^ m)) := by
        apply mul_le_mul_of_nonneg_left h_fderiv (abs_nonneg _)
    _ ≤ |σ| * ((n : ℝ) * C * (2 * (2 * K) ^ m * (1 + z_norm ^ m))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply mul_le_mul_of_nonneg_left h_rpow
        apply mul_nonneg (Nat.cast_nonneg _) (le_of_lt hC_pos)
    _ = 2 * |σ| * (n : ℝ) * C * (2 * K) ^ m * (1 + z_norm ^ m) := by ring
    _ ≤ 4 * |σ| * (n : ℝ) * C * (2 * K) ^ m * (1 + z_norm ^ m) := by
        have h2_le_4 : (2 : ℝ) ≤ 4 := by norm_num
        have h_all_nn : 0 ≤ |σ| * (n : ℝ) * C * (2 * K) ^ m * (1 + z_norm ^ m) := by
          apply mul_nonneg; apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
          · exact abs_nonneg _
          · exact Nat.cast_nonneg _
          · exact le_of_lt hC_pos
          · exact Real.rpow_nonneg (by linarith) _
          · linarith [Real.rpow_nonneg hz_norm_nn m]
        linarith

/-- Polynomial growth of `gradient' f` along a path `Y`: if
`‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)` for all `i, y` and `‖Y z‖^m ≤ 2^m * (a^m + (b * ‖z‖)^m)`
for all `z`, then `‖gradient' f (Y z) i‖ ≤ K * (1 + ‖z‖^m)` for all `i, z`, where
`K = C * (1 + 2^m * a^m) + C * (2^m * b^m)`. -/
private lemma gradient_poly_bound_composed {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (Y : (Fin n → ℝ) → (Fin n → ℝ)) (C m a b : ℝ)
    (hC_pos : 0 < C) (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b)
    (h_grad_bound : ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hY_rpow : ∀ z, ‖Y z‖ ^ m ≤ (2 : ℝ) ^ m * (a ^ m + (b * ‖z‖) ^ m))
    (i : Fin n) (z : Fin n → ℝ) :
    ‖gradient' f (Y z) i‖ ≤
      (C * (1 + (2 : ℝ) ^ m * a ^ m) + C * ((2 : ℝ) ^ m * b ^ m)) * (1 + ‖z‖ ^ m) := by
  set K : ℝ := C * (1 + (2 : ℝ) ^ m * a ^ m) + C * ((2 : ℝ) ^ m * b ^ m)
  have h_base : ‖gradient' f (Y z) i‖ ≤ C * (1 + ‖Y z‖ ^ m) := by
    simpa using h_grad_bound i (Y z)
  have h_step : C * (1 + ‖Y z‖ ^ m) ≤ C * (1 + (2 : ℝ) ^ m * (a ^ m + (b * ‖z‖) ^ m)) := by
    have : 1 + ‖Y z‖ ^ m ≤ 1 + (2 : ℝ) ^ m * (a ^ m + (b * ‖z‖) ^ m) := by linarith [hY_rpow z]
    exact mul_le_mul_of_nonneg_left this (le_of_lt hC_pos)
  have hb_factor : (b * ‖z‖) ^ m = (b ^ m) * (‖z‖ ^ m) := by
    simpa [mul_assoc] using (Real.mul_rpow hb_nn (norm_nonneg z) (z := m))
  have hz_nonneg : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) _
  have h_alg : C * (1 + (2 : ℝ) ^ m * (a ^ m + (b * ‖z‖) ^ m)) ≤ K * (1 + ‖z‖ ^ m) := by
    set A : ℝ := C * (1 + (2 : ℝ) ^ m * a ^ m)
    set B : ℝ := C * ((2 : ℝ) ^ m * b ^ m)
    have hA_nonneg : 0 ≤ A := mul_nonneg (le_of_lt hC_pos) (by positivity)
    have hB_nonneg : 0 ≤ B := mul_nonneg (le_of_lt hC_pos) (by positivity)
    have h_expand : C * (1 + (2 : ℝ) ^ m * (a ^ m + (b * ‖z‖) ^ m)) = A + B * (‖z‖ ^ m) := by
      simp only [hb_factor, mul_add, mul_one]; ring
    have h_le : A + B * (‖z‖ ^ m) ≤ (A + B) * (1 + ‖z‖ ^ m) :=
      add_mul_le_add_mul_one_add A B (‖z‖ ^ m) hA_nonneg hB_nonneg hz_nonneg
    simpa [h_expand] using h_le
  exact (h_base.trans h_step).trans h_alg

/-- If `b ≤ K * (1 + u^m)` and `0 ≤ a ≤ u`, with `K ≥ 0` and `m ≥ 0`, then
`a * ‖b‖ ≤ (2 * K) * (1 + u^(m+1))`. -/
private lemma norm_coord_mul_poly_bound (K m u a : ℝ) (b : ℝ)
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hu : 0 ≤ u) (ha_nn : 0 ≤ a) (ha : a ≤ u)
    (hb : b ≤ K * (1 + u ^ m)) :
    a * b ≤ (2 * K) * (1 + u ^ (m + 1)) := by
  let m' := m + 1
  have hm' : m' = m + 1 := rfl
  have hm_sum_ne : m + (1 : ℝ) ≠ 0 := by linarith
  have hmul' : u ^ m' = (u ^ m) * u := by
    have : u ^ (m + (1 : ℝ)) = u ^ m * u ^ (1 : ℝ) := Real.rpow_add' hu hm_sum_ne
    simpa [m', Real.rpow_one] using this
  have hmul : u * (u ^ m) = u ^ m' := by rw [mul_comm, hmul']
  have h_norm_le_one_add : u ≤ 1 + u ^ m' := by
    by_cases h : u ≤ 1
    · have hpow : 0 ≤ u ^ m' := Real.rpow_nonneg hu m'
      linarith
    · have hu1 : 1 ≤ u := le_of_not_ge h
      have : u ≤ u ^ m' := by
        have : u ^ (1 : ℝ) ≤ u ^ m' := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
        simpa [Real.rpow_one] using this
      linarith
  calc
    a * b ≤ a * (K * (1 + u ^ m)) := by
      exact mul_le_mul_of_nonneg_left hb ha_nn
    _ ≤ u * (K * (1 + u ^ m)) := by
      exact mul_le_mul_of_nonneg_right ha (by positivity)
    _ = K * (u + u ^ m') := by
      have h : u * K * u ^ m = K * u ^ m' := by rw [← hmul]; ring
      ring_nf; rw [h]
    _ ≤ K * ((1 + u ^ m') + (1 + u ^ m')) := by
      have : u + u ^ m' ≤ (1 + u ^ m') + (1 + u ^ m') := by
        have hpow_le : u ^ m' ≤ 1 + u ^ m' := by linarith [Real.rpow_nonneg hu m']
        linarith [h_norm_le_one_add, hpow_le]
      exact mul_le_mul_of_nonneg_left this hK
    _ = (2 * K) * (1 + u ^ m') := by ring

/-- If `‖g z i‖ ≤ K * (1 + ‖z‖^m)` for all `z` (with `K, m ≥ 0`) and `g · i` is a.e. strongly
measurable, then `z ↦ z i * g z i` is integrable under the standard Gaussian measure `γn`. -/
private lemma integrable_coord_mul_poly_growth {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → Fin n → ℝ)
    (K m : ℝ) (γn : MeasureTheory.Measure (Fin n → ℝ))
    (hK_nn : 0 ≤ K) (hm_nn : 0 ≤ m)
    (h_bound : ∀ z, ‖g z i‖ ≤ K * (1 + ‖z‖ ^ m))
    (h_meas : AEStronglyMeasurable (fun z => g z i) γn)
    [MeasureTheory.IsProbabilityMeasure γn]
    (h_poly_int : ∀ C (m' : ℝ), 0 ≤ m' → Integrable (fun z => C * (1 + ‖z‖ ^ m')) γn) :
    Integrable (fun z => z i * g z i) γn := by
  let m' : ℝ := m + 1
  have hm'_nn : 0 ≤ m' := by linarith
  have h_norm_bound : ∀ z, ‖z i * g z i‖ ≤ (2 * K) * (1 + ‖z‖ ^ m') := fun z =>
    calc ‖z i * g z i‖
        ≤ ‖z i‖ * ‖g z i‖ := norm_mul_le _ _
      _ ≤ (2 * K) * (1 + ‖z‖ ^ m') := norm_coord_mul_poly_bound K m ‖z‖ ‖z i‖
          ‖g z i‖ hK_nn hm_nn (norm_nonneg z) (norm_nonneg _)
          (norm_le_pi_norm z i) (h_bound z)
  have hdom : Integrable (fun z => (2 * K) * (1 + ‖z‖ ^ m')) γn := h_poly_int (2 * K) m' hm'_nn
  have hmeas : AEStronglyMeasurable (fun z => z i * g z i) γn :=
    (measurable_pi_apply i).aestronglyMeasurable.mul h_meas
  exact Integrable.mono' hdom hmeas (ae_of_all _ h_norm_bound)

/-- For `f` of class `C³` and the affine path `Y z = ρ • x + σ • z`, the map
`z ↦ gradient' f (Y z) i` is a.e. strongly measurable, since it equals the measurable map
`z ↦ fderiv ℝ f (Y z) (Pi.single i 1)`. -/
private lemma aestronglyMeasurable_gradient_composed {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (ρ σ : ℝ) (x : Fin n → ℝ) (i : Fin n) (γn : MeasureTheory.Measure (Fin n → ℝ))
    (hf_smooth : ContDiff ℝ 3 f) :
    let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z j => ρ * x j + σ * z j
    AEStronglyMeasurable (fun z => gradient' f (Y z) i) γn := by
  intro Y
  have h_fderiv_meas :
      Measurable (fun y : (Fin n → ℝ) => fderiv ℝ f y (Pi.single i (1 : ℝ))) := by
    simpa using (measurable_fderiv_apply_const (𝕜 := ℝ) (f := f) (Pi.single i (1 : ℝ)))
  have hY_meas : Measurable Y := by
    have hY_cont : Continuous Y := by
      have h1 : Continuous fun z : (Fin n → ℝ) => ρ • x := continuous_const
      have h2 : Continuous fun z : (Fin n → ℝ) => σ • z := by
        refine continuous_pi ?_
        intro j
        exact continuous_const.mul (continuous_apply j)
      have hY_eq : Y = fun z => ρ • x + σ • z := by
        ext z j; simp [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hY_eq]; exact h1.add h2
    exact hY_cont.measurable
  have hmeas' : Measurable (fun z : (Fin n → ℝ) => fderiv ℝ f (Y z) (Pi.single i (1 : ℝ))) :=
    h_fderiv_meas.comp hY_meas
  have h_ae :
      (fun z : (Fin n → ℝ) => gradient' f (Y z) i) =ᵐ[γn]
        fun z => fderiv ℝ f (Y z) (Pi.single i (1 : ℝ)) := by
    refine ae_of_all _ ?_
    intro z
    simpa using (gradient_eq_fderiv i (hf_smooth.differentiable (by decide) (Y z)))
  exact (hmeas'.aestronglyMeasurable.congr h_ae.symm)

/-- Time derivative of the Ornstein–Uhlenbeck semigroup in integral form: for `t > 0` and `f` of
class `C³` with values in `[0,1]` and polynomially growing gradient,
`∂ₜ P_t f(x) = ∫ (-ρ ∑ᵢ xᵢ ∂ᵢf(Y z) + (e^{-2t}/σ) ∑ᵢ zᵢ ∂ᵢf(Y z)) dγⁿ(z)`, where `ρ = e^{-t}`,
`σ = √(1 - e^{-2t})` and `Y z = ρ x + σ z`.

The integrand is the time derivative of `f(ρ(t) x + σ(t) z)`; the proof differentiates under the
integral sign with `hasDerivAt_gaussianIntegral_of_polynomial_growth`. `ornsteinUhlenbeck_deriv`
turns this form into the generator formula. -/
lemma ornsteinUhlenbeck'_hasDerivAt_t {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => ρ * x i + σ * z i
    HasDerivAt (fun s => ornsteinUhlenbeck' n s f x)
      (∫ z, (-ρ * ∑ i, x i * gradient' f (Y z) i +
            (Real.exp (-2*t) / σ) * ∑ i, z i * gradient' f (Y z) i) ∂γn) t := by
  intro ρ σ γn Y
  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth
  let F' : (Fin n → ℝ) → ℝ := fun z =>
    -ρ * ∑ i, x i * gradient' f (Y z) i + (Real.exp (-2*t) / σ) * ∑ i, z i * gradient' f (Y z) i
  show HasDerivAt (fun s => ornsteinUhlenbeck' n s f x) (∫ z, F' z ∂γn) t
  classical
  let ε : ℝ := t / 2
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  -- Integrand as a function of time and noise variable
  let Path : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s z =>
    (Real.exp (-s)) • x + (Real.sqrt (1 - Real.exp (-2 * s))) • z
  let F : ℝ → (Fin n → ℝ) → ℝ := fun s z => f (Path s z)
  let Fd : ℝ → (Fin n → ℝ) → ℝ := fun s z =>
    (-Real.exp (-s)) * ∑ i, x i * gradient' f (Path s z) i
      + (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * ∑ i, z i * gradient' f (Path s z) i
  -- Unfold ornsteinUhlenbeck' into integral representation
  have hF_repr : (fun s => ornsteinUhlenbeck' n s f x) = fun s => ∫ z, F s z ∂γn := by
    ext s
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    have h_exp_sq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by simp [sq, ← Real.exp_add]; ring
    simp only [F, Path, γn, h_exp_sq]; congr 1
  -- Continuity in z
  have hF_cont : ∀ s, Continuous (F s ·) := by
    intro s
    have hPath_cont : Continuous (Path s ·) := by
      simpa [Path] using continuous_affine_const_add_smul (Real.exp (-s) • x)
        (Real.sqrt (1 - Real.exp (-2 * s)))
    change Continuous (f ∘ fun x => Path s x)
    exact hf_smooth.continuous.comp hPath_cont
  -- Integrability at t
  have hF_int_at : Integrable (F t ·) γn := by
    have hmeas : AEStronglyMeasurable (F t ·) γn := (hF_cont t).aestronglyMeasurable
    have hone : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) γn := integrable_const 1
    refine Integrable.mono hone hmeas ?_
    refine ae_of_all _ ?_
    intro z
    have hz : 0 ≤ f (Path t z) ∧ f (Path t z) ≤ 1 := hf (Path t z)
    simpa [F, Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2
  -- Continuity of derivative integrand at t
  have hFd_cont_at : Continuous (fun z => Fd t z) := by
    have hgrad_cont : ∀ i, Continuous fun y : Fin n → ℝ => gradient' f y i :=
      fun i => continuous_gradient' f (contDiff_two_of_three hf_smooth) i
    have hPath_cont : Continuous (Path t ·) := by
      simpa [Path] using continuous_affine_const_add_smul (Real.exp (-t) • x)
        (Real.sqrt (1 - Real.exp (-2 * t)))
    have hgradPath_cont : ∀ i, Continuous fun z : Fin n → ℝ => gradient' f (Path t z) i :=
      fun i => (hgrad_cont i).comp hPath_cont
    have hSumX : Continuous fun z : Fin n → ℝ => ∑ i : Fin n, x i * gradient' f (Path t z) i :=
      continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (hgradPath_cont i))
    have hSumZ : Continuous fun z : Fin n → ℝ => ∑ i : Fin n, z i * gradient' f (Path t z) i :=
      continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).mul (hgradPath_cont i))
    have h1 : Continuous fun z : Fin n → ℝ => (-Real.exp (-t)) * ∑ i : Fin n, x i * gradient' f (Path t z) i :=
      continuous_const.mul hSumX
    have h2 : Continuous fun z : Fin n → ℝ =>
        (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) * ∑ i : Fin n, z i * gradient' f (Path t z) i :=
      continuous_const.mul hSumZ
    change Continuous
      ((fun z : Fin n → ℝ =>
          (-Real.exp (-t)) * ∑ i : Fin n, x i * gradient' f (Path t z) i) +
        fun z : Fin n → ℝ =>
          (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) *
            ∑ i : Fin n, z i * gradient' f (Path t z) i)
    exact h1.add h2
  -- Uniform polynomial bound on derivative integrand
  let ρmax : ℝ := Real.exp (-t / 2)
  let σmin : ℝ := Real.sqrt (1 - Real.exp (-t))
  let kmax : ℝ := Real.exp (-t) / σmin
  let A : ℝ := ρmax * ‖x‖
  let C0 : ℝ := 1 + (2 : ℝ) ^ m_grad * (A ^ m_grad) + (2 : ℝ) ^ m_grad
  let K : ℝ := C_grad * C0
  let Cbound : ℝ := 2 * (n : ℝ) * K * (ρmax * ‖x‖ + kmax)
  have h_bound : ∀ z, ∀ s ∈ Metric.ball t ε, ‖Fd s z‖ ≤ Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
    intro z s hs
    obtain ⟨hs_abs, hs_lower, hs_ge, hs_pos⟩ := mem_ball_half_props ht (by simpa [ε] using hs)

    have hρ_le : Real.exp (-s) ≤ ρmax := by
      have h_s_le : -s ≤ -t / 2 := by linarith
      exact Real.exp_le_exp.2 h_s_le

    have hExp2_le : Real.exp (-2 * s) ≤ Real.exp (-t) := by
      have : -2 * s ≤ -t := by linarith [hs_ge]
      simpa using (Real.exp_le_exp.2 this)

    have hσmin_pos : 0 < σmin := by
      have ht2 : 0 < t / 2 := by linarith [ht]
      have hpos : 0 < 1 - Real.exp (-t) := by
        have hpos' : 0 < 1 - Real.exp (-2 * (t / 2)) :=
          one_sub_exp_neg_two_t_pos (t / 2) ht2
        have : (-2 : ℝ) * (t / 2) = -t := by ring
        simpa [this] using hpos'
      simpa [σmin] using Real.sqrt_pos.mpr hpos

    have hσmin_le : σmin ≤ Real.sqrt (1 - Real.exp (-2 * s)) := by
      have : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * s) := by linarith [hExp2_le]
      simpa [σmin] using Real.sqrt_le_sqrt this

    have hratio_le : Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)) ≤ kmax := by
      have h1 :
          Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)) ≤ Real.exp (-2 * s) / σmin := by
        exact div_le_div_of_nonneg_left (by positivity) hσmin_pos hσmin_le
      have h2 : Real.exp (-2 * s) / σmin ≤ Real.exp (-t) / σmin := by
        exact div_le_div_of_nonneg_right hExp2_le (le_of_lt hσmin_pos)
      simpa [kmax] using h1.trans h2

    have hσ_le_one : Real.sqrt (1 - Real.exp (-2 * s)) ≤ 1 := by
      have : 1 - Real.exp (-2 * s) ≤ (1 : ℝ) := by linarith [Real.exp_pos (-2 * s)]
      simpa using (Real.sqrt_le_sqrt this)

    have hPath_norm : ‖Path s z‖ ≤ A + ‖z‖ := by
      have h0 : ‖Path s z‖ ≤ ‖(Real.exp (-s)) • x‖ + ‖(Real.sqrt (1 - Real.exp (-2 * s))) • z‖ := by
        simpa [Path] using norm_add_le _ _
      have hA : ‖(Real.exp (-s)) • x‖ ≤ A := by
        have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
        have := mul_le_mul_of_nonneg_right hρ_le hx0
        -- `‖(exp(-s)) • x‖ = exp(-s) * ‖x‖`
        simpa [A, ρmax, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-s))] using this
      have hB : ‖(Real.sqrt (1 - Real.exp (-2 * s))) • z‖ ≤ ‖z‖ := by
        have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
        have := mul_le_mul_of_nonneg_right hσ_le_one hz0
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul] using this
      exact h0.trans (add_le_add hA hB)

    have h_one_add_rpow :
        1 + ‖Path s z‖ ^ m_grad ≤ C0 * (1 + ‖z‖ ^ m_grad) := by
      simpa [C0] using one_add_rpow_norm_le_of_norm_le_const_add (Path s z) z A m_grad
        (by positivity) hm_grad_nn hPath_norm

    have h_grad_bd : ∀ i, ‖gradient' f (Path s z) i‖ ≤ K * (1 + ‖z‖ ^ m_grad) := by
      intro i
      have hbase : ‖gradient' f (Path s z) i‖ ≤ C_grad * (1 + ‖Path s z‖ ^ m_grad) := by
        simpa [Path] using h_grad_bound i (Path s z)
      have hstep : C_grad * (1 + ‖Path s z‖ ^ m_grad) ≤ C_grad * (C0 * (1 + ‖z‖ ^ m_grad)) := by
        exact mul_le_mul_of_nonneg_left h_one_add_rpow (le_of_lt hC_grad_pos)
      have : C_grad * (C0 * (1 + ‖z‖ ^ m_grad)) = K * (1 + ‖z‖ ^ m_grad) := by
        simp [K, mul_assoc]
      exact hbase.trans (by simpa [this] using hstep)

    -- Bound the two sums appearing in `Fd`.
    have hSumX_abs :
        |∑ i : Fin n, x i * gradient' f (Path s z) i| ≤ (n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad)) := by
      apply abs_sum_coord_mul_le
      intro i
      simpa [Real.norm_eq_abs] using h_grad_bd i

    have hSumZ_abs :
        |∑ i : Fin n, z i * gradient' f (Path s z) i| ≤ (n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad)) := by
      apply abs_sum_coord_mul_le
      intro i
      simpa [Real.norm_eq_abs] using h_grad_bd i

    have hFd_le :
        ‖Fd s z‖ ≤
          ρmax * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
      -- Expand `Fd` and apply triangle inequality.
      have hρ_abs : |Real.exp (-s)| ≤ ρmax := by
        have : Real.exp (-s) ≤ ρmax := hρ_le
        simpa [abs_of_pos (Real.exp_pos (-s)), ρmax] using this
      have hratio_abs :
          |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| ≤ kmax := by
        have hnonneg :
            0 ≤ Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)) := by
          exact div_nonneg (le_of_lt (Real.exp_pos _)) (Real.sqrt_nonneg _)
        rw [abs_of_nonneg hnonneg]
        exact hratio_le
      have htri :
          |(-Real.exp (-s)) * (∑ i : Fin n, x i * gradient' f (Path s z) i) +
              (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) *
                (∑ i : Fin n, z i * gradient' f (Path s z) i)| ≤
            |Real.exp (-s)| * |∑ i : Fin n, x i * gradient' f (Path s z) i| +
              |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| *
                |∑ i : Fin n, z i * gradient' f (Path s z) i| := by
        calc
          |(-Real.exp (-s)) * (∑ i : Fin n, x i * gradient' f (Path s z) i) +
                  (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) *
                    (∑ i : Fin n, z i * gradient' f (Path s z) i)| ≤
              |(-Real.exp (-s)) * (∑ i : Fin n, x i * gradient' f (Path s z) i)| +
                |(Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) *
                    (∑ i : Fin n, z i * gradient' f (Path s z) i)| :=
            abs_add_le _ _
          _ = |Real.exp (-s)| * |∑ i : Fin n, x i * gradient' f (Path s z) i| +
                |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| *
                  |∑ i : Fin n, z i * gradient' f (Path s z) i| := by
                simp only [neg_mul, abs_neg, abs_mul, abs_exp, mul_comm, mul_neg]

      have hSx_abs' :
          |∑ i : Fin n, x i * gradient' f (Path s z) i| ≤ (n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad)) :=
        hSumX_abs
      have hSz_abs' :
          |∑ i : Fin n, z i * gradient' f (Path s z) i| ≤ (n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad)) :=
        hSumZ_abs
      have h1 :
          |Real.exp (-s)| * |∑ i : Fin n, x i * gradient' f (Path s z) i| ≤
            ρmax * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
        exact mul_le_mul hρ_abs hSx_abs' (abs_nonneg _) (by positivity)
      have h2 :
          |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| *
              |∑ i : Fin n, z i * gradient' f (Path s z) i| ≤
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
        exact mul_le_mul hratio_abs hSz_abs' (abs_nonneg _) (by positivity)
      have : ‖Fd s z‖ ≤
          ρmax * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
        simpa [Fd, Real.norm_eq_abs] using (htri.trans (add_le_add h1 h2))
      exact this

    -- Convert `(1+‖z‖^m)` and `‖z‖*(1+‖z‖^m)` to `1+‖z‖^(m+1)`.
    have h_one_add :
        1 + ‖z‖ ^ m_grad ≤ 2 * (1 + ‖z‖ ^ (m_grad + 1)) :=
      one_add_rpow_le_two_mul_one_add_rpow_succ hm_grad_nn (by positivity)
    have h_mul :
        ‖z‖ * (1 + ‖z‖ ^ m_grad) ≤ 2 * (1 + ‖z‖ ^ (m_grad + 1)) :=
      r_mul_one_add_rpow_le_two_mul_one_add_rpow_succ hm_grad_nn (by positivity)

    have hterm1 :
        ρmax * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
          (ρmax * ((n : ℝ) * ‖x‖ * K)) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) := by
      have := factor_product_bound (c := ρmax) (n := (n : ℝ) * ‖x‖) (v := 1) (K := K) (bound' := 2)
        (by positivity) (by positivity) (by positivity) (by simpa using h_one_add)
      simpa only [one_mul, mul_one] using this

    have hterm2 :
        kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
          (kmax * ((n : ℝ) * K)) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) :=
      factor_product_bound (c := kmax) (n := (n : ℝ)) (v := ‖z‖) (K := K) (bound' := 2)
        (by positivity) (by positivity) (by positivity) h_mul

    have hsum :
        ρmax * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
          Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
      -- both terms are bounded by `... * (2*(1+r^(m+1)))`; combine and simplify.
      have hsum' :
          ρmax * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
              kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
            (ρmax * ((n : ℝ) * ‖x‖ * K) + kmax * ((n : ℝ) * K)) *
              (2 * (1 + ‖z‖ ^ (m_grad + 1))) := by
        have h_add := add_le_add hterm1 hterm2
        have h_eq : ρmax * ((n : ℝ) * ‖x‖ * K) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) +
            kmax * ((n : ℝ) * K) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) =
            (ρmax * ((n : ℝ) * ‖x‖ * K) + kmax * ((n : ℝ) * K)) *
              (2 * (1 + ‖z‖ ^ (m_grad + 1))) := by ring
        exact h_eq ▸ h_add
      have : (ρmax * ((n : ℝ) * ‖x‖ * K) + kmax * ((n : ℝ) * K)) *
              (2 * (1 + ‖z‖ ^ (m_grad + 1))) =
            Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
        simp [Cbound]; ring
      exact hsum'.trans (by simp only [this, le_refl])

    exact hFd_le.trans hsum

  -- Existence of the derivative of `F(·, z)` on `ball t ε`.
  have h_diff : ∀ z, ∀ s ∈ Metric.ball t ε, HasDerivAt (F · z) (Fd s z) s := by
    intro z s hs
    -- `s > t/2 > 0`, so `σ(s) ≠ 0` and `hasDerivAt_sigma` applies.
    obtain ⟨hs_abs, hs_lower, hs_ge, hs_pos⟩ := mem_ball_half_props ht (by simpa [ε] using hs)

    let Path1 : ℝ → (Fin n → ℝ) := fun u => Path u z
    let Path1'_s : Fin n → ℝ := fun j =>
      (-Real.exp (-s)) * x j +
        (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z j
    have hPath1 : HasDerivAt Path1 Path1'_s s := by
      rw [hasDerivAt_pi]
      intro j
      have h_rho := hasDerivAt_rho s
      have h_sigma := hasDerivAt_sigma s hs_pos
      have h1 :
          HasDerivAt (fun u => Real.exp (-u) * x j) (-Real.exp (-s) * x j) s :=
        h_rho.mul_const (x j)
      have h2 :
          HasDerivAt (fun u => Real.sqrt (1 - Real.exp (-2 * u)) * z j)
            ((Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z j) s := by
        simpa using (h_sigma.mul_const (z j))
      have h3 := h1.add h2
      change
        HasDerivAt
          ((fun u => Real.exp (-u) * x j) +
            fun u => Real.sqrt (1 - Real.exp (-2 * u)) * z j)
          (-Real.exp (-s) * x j +
            Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)) * z j) s
      exact h3

    have hf_diff_at : DifferentiableAt ℝ f (Path1 s) :=
      hf_smooth.differentiable (by decide) (Path1 s)
    have h_chain := hf_diff_at.hasFDerivAt.comp_hasDerivAt s hPath1

    -- Rewrite the derivative `fderiv` in terms of coordinate gradients.
    have h_fderiv_eq :
        fderiv ℝ f (Path1 s) Path1'_s = ∑ j : Fin n, Path1'_s j * gradient' f (Path1 s) j := by
      have h_decomp :
          Path1'_s = ∑ j : Fin n, Path1'_s j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, mul_one]
        · intro j _ hjk
          simp [hjk.symm]
        · intro hk
          exact (hk (Finset.mem_univ k)).elim
      conv_lhs => rw [h_decomp]
      rw [map_sum]
      congr 1; ext j
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
      rw [gradient_eq_fderiv (j := j) hf_diff_at]

    have h_goal :
        fderiv ℝ f (Path1 s) Path1'_s =
          (-Real.exp (-s)) * ∑ i : Fin n, x i * gradient' f (Path1 s) i +
            (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) *
              ∑ i : Fin n, z i * gradient' f (Path1 s) i := by
      rw [h_fderiv_eq]
      have hPath1'_expand : ∀ k, Path1'_s k = (-Real.exp (-s)) * x k +
          (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z k := by
        intro k; simp [Path1'_s]
      trans (∑ k : Fin n, ((-Real.exp (-s)) * x k * gradient' f (Path1 s) k +
            (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z k *
              gradient' f (Path1 s) k))
      · congr 1; ext k
        rw [hPath1'_expand]
        ring
      rw [Finset.sum_add_distrib]
      have h1 : ∑ k : Fin n, (-Real.exp (-s)) * x k * gradient' f (Path1 s) k =
          (-Real.exp (-s)) * ∑ k : Fin n, x k * gradient' f (Path1 s) k := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
      have h2 : ∑ k : Fin n, (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z k *
          gradient' f (Path1 s) k =
          (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) *
            ∑ k : Fin n, z k * gradient' f (Path1 s) k := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
      rw [h1, h2]

    have hderiv : HasDerivAt (fun u => f (Path1 u)) (Fd s z) s := by
      have hPath1_s : Path1 s = Real.exp (-s) • x + Real.sqrt (1 - Real.exp (-2 * s)) • z := rfl
      have heq : Fd s z = fderiv ℝ f (Path1 s) Path1'_s := by
        simp only [Fd]
        have hPath_eq : Path s z = Path1 s := rfl
        simp_rw [hPath_eq]
        rw [h_goal]
      rw [heq]
      exact h_chain
    simpa [F, Path, Path1] using hderiv
  -- Differentiate under the integral sign.
  have hm_nn : 0 ≤ m_grad + 1 := by linarith [hm_grad_nn]
  have h_integral : HasDerivAt (fun s => ∫ z, F s z ∂γn) (∫ z, Fd t z ∂γn) t := by
    simpa [γn] using
      (hasDerivAt_gaussianIntegral_of_polynomial_growth (n := n) (F := F) (F' := Fd)
        (t₀ := t) (ε := ε) (C := Cbound) (m := m_grad + 1) hε_pos hm_nn
        hF_cont hF_int_at hFd_cont_at h_bound h_diff)
  -- Identify Fd t with F'
  have hFd_t : (fun z => Fd t z) = F' := by
    ext z
    have hPath_t : Path t z = Y z := by
      ext j; simp only [Path, Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ρ, σ]
    simp only [Fd, F', hPath_t, ρ, σ]
  simpa [hF_repr, hFd_t] using h_integral

set_option maxHeartbeats 1500000
/-- Derivative of the Ornstein–Uhlenbeck semigroup: for `t > 0` and `f` of class `C³` with
values in `[0,1]` whose gradient and Hessian entries have polynomial growth,
`∂ₜ(P_t f)(x) = Δ(P_t f)(x) - ⟨x, ∇(P_t f)(x)⟩`,
i.e. the OU generator `L = Δ - x·∇` applied to `P_t f`.

The formula follows from:
1. P_t f(x) = ∫ f(ρx + σz) dγ(z) with ρ = e^{-t}, σ = √(1-e^{-2t})
2. Taking d/dt under the integral and using chain rule (Leibniz rule)
3. Applying Gaussian integration by parts: E[z_i · g(z)] = E[∂_i g(z)]

The coefficients simplify due to:
- ρ'/ρ = -1 for the x·∇ term
- σ·σ'/ρ² = 1 for the Laplacian term (where σσ' = e^{-2t} = ρ²)

The statement also assumes polynomial growth of the third derivatives (`hf_third_growth`); the
proof does not use it. -/
lemma ornsteinUhlenbeck_deriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    -- Polynomial growth bounds on derivatives (needed for dominated convergence)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m)) :
    deriv (fun s => ornsteinUhlenbeck' n s f x) t =
      -∑ i, x i * gradient' (ornsteinUhlenbeck' n t f) x i +
      ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by
  /-
  Proof outline (Leibniz rule and Gaussian integration by parts)

  The definition is:
    `P_t f(x) = ∫ f(ρx + σz) dγⁿ(z)`
  where `ρ = exp(-t)` and `σ = √(1 - exp(-2t)) = √(1-ρ²)`.

  **Step 1**: Differentiate under the integral (Leibniz rule).
    d/dt P_t f(x) = ∫ d/dt[f(ρx + σz)] dγⁿ(z)

  **Step 2**: Chain rule for the integrand.
  Let y := ρx + σz. Then:
    d/dt f(y) = ⟨∇f(y), ρ'x + σ'z⟩ = ρ' ∑ᵢ xᵢ(∂ᵢf)(y) + σ' ∑ᵢ zᵢ(∂ᵢf)(y)

  Derivatives of the coefficients:
    - ρ' = -exp(-t) = -ρ, so ρ'/ρ = -1
    - σ' = exp(-2t)/σ

  **Step 3**: Relate ∫∇f dγ to ∇(P_t f).
  By chain rule: ∂/∂xⱼ P_t f(x) = ρ · ∫ (∂ⱼf)(ρx + σz) dγ
  So: ∫ (∂ⱼf) dγ = (1/ρ) · ∂ⱼ(P_t f)(x)

  First term becomes:
    ρ' ∑ᵢ xᵢ ∫(∂ᵢf) dγ = ρ' · (1/ρ) · ∑ᵢ xᵢ ∂ᵢ(P_t f)(x) = (ρ'/ρ) · ⟨x, ∇P_t f⟩ = -⟨x, ∇P_t f⟩

  **Step 4**: Apply Gaussian integration by parts to the second term.
  Using E[zᵢ g(z)] = E[∂ᵢg(z)] with g(z) = (∂ᵢf)(ρx + σz):
    ∂/∂zᵢ g(z) = σ · (∂ᵢᵢf)(ρx + σz)
  So: ∫ zᵢ(∂ᵢf) dγ = σ · ∫ (∂ᵢᵢf) dγ

  Similarly: ∂ᵢᵢ(P_t f)(x) = ρ² · ∫ (∂ᵢᵢf)(ρx + σz) dγ
  So: ∫ (∂ᵢᵢf) dγ = (1/ρ²) · ∂ᵢᵢ(P_t f)(x)

  The second term becomes:
    σ' ∑ᵢ ∫ zᵢ(∂ᵢf) dγ = σ' · σ · ∑ᵢ (1/ρ²) · ∂ᵢᵢ(P_t f)(x) = (σσ'/ρ²) · Δ(P_t f)

  **Step 5**: Compute σσ'/ρ².
    σσ' = σ · exp(-2t)/σ = exp(-2t)
    ρ² = exp(-2t)
    σσ'/ρ² = exp(-2t)/exp(-2t) = 1

  **Conclusion**:
    d/dt P_t f(x) = -⟨x, ∇P_t f(x)⟩ + Δ(P_t f)(x)
                 = -∑ᵢ xᵢ · ∂ᵢ(P_t f)(x) + ∑ᵢ ∂ᵢᵢ(P_t f)(x)

  This is the Ornstein–Uhlenbeck generator L = Δ - x·∇ applied to P_t f.
  -/
  set ρ := Real.exp (-t) with hρ_def
  set σ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hσ_sq_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos t ht
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos

  -- ρ² = exp(-2t)
  have hρ_sq : ρ^2 = Real.exp (-2*t) := by
    simp only [hρ_def, sq]
    rw [← Real.exp_add]
    congr 1; ring

  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => ρ * x i + σ * z i

  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth
  obtain ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bound⟩ := hf_hess_growth
  obtain ⟨C_third, m_third, hC_third_pos, hm_third_nn, h_third_bound⟩ := hf_third_growth

  /- The spatial identities use `gradient_ornsteinUhlenbeck'` and
  `gradient_ornsteinUhlenbeck_poly`; the time derivative uses
  `ornsteinUhlenbeck'_hasDerivAt_t`. The supplied polynomial growth bounds
  justify the derivative formulas and Gaussian integration-by-parts steps. -/

  -- `∫ ∂ᵢf(Y z) dγ = ρ⁻¹ ∂ᵢ(P_t f)(x)`, from `∂ᵢ(P_t f)(x) = ρ ∫ ∂ᵢf(Y z) dγ`
  -- (`gradient_ornsteinUhlenbeck'`).
  have h_grad_relation : ∀ i, ∫ z, gradient' f (Y z) i ∂γn =
      (1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i := fun i => by



    have h_key : gradient' (ornsteinUhlenbeck' n t f) x i = ρ * ∫ z, gradient' f (Y z) i ∂γn := by
      exact gradient_ornsteinUhlenbeck' f t x hf ht (contDiff_two_of_three hf_smooth)
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ i

    calc ∫ z, gradient' f (Y z) i ∂γn
        = (1/ρ) * (ρ * ∫ z, gradient' f (Y z) i ∂γn) := by field_simp [hρ_ne]
      _ = (1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i := by rw [h_key]

  -- Gaussian integration by parts: `∫ zᵢ ∂ᵢf(Y z) dγ = σ ∫ ∂ᵢ∂ᵢf(Y z) dγ`.
  have h_ibp : ∀ i, ∫ z, z i * gradient' f (Y z) i ∂γn =
      σ * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn := fun i => by
    let g : (Fin n → ℝ) → ℝ := fun z => gradient' f (Y z) i

    have hg_diff : Differentiable ℝ g := by
      have hY_diff : Differentiable ℝ Y := by
        intro z
        simp only [Y]
        apply DifferentiableAt.add
        · exact differentiableAt_const _
        · exact DifferentiableAt.mul (differentiableAt_const _) differentiableAt_id
      exact (differentiable_gradient' f (contDiff_two_of_three hf_smooth) i).comp hY_diff

    -- Growth of `g`: `‖Y z‖ ≤ K * (1 + ‖z‖)`, so `g(z) = ∂ᵢf(Y z)` grows polynomially in `‖z‖`.
    have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^m) := by
      set K := ou_growth_constant ρ σ x
      have hK_pos := ou_growth_constant_pos ρ σ x
      have h2K_pow_pos : 0 < (2 * K)^m_grad := Real.rpow_pos_of_pos (by linarith) m_grad
      have hC_pos : 0 < 2 * C_grad * (2 * K)^m_grad := by positivity
      refine ⟨2 * C_grad * (2 * K)^m_grad, m_grad, hC_pos, hm_grad_nn, fun z => ?_⟩
      have hY_eq : Y z = ρ • x + σ • z := by ext j; simp [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [g, hY_eq]
      exact gradient_ou_path_bound f ρ σ x z C_grad m_grad hC_grad_pos hm_grad_nn i h_grad_bound

    -- Growth of `fderiv g`: `‖fderiv g z‖ ≤ |σ| ‖fderiv (∂ᵢf) (Y z)‖`, bounded via the Hessian.
    have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m) := by
      by_cases hn : n = 0
      · -- `n = 0`: `Fin 0` is empty, so there is no index `i`.
        subst hn
        exact Fin.elim0 i
      · -- `n > 0`: chain rule and the Hessian bound.
        set K := ou_growth_constant ρ σ x
        have hK_pos := ou_growth_constant_pos ρ σ x
        have hK_ge_one := ou_growth_constant_ge_one ρ σ x
        have hC_pos : 0 < 4 * |σ| * (n : ℝ) * C_hess * (2 * K)^m_hess := by
          have h2K_pos : 0 < (2 * K)^m_hess := Real.rpow_pos_of_pos (by linarith) m_hess
          have hn_pos' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hσ_pos' : 0 < |σ| := abs_pos.mpr hσ_ne
          positivity
        refine ⟨4 * |σ| * (n : ℝ) * C_hess * (2 * K)^m_hess, m_hess, hC_pos, hm_hess_nn, fun z => ?_⟩

        let h : (Fin n → ℝ) → ℝ := fun y => gradient' f y i

        have hY_diff : Differentiable ℝ Y := by
          intro w; simp only [Y]
          apply DifferentiableAt.add (differentiableAt_const _)
          exact DifferentiableAt.mul (differentiableAt_const _) differentiableAt_id

        have hY_fderiv : ∀ w, fderiv ℝ Y w = σ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
          intro w
          have hY_eq : Y = fun v => ρ • x + σ • v := by
            ext v k; simp [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          simp only [hY_eq]
          exact fderiv_affine_const_add_smul (ρ • x) σ w

        have hh_diff : Differentiable ℝ h := by
          have hf_c1 : ContDiff ℝ 1 (fderiv ℝ f) := hf_smooth.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)
          have h_fderiv_apply_diff : Differentiable ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) :=
            hf_c1.differentiable (by norm_num) |>.clm_apply (differentiable_const _)
          have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)
          have h_eq : ∀ y, h y = fderiv ℝ f y (Pi.single i 1) := fun y => by
            simp only [h]; rw [gradient_eq_fderiv i (hf_diff y)]
          have h_diff_eq : h = fun y => fderiv ℝ f y (Pi.single i 1) := by ext y; exact h_eq y
          rw [h_diff_eq]; exact h_fderiv_apply_diff

        have hY_norm_bound : ∀ w, ‖Y w‖ ≤ K * (1 + ‖w‖) := fun w => by
          change ‖Y w‖ ≤ ou_growth_constant ρ σ x * (1 + ‖w‖)
          calc
            ‖Y w‖ = ‖ρ • x + σ • w‖ := by
              congr 1
            _ ≤ ou_growth_constant ρ σ x * (1 + ‖w‖) :=
              ou_path_norm_bound ρ σ x w

        -- Chain rule: fderiv g z = fderiv h (Y z) ∘ (σ • id)
        have h_chain : fderiv ℝ g z = (fderiv ℝ h (Y z)).comp (fderiv ℝ Y z) := by
          have hg_eq : g = h ∘ Y := rfl
          rw [hg_eq]; exact fderiv_comp z (hh_diff (Y z)) (hY_diff z)

        have h_norm_chain : ‖fderiv ℝ g z‖ ≤ |σ| * ‖fderiv ℝ h (Y z)‖ := by
          rw [h_chain, hY_fderiv z]
          calc ‖(fderiv ℝ h (Y z)).comp (σ • ContinuousLinearMap.id ℝ (Fin n → ℝ))‖
              ≤ ‖fderiv ℝ h (Y z)‖ * ‖σ • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ = ‖fderiv ℝ h (Y z)‖ * |σ| := by
                have : Nonempty (Fin n) := by
                  have : 0 < n := Nat.pos_of_ne_zero hn
                  exact Fin.pos_iff_nonempty.mp this
                have : Nontrivial (Fin n → ℝ) := Function.nontrivial
                have h1 : ‖σ • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ = |σ| * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ :=
                  norm_smul σ _
                rw [h1, ContinuousLinearMap.norm_id, mul_one]
            _ = |σ| * ‖fderiv ℝ h (Y z)‖ := mul_comm _ _

        have h_fderiv_h_bound : ‖fderiv ℝ h (Y z)‖ ≤ (n : ℝ) * C_hess * (1 + ‖Y z‖^m_hess) := by
          apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
          intro v
          have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)
          have h_grad_eq : ∀ y, gradient' h y = gradient' (gradient' f · i) y := fun y => rfl

          -- `|L w| ≤ ‖w‖ * ∑_j ‖L (Pi.single j 1)‖`
          have h_sum_bound : ∀ w, |fderiv ℝ h (Y z) w| ≤
              ‖w‖ * ∑ j : Fin n, ‖fderiv ℝ h (Y z) (Pi.single j 1)‖ := fun w => by
            -- Decompose w = ∑_j w_j * e_j
            have hw_decomp : w = ∑ j : Fin n, w j • (Pi.single j 1 : Fin n → ℝ) := by
              ext k
              simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk; simp [hjk.symm]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            calc |fderiv ℝ h (Y z) w|
                = |fderiv ℝ h (Y z) (∑ j : Fin n, w j • (Pi.single j 1 : Fin n → ℝ))| := by
                  conv_lhs => rw [hw_decomp]
              _ = |∑ j, fderiv ℝ h (Y z) (w j • (Pi.single j 1 : Fin n → ℝ))| := by rw [map_sum]
              _ ≤ ∑ j, |fderiv ℝ h (Y z) (w j • (Pi.single j 1 : Fin n → ℝ))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j, |w j| * ‖fderiv ℝ h (Y z) (Pi.single j 1)‖ := by
                  congr 1; ext j
                  rw [ContinuousLinearMap.map_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs]
              _ ≤ ∑ j, ‖w‖ * ‖fderiv ℝ h (Y z) (Pi.single j 1)‖ := by
                  apply Finset.sum_le_sum; intro j _
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  calc |w j| ≤ ‖w j‖ := le_of_eq (Real.norm_eq_abs _).symm
                    _ ≤ ‖w‖ := norm_le_pi_norm w j
              _ = ‖w‖ * ∑ j, ‖fderiv ℝ h (Y z) (Pi.single j 1)‖ := by rw [← Finset.mul_sum]
          have h_comp_eq : ∀ j, fderiv ℝ h (Y z) (Pi.single j 1) = gradient' h (Y z) j := fun j => by
            rw [gradient_eq_fderiv j (hh_diff (Y z))]
          have h_grad_h_bound : ∀ j, ‖gradient' h (Y z) j‖ ≤ C_hess * (1 + ‖Y z‖^m_hess) := fun j => by
            rw [h_grad_eq]; exact h_hess_bound i j (Y z)
          calc ‖fderiv ℝ h (Y z) v‖ = |fderiv ℝ h (Y z) v| := Real.norm_eq_abs _
            _ ≤ ‖v‖ * ∑ j, ‖fderiv ℝ h (Y z) (Pi.single j 1)‖ := h_sum_bound v
            _ = ‖v‖ * ∑ j, ‖gradient' h (Y z) j‖ := by simp_rw [h_comp_eq]
            _ ≤ ‖v‖ * ∑ j : Fin n, C_hess * (1 + ‖Y z‖^m_hess) := by
                apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                apply Finset.sum_le_sum; intro j _; exact h_grad_h_bound j
            _ = ‖v‖ * (n * C_hess * (1 + ‖Y z‖^m_hess)) := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            _ = n * C_hess * (1 + ‖Y z‖^m_hess) * ‖v‖ := by ring

        -- And ‖Y z‖ ≤ K * (1 + ‖z‖), so (1 + ‖Y z‖^m_hess) ≤ 2 * (2K)^m_hess * (1 + ‖z‖^m_hess)
        have hYz_rpow_bound : 1 + ‖Y z‖^m_hess ≤ 2 * (2 * K)^m_hess * (1 + ‖z‖^m_hess) :=
          one_add_rpow_norm_le_of_norm_le_mul_one_add (Y z) z K m_hess hK_ge_one hm_hess_nn
            (hY_norm_bound z)

        exact fderiv_chain_poly_bound σ n C_hess K m_hess ‖fderiv ℝ g z‖ ‖fderiv ℝ h (Y z)‖
          ‖Y z‖ ‖z‖ hC_hess_pos (by linarith : 0 < K) h_norm_chain h_fderiv_h_bound
          hYz_rpow_bound (norm_nonneg z)

    -- Gaussian integration by parts (`gaussianIBP_poly`).
    have h_ibp_applied := gaussianIBP_poly g i hg_diff hg_growth hg_grad_growth

    -- Chain rule: `gradient' g z j = σ * gradient' (gradient' f · i) (Y z) j`,
    -- as `∂Y_k/∂z_j = σ δ_{kj}`.
    have h_grad_g : ∀ z, gradient' g z i = σ * gradient' (gradient' f · i) (Y z) i := fun z => by

      -- The fderiv of Y is σ • id (affine with linear part σ)
      have hY_fderiv : fderiv ℝ Y z = σ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
        have hY_eq : Y = fun w => ρ • x + σ • w := by
          ext w k; simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [hY_eq]
        exact fderiv_affine_const_add_smul (ρ • x) σ z


      let h : (Fin n → ℝ) → ℝ := fun y => gradient' f y i

      have hh_diff : Differentiable ℝ h :=
        (contDiff_gradient'_of_contDiff_three f hf_smooth i).differentiable (by decide)

      have hY_diff : Differentiable ℝ Y := by
        intro w
        simp only [Y]
        apply DifferentiableAt.add
        · exact differentiableAt_const _
        · exact DifferentiableAt.mul (differentiableAt_const _) differentiableAt_id

      have hg_eq : g = h ∘ Y := rfl

      have h_chain : fderiv ℝ g z = (fderiv ℝ h (Y z)).comp (fderiv ℝ Y z) := by
        rw [hg_eq]
        exact fderiv_comp z (hh_diff (Y z)) (hY_diff z)

      -- fderiv ℝ Y z = σ • id, so (fderiv ℝ h (Y z)) ∘ (σ • id) = σ • fderiv ℝ h (Y z)
      have h_apply : fderiv ℝ g z (Pi.single i 1) =
          σ * fderiv ℝ h (Y z) (Pi.single i 1) := by
        rw [h_chain, hY_fderiv]
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply]
        rw [ContinuousLinearMap.map_smul, smul_eq_mul]

      have hg_grad : gradient' g z i = fderiv ℝ g z (Pi.single i 1) := by
        rw [gradient_eq_fderiv i (hg_diff z)]

      have hh_grad : gradient' h (Y z) i = fderiv ℝ h (Y z) (Pi.single i 1) := by
        rw [gradient_eq_fderiv i (hh_diff (Y z))]

      have hh_eq : ∀ y, gradient' h y = gradient' (gradient' f · i) y := fun y => rfl

      calc gradient' g z i = fderiv ℝ g z (Pi.single i 1) := hg_grad
        _ = σ * fderiv ℝ h (Y z) (Pi.single i 1) := h_apply
        _ = σ * gradient' h (Y z) i := by rw [hh_grad]
        _ = σ * gradient' (gradient' f · i) (Y z) i := by rw [hh_eq]

    calc ∫ z, z i * gradient' f (Y z) i ∂γn
        = ∫ z, z i * g z ∂γn := rfl
      _ = ∫ z, gradient' g z i ∂γn := h_ibp_applied
      _ = ∫ z, σ * gradient' (gradient' f · i) (Y z) i ∂γn := by
          congr 1; ext z; exact h_grad_g z
      _ = σ * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn := integral_const_mul _ _

  -- `∫ ∂ᵢ∂ᵢf(Y z) dγ = ρ⁻² ∂ᵢ∂ᵢ(P_t f)(x)`: `∂ᵢ(P_t f) = ρ P_t(∂ᵢ f)`, then differentiate again.
  have h_hess_relation : ∀ i, ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn =
      (1/ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := fun i => by

    have hρsq_ne : ρ^2 ≠ 0 := pow_ne_zero 2 hρ_ne

    have h_key : gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i =
                 ρ^2 * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn := by

      -- `∂ᵢ P_t(∂ᵢ f)(x) = ρ ∫ ∂ᵢ∂ᵢf(Y z) dγ` (`gradient_ornsteinUhlenbeck_poly`).
      let g : (Fin n → ℝ) → ℝ := fun y => gradient' f y i

      have hg_smooth : ContDiff ℝ 2 g := contDiff_gradient'_of_contDiff_three f hf_smooth i

      have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) :=
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, fun y => h_grad_bound i y⟩

      have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) :=
        ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, fun j y => h_hess_bound i j y⟩

      have h_grad_Ptg : gradient' (ornsteinUhlenbeck' n t g) x i =
                        ρ * ∫ z, gradient' g (Y z) i ∂γn :=
        gradient_ornsteinUhlenbeck_poly g t x ht hg_smooth hg_growth hg_grad_growth i

      -- `∂ᵢ(P_t f)(y) = ρ P_t(∂ᵢ f)(y)` for every `y` (`gradient_ornsteinUhlenbeck'`).
      have h_grad_Ptf_eq : ∀ y, gradient' (ornsteinUhlenbeck' n t f) y i = ρ * ornsteinUhlenbeck' n t g y := fun y => by
        have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
        have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le h23
        have h_grad_formula := gradient_ornsteinUhlenbeck' f t y hf ht hf_c2
          ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ i
        simp only [hρ_def] at h_grad_formula ⊢
        convert h_grad_formula using 2
        unfold ornsteinUhlenbeck' gaussianNoiseOp
        simp only [g]
        congr 1
        ext z
        congr 1
        ext j
        simp only [exp_neg_sq]

      have h_fun_eq : (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) = fun y => ρ * ornsteinUhlenbeck' n t g y := by
        ext y; exact h_grad_Ptf_eq y

      have hPtg_diff_at : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x :=
        ornsteinUhlenbeck'_differentiable g t x ht hg_smooth hg_growth hg_grad_growth

      have h_grad_prod : gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) x = ρ • gradient' (ornsteinUhlenbeck' n t g) x :=
        gradient_const_smul' ρ hPtg_diff_at

      calc gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i
          = gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x i := rfl
        _ = gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) x i := by rw [h_fun_eq]
        _ = (ρ • gradient' (ornsteinUhlenbeck' n t g) x) i := by rw [h_grad_prod]
        _ = ρ * gradient' (ornsteinUhlenbeck' n t g) x i := by simp [Pi.smul_apply, smul_eq_mul]
        _ = ρ * (ρ * ∫ z, gradient' g (Y z) i ∂γn) := by rw [h_grad_Ptg]
        _ = ρ^2 * ∫ z, gradient' g (Y z) i ∂γn := by ring
        _ = ρ^2 * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn := rfl

    calc ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn
        = (1/ρ^2) * (ρ^2 * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn) := by field_simp [hρsq_ne]
      _ = (1/ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by rw [h_key]

  -- Time derivative of the integrand `f(ρ(s)x + σ(s)z)` at `s = t`.
  have h_integrand_deriv : ∀ z, HasDerivAt
      (fun s => f (fun i => Real.exp (-s) * x i + Real.sqrt (1 - Real.exp (-2*s)) * z i))
      (-ρ * ∑ i, x i * gradient' f (Y z) i + (Real.exp (-2*t) / σ) * ∑ i, z i * gradient' f (Y z) i) t := fun z => by
    let Path : ℝ → (Fin n → ℝ) := fun s j => Real.exp (-s) * x j + Real.sqrt (1 - Real.exp (-2*s)) * z j


    -- Path'(t)_i = ρ'(t) * x_i + σ'(t) * z_i = -ρ * x_i + (exp(-2t)/σ) * z_i
    let Path'_t : Fin n → ℝ := fun j => -ρ * x j + (Real.exp (-2*t) / σ) * z j

    have hPath_eq_Y : Path t = Y z := by
      ext j
      simp only [Path, Y, hρ_def, hσ_def]

    have hPath_deriv : HasDerivAt Path Path'_t t := by
      rw [hasDerivAt_pi]
      intro j
      have h_rho := hasDerivAt_rho t
      have h_sigma := hasDerivAt_sigma t ht
      have h1 : HasDerivAt (fun s => Real.exp (-s) * x j) (-Real.exp (-t) * x j) t :=
        h_rho.mul_const (x j)
      have h2 : HasDerivAt (fun s => Real.sqrt (1 - Real.exp (-2*s)) * z j)
                           ((Real.exp (-2*t) / σ) * z j) t := by
        have h := h_sigma.mul_const (z j)
        simp only [hσ_def] at h ⊢
        convert h using 1
      have h3 := h1.add h2
      change
        HasDerivAt
          ((fun s => Real.exp (-s) * x j) +
            fun s => Real.sqrt (1 - Real.exp (-2 * s)) * z j)
          (-ρ * x j + Real.exp (-2 * t) / σ * z j) t
      convert h3 using 1

    have hf_diff_at : DifferentiableAt ℝ f (Path t) := hf_smooth.differentiable (by decide) (Path t)

    -- Chain rule: d/ds f(Path(s)) = ⟨∇f(Path(s)), Path'(s)⟩
    have h_chain := hf_diff_at.hasFDerivAt.comp_hasDerivAt t hPath_deriv

    have gradient_eq_fderiv : ∀ (y : Fin n → ℝ) (j : Fin n),
        DifferentiableAt ℝ f y → gradient' f y j = fderiv ℝ f y (Pi.single j 1) :=
      fun y j hf_diff => gradient'_apply_eq_fderiv_pi_single f y hf_diff j

    -- Use linearity of fderiv: fderiv ℝ f x v = ∑ j, v j * fderiv ℝ f x (Pi.single j 1) = ∑ j, v j * gradient' f x j
    have h_fderiv_eq : fderiv ℝ f (Path t) Path'_t = ∑ j, Path'_t j * gradient' f (Path t) j := by
      have h_decomp : Path'_t = ∑ j : Fin n, Path'_t j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, mul_one]
        · intro j _ hjk; simp only [ne_eq, Ne.symm hjk, not_false_eq_true, Pi.single_eq_of_ne, mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      conv_lhs => rw [h_decomp]
      rw [map_sum]
      congr 1; ext j
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
      rw [gradient_eq_fderiv (Path t) j hf_diff_at]

    have h_goal : fderiv ℝ f (Path t) Path'_t =
        -ρ * ∑ i, x i * gradient' f (Y z) i + (Real.exp (-2*t) / σ) * ∑ i, z i * gradient' f (Y z) i := by
      rw [h_fderiv_eq, hPath_eq_Y]
      simp only [Path'_t]
      have h1 : ∑ j, (-ρ * x j + Real.exp (-2 * t) / σ * z j) * gradient' f (Y z) j =
                ∑ j, ((-ρ * x j) * gradient' f (Y z) j + (Real.exp (-2 * t) / σ * z j) * gradient' f (Y z) j) := by
        congr 1; ext j; ring
      have h2 : ∑ j, ((-ρ * x j) * gradient' f (Y z) j + (Real.exp (-2 * t) / σ * z j) * gradient' f (Y z) j) =
                ∑ j, (-ρ * x j) * gradient' f (Y z) j + ∑ j, (Real.exp (-2 * t) / σ * z j) * gradient' f (Y z) j :=
        Finset.sum_add_distrib
      have h3a : ∑ j, (-ρ * x j) * gradient' f (Y z) j = -ρ * ∑ j, x j * gradient' f (Y z) j := by
        rw [Finset.mul_sum]; congr 1; ext j; ring
      have h3b : ∑ j, (Real.exp (-2 * t) / σ * z j) * gradient' f (Y z) j =
                 (Real.exp (-2 * t) / σ) * ∑ j, z j * gradient' f (Y z) j := by
        rw [Finset.mul_sum]; congr 1; ext j; ring
      rw [h1, h2, h3a, h3b]

    change HasDerivAt (f ∘ Path)
      (-ρ * ∑ i, x i * gradient' f (Y z) i +
        Real.exp (-2 * t) / σ * ∑ i, z i * gradient' f (Y z) i) t
    rw [← h_goal]
    exact h_chain

  -- Differentiation under the integral sign (`ornsteinUhlenbeck'_hasDerivAt_t`).
  have h_deriv_eq : deriv (fun s => ornsteinUhlenbeck' n s f x) t =
      ∫ z, (-ρ * ∑ i, x i * gradient' f (Y z) i + (Real.exp (-2*t) / σ) * ∑ i, z i * gradient' f (Y z) i) ∂γn := by

    have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m) :=
      ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩
    exact (ornsteinUhlenbeck'_hasDerivAt_t f t x hf ht hf_smooth hf_grad_growth').deriv

  -- Split the integral by linearity.
  have h_integral_split : ∫ z, (-ρ * ∑ i, x i * gradient' f (Y z) i +
      (Real.exp (-2*t) / σ) * ∑ i, z i * gradient' f (Y z) i) ∂γn =
      -ρ * ∑ i, x i * ∫ z, gradient' f (Y z) i ∂γn +
      (Real.exp (-2*t) / σ) * ∑ i, ∫ z, z i * gradient' f (Y z) i ∂γn := by
    have gradient_eq_fderiv : ∀ (y : Fin n → ℝ) (j : Fin n),
        DifferentiableAt ℝ f y → gradient' f y j = fderiv ℝ f y (Pi.single j 1) :=
      fun y j hf_diff => gradient'_apply_eq_fderiv_pi_single f y hf_diff j

    have hY_norm : ∀ z, ‖Y z‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by
      intro z
      calc
        ‖Y z‖ = ‖ρ • x + σ • z‖ := by
          rfl
        _ ≤ ‖ρ • x‖ + ‖σ • z‖ := norm_add_le _ _
        _ = |ρ| * ‖x‖ + |σ| * ‖z‖ := by
          simp only [norm_smul, norm_eq_abs]

    have hY_rpow : ∀ z, ‖Y z‖ ^ m_grad ≤
        (2 : ℝ) ^ m_grad * ((|ρ| * ‖x‖) ^ m_grad + (|σ| * ‖z‖) ^ m_grad) := by
      intro z
      have h₀ : 0 ≤ ‖Y z‖ := norm_nonneg _
      have h₁ : ‖Y z‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := hY_norm z
      have hpow : ‖Y z‖ ^ m_grad ≤ (|ρ| * ‖x‖ + |σ| * ‖z‖) ^ m_grad :=
        Real.rpow_le_rpow h₀ h₁ hm_grad_nn
      have ha : 0 ≤ |ρ| * ‖x‖ := by positivity
      have hb : 0 ≤ |σ| * ‖z‖ := by positivity
      exact hpow.trans (add_rpow_le_two_rpow_mul_add_rpow hm_grad_nn ha hb)

    have h_grad_meas : ∀ i, AEStronglyMeasurable (fun z => gradient' f (Y z) i) γn := fun i =>
      aestronglyMeasurable_gradient_composed f ρ σ x i γn hf_smooth

    -- Gradient of f at Y(z) is bounded by C_grad * (1 + ‖Y z‖^m_grad),
    -- and ‖Y z‖ has polynomial growth in ‖z‖, hence integrable vs γⁿ.
    set K : ℝ :=
        C_grad * (1 + (2 : ℝ) ^ m_grad * (|ρ| * ‖x‖) ^ m_grad) +
          C_grad * ((2 : ℝ) ^ m_grad * (|σ| ^ m_grad)) with hK
    have hK_nonneg : 0 ≤ K := by
      have h1 : 0 ≤ C_grad * (1 + (2 : ℝ) ^ m_grad * (|ρ| * ‖x‖) ^ m_grad) :=
        mul_nonneg (le_of_lt hC_grad_pos) (by positivity)
      have h2 : 0 ≤ C_grad * ((2 : ℝ) ^ m_grad * (|σ| ^ m_grad)) :=
        mul_nonneg (le_of_lt hC_grad_pos) (by positivity)
      simpa [hK] using add_nonneg h1 h2

    have h_grad_bound_poly : ∀ i z, ‖gradient' f (Y z) i‖ ≤ K * (1 + ‖z‖ ^ m_grad) := fun i z =>
      gradient_poly_bound_composed f Y C_grad m_grad (|ρ| * ‖x‖) |σ|
        hC_grad_pos (by positivity) (abs_nonneg _) h_grad_bound hY_rpow i z

    have h_grad_integrable : ∀ i, Integrable (fun z => gradient' f (Y z) i) γn := fun i => by
      have hdom : Integrable (fun z => K * (1 + ‖z‖ ^ m_grad)) γn :=
        polynomial_times_gaussian_integrable K m_grad hm_grad_nn
      exact Integrable.mono' hdom (h_grad_meas i) (ae_of_all _ (h_grad_bound_poly i))

    have h_grad_mul_z_integrable : ∀ i, Integrable (fun z => z i * gradient' f (Y z) i) γn := fun i =>
      integrable_coord_mul_poly_growth i (fun z => gradient' f (Y z)) K m_grad γn
        hK_nonneg hm_grad_nn (h_grad_bound_poly i) (h_grad_meas i)
        (fun C m' hm' => polynomial_times_gaussian_integrable C m' hm')

    rw [integral_add]
    · -- The integral of the sum is the sum of the two integrals.
      congr 1
      · -- First term: -ρ * ∑ᵢ xᵢ * ∫ gradient' f (Y z) i
        have hconst :
            ∫ a, -ρ * ∑ i, x i * gradient' f (Y a) i ∂γn
              = -ρ * ∫ a, ∑ i, x i * gradient' f (Y a) i ∂γn := by
          simpa using
            (integral_const_mul (μ := γn) (r := -ρ)
              (f := fun a : Fin n → ℝ => ∑ i, x i * gradient' f (Y a) i))
        rw [hconst]
        congr 1
        rw [integral_finsetSum _ (fun i _ => (h_grad_integrable i).const_mul _)]
        congr 1
        ext i
        rw [integral_const_mul]
      · -- Second term: (exp(-2t)/σ) * ∑ᵢ ∫ zᵢ * gradient' f (Y z) i
        have hconst :
            ∫ a, rexp (-2 * t) / σ * ∑ i, a i * gradient' f (Y a) i ∂γn
              = (rexp (-2 * t) / σ) * ∫ a, ∑ i, a i * gradient' f (Y a) i ∂γn := by
          simpa using
            (integral_const_mul (μ := γn) (r := rexp (-2 * t) / σ)
              (f := fun a : Fin n → ℝ => ∑ i, a i * gradient' f (Y a) i))
        rw [hconst]
        congr 1
        rw [integral_finsetSum _ (fun i _ => h_grad_mul_z_integrable i)]
    · -- Integrability of first sum
      apply Integrable.const_mul
      apply integrable_finsetSum
      intro i _
      exact (h_grad_integrable i).const_mul _
    · -- Integrability of second sum
      apply Integrable.const_mul
      apply integrable_finsetSum
      intro i _
      exact h_grad_mul_z_integrable i

  -- Substitute the three identities and simplify the coefficients.
  calc deriv (fun s => ornsteinUhlenbeck' n s f x) t
      = ∫ z, (-ρ * ∑ i, x i * gradient' f (Y z) i +
          (Real.exp (-2*t) / σ) * ∑ i, z i * gradient' f (Y z) i) ∂γn := h_deriv_eq
    _ = -ρ * ∑ i, x i * ∫ z, gradient' f (Y z) i ∂γn +
        (Real.exp (-2*t) / σ) * ∑ i, ∫ z, z i * gradient' f (Y z) i ∂γn := h_integral_split
    _ = -ρ * ∑ i, x i * ((1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i) +
        (Real.exp (-2*t) / σ) * ∑ i, (σ * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn) := by
        simp_rw [h_grad_relation, h_ibp]
    _ = -ρ * ∑ i, x i * ((1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i) +
        (Real.exp (-2*t) / σ) * ∑ i, (σ * ((1/ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i)) := by
        simp_rw [h_hess_relation]
    _ = -∑ i, x i * gradient' (ornsteinUhlenbeck' n t f) x i +
        ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by
        -- Simplify coefficients: -ρ * (1/ρ) = -1 and (exp(-2t)/σ) * σ * (1/ρ²) = 1
        have h_first : -ρ * ∑ i, x i * ((1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i) =
                       -∑ i, x i * gradient' (ornsteinUhlenbeck' n t f) x i := by
          have h_term : ∀ i, x i * ((1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i) =
                        (1/ρ) * (x i * gradient' (ornsteinUhlenbeck' n t f) x i) := fun i => by ring
          simp_rw [h_term]
          rw [← Finset.mul_sum, ← mul_assoc, mul_one_div]
          simp only [neg_div, div_self hρ_ne, neg_one_mul]
        have h_second : (Real.exp (-2*t) / σ) * ∑ i, (σ * ((1/ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i)) =
                        ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by
          -- The coefficient simplifies to 1
          have hρsq_ne : ρ^2 ≠ 0 := pow_ne_zero 2 hρ_ne
          have h_term : ∀ i, σ * ((1/ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i) =
                        (σ / ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by
            intro i; field_simp [hρsq_ne]
          simp_rw [h_term, ← Finset.mul_sum]
          have h_coeff : (Real.exp (-2*t) / σ) * (σ / ρ^2) = 1 := by
            rw [hρ_sq]
            field_simp [hσ_ne, ne_of_gt (Real.exp_pos _)]
          rw [← mul_assoc, h_coeff, one_mul]
        rw [h_first, h_second]

/-- Time derivative of `v_t = Φ⁻¹ ∘ P_t f`: for `t > 0` and `f` of class `C³`, measurable, with
values in `(0,1)` and polynomially growing gradient,
`∂ₜ v_t(x) = √(2π) exp(v_t(x)²/2) · ∂ₜ(P_t f)(x)`.

This is the chain rule with `(Φ⁻¹)'(p) = 1/φ(Φ⁻¹(p))`, where `φ` is the standard normal
density; `P_t f(x) ∈ (0,1)` because `f` takes values in `(0,1)`. -/
lemma v_t_deriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (ht : 0 < t)
    (hf_interior : ∀ y, 0 < f y ∧ f y < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    deriv (fun s => v_t s f x) t =
      (Real.sqrt (2 * Real.pi) * Real.exp ((v_t t f x)^2 / 2)) *
      deriv (fun s => ornsteinUhlenbeck' n s f x) t := by
  -- `P_t f(x) ∈ (0,1)`.
  have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := by
    exact ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
  have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := by
    exact ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas

  have h_quant_deriv : deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) =
      Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile (ornsteinUhlenbeck' n t f x))^2 / 2) :=
    stdNormalQuantile_deriv_eq hPt_pos hPt_lt1

  have h_chain : deriv (fun s => v_t s f x) t =
      deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) *
      deriv (fun s => ornsteinUhlenbeck' n s f x) t := by
    have h_diff_quant : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    have h_diff_ou : DifferentiableAt ℝ (fun s => ornsteinUhlenbeck' n s f x) t :=
      (ornsteinUhlenbeck'_hasDerivAt_t f t x hf ht hf_smooth hf_grad_growth).differentiableAt
    have h_eq_comp : (fun s => v_t s f x) =
        stdNormalQuantile ∘ (fun s => ornsteinUhlenbeck' n s f x) := rfl
    rw [h_eq_comp]
    exact deriv_comp (x := t) h_diff_quant h_diff_ou

  rw [h_chain, h_quant_deriv]
  rfl

end Gaussian
