import Mathlib.Analysis.Calculus.Deriv.Pi
import ForMathlib.Analysis.FunctionUpdateNorm
import Gaussian.IBP.OneDim
import Gaussian.Linear.Resample
import Gaussian.Calculus.Gradient.Bridge

/-!
# Multivariate Gaussian integration by parts

The Gaussian integration-by-parts identity `gaussianIBP`: for `z` distributed as the standard
Gaussian on `Fin n → ℝ` and `g` differentiable with `g` and `fderiv ℝ g` of quadratic growth,
`E[z_i · g(z)] = E[∂_i g(z)]`. It is obtained from the one-dimensional identity
`gaussianIBP_1d` by resampling the `i`-th coordinate. The file also contains the moment,
integrability and section-growth lemmas the proof uses.
-/

namespace Gaussian
open Real _root_.MeasureTheory

/-- The sup-norm of the standard basis vector `Pi.single i 1` is 1. -/
lemma pi_single_one_norm {n : ℕ} (i : Fin n) : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
  simpa using (Pi.norm_single (ι := Fin n) (G := fun _ : Fin n => ℝ) (i := i) (y := (1 : ℝ)))

/-- `ContinuousLinearMap.pi (Pi.single i id)` sends `1` to the standard basis vector
`Pi.single i 1`. -/
lemma clm_pi_single_id_apply_one {n : ℕ} (i : Fin n) :
    (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ) =
    (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
  ext j
  simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
  split_ifs <;> simp

/-- If `0 < a`, `a ≤ b`, and `0 ≤ y ≤ C * a`, then `C * a ≤ C * b`.
This handles both `C ≥ 0` (monotonicity) and `C < 0` (the bound is negative). -/
lemma mul_le_mul_of_pos_of_nonneg_bound {C a b y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hy : 0 ≤ y) (hyb : y ≤ C * a) : C * a ≤ C * b := by
  by_cases hC : 0 ≤ C
  · exact mul_le_mul_of_nonneg_left hab hC
  · have : C * a < 0 := mul_neg_of_neg_of_pos (not_le.mp hC) ha
    linarith

/-- Integrability of |z_j|^k with respect to product Gaussian. -/
lemma integrable_coord_abs_pow_gaussianPi {n : ℕ} (j : Fin n) (k : ℕ) :
    Integrable (fun z : Fin n → ℝ => |z j|^k)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  have hk := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) k
  have hk_int : Integrable (fun x : ℝ => |x|^k) (ProbabilityTheory.gaussianReal 0 1) := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have := hk.integrable_norm_rpow (by simp [hk0] : (k : ENNReal) ≠ 0) (by simp)
      simp only [id_eq] at this
      convert this using 2
      simp [Real.norm_eq_abs]
  have h_mp_j : MeasurePreserving (Function.eval j)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
      (ProbabilityTheory.gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (μ := fun _ => ProbabilityTheory.gaussianReal 0 1) j
  exact (h_mp_j.integrable_comp ((measurable_norm.pow_const k).aestronglyMeasurable)).mpr hk_int

/-- Integrability of ‖z‖^2 with respect to product Gaussian. -/
lemma integrable_norm_sq_gaussianPi (n : ℕ) :
    Integrable (fun z : Fin n → ℝ => ‖z‖^2)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  have h_zj2_int : ∀ j, Integrable (fun z : Fin n → ℝ => |z j|^2)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    fun j => integrable_coord_abs_pow_gaussianPi j 2
  have h_sum_int : Integrable (fun z : Fin n → ℝ => ∑ j, |z j|^2)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_finsetSum _ (fun j _ => h_zj2_int j)
  apply Integrable.mono' h_sum_int
  · exact (continuous_norm.pow 2).measurable.aestronglyMeasurable
  · filter_upwards with z
    by_cases hn : n = 0
    · subst hn; simp [Pi.norm_def]
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
        (fun j : Fin n => ‖z j‖₊)
      have h_norm_eq : ‖z‖ = ‖z k‖ := by
        have h1 : ‖z‖ = ↑(Finset.univ.sup fun j => ‖z j‖₊) := Pi.norm_def z
        have h2 : Finset.univ.sup (fun j : Fin n => ‖z j‖₊) =
                  Finset.univ.sup' Finset.univ_nonempty (fun j => ‖z j‖₊) :=
          (Finset.sup'_eq_sup Finset.univ_nonempty _).symm
        rw [h1, h2]
        have hk' : (↑(Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n => ‖z j‖₊)) : ℝ) =
            (↑(‖z k‖₊) : ℝ) := congrArg (fun t : NNReal => (t : ℝ)) hk
        simpa using hk'
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖z‖^2 = ‖z k‖^2 := by rw [h_norm_eq]
        _ = |z k|^2 := by rw [Real.norm_eq_abs]
        _ ≤ ∑ j : Fin n, |z j|^2 := Finset.single_le_sum
            (f := fun j => |z j|^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- Auxiliary bound: `|z_i| * (C * (1 + ‖z‖²)) ≤ C (1 + n²) (|z_i| + |z_i|³ + ∑ⱼ |z_j|³)` for
`C ≥ 0`. -/
lemma coord_mul_polynomial_bound {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (C : ℝ) (hC : 0 ≤ C) :
    |z i| * (C * (1 + ‖z‖^2)) ≤ C * (1 + (n : ℝ)^2) * (|z i| + |z i|^3 + ∑ j, |z j|^3) := by
  by_cases hn : n = 0
  · subst hn; exact i.elim0
  have h_amgm : |z i| * ‖z‖^2 ≤ |z i|^3 + ‖z‖^3 :=
    mul_sq_le_cube_add_cube |z i| ‖z‖ (abs_nonneg _) (norm_nonneg _)
  have h_norm_cube : ‖z‖^3 ≤ ∑ j : Fin n, |z j|^3 := pi_norm_cube_le_sum_abs_cube z hn
  have h_sum_nonneg : 0 ≤ |z i| + |z i|^3 + ∑ j : Fin n, |z j|^3 := by
    apply add_nonneg (add_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 3))
    exact Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 3)
  calc |z i| * (C * (1 + ‖z‖^2))
      = C * (|z i| + |z i| * ‖z‖^2) := by ring
    _ ≤ C * (|z i| + |z i|^3 + ‖z‖^3) := by
        apply mul_le_mul_of_nonneg_left _ hC; linarith
    _ ≤ C * (|z i| + |z i|^3 + ∑ j, |z j|^3) := by
        apply mul_le_mul_of_nonneg_left _ hC; linarith
    _ ≤ C * (1 + n^2) * (|z i| + |z i|^3 + ∑ j, |z j|^3) := by
        have h1 : C ≤ C * (1 + (n : ℝ)^2) := by
          calc C = C * 1 := by ring
            _ ≤ C * (1 + n^2) := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (n : ℝ)]) hC
        exact mul_le_mul_of_nonneg_right h1 h_sum_nonneg

/-! ### Arithmetic helper lemmas for `gaussianIBP` -/

/-- 0 ≤ 1 + n² for natural number n. -/
lemma one_add_nat_sq_nonneg (n : ℕ) : 0 ≤ 1 + (n : ℝ)^2 := by linarith [sq_nonneg (n : ℝ)]

/-- 0 ≤ 2 + x² for real x. -/
lemma two_add_sq_nonneg (x : ℝ) : 0 ≤ 2 + x^2 := by linarith [sq_nonneg x]

/-- If a² ≤ b² + c², then 1 + a² ≤ 1 + b² + c². -/
lemma one_add_sq_le_of_sq_le {a b c : ℝ} (h : a^2 ≤ b^2 + c^2) :
    1 + a^2 ≤ 1 + b^2 + c^2 := by linarith

/-- 0 ≤ 1 + x² for any real x. -/
lemma one_add_sq_nonneg (x : ℝ) : 0 ≤ 1 + x^2 := by linarith [sq_nonneg x]

/-- 0 < 1 + x² for any real x. -/
lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x^2 := by linarith [sq_nonneg x]

/-- Positivity from sum of nonnegative squares. -/
lemma pos_of_two_sq_nonneg {a b : ℝ} (ha : 0 ≤ a^2) (hb : 0 ≤ b^2) :
    0 < 1 + a^2 + b^2 := by linarith

/-- If C₀ ≥ 0 and C₁ ≥ 0, then C₀ + C₁ ≥ 0. -/
lemma add_nonneg_of_nonneg {C₀ C₁ : ℝ} (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) :
    0 ≤ C₀ + C₁ := by linarith

/-- The difference inequality for abs polynomial bound:
    C₀ * (|t| + |t| * w2 + |t|^3) ≤ C₀ * (2 * |t| + 2 * |t|^3 + w2 * |t| + w2 * |t|^3). -/
lemma abs_poly_diff_le {C₀ t w2 : ℝ}
    (h_nonneg : 0 ≤ C₀ * (|t| + |t|^3 + w2 * |t|^3)) :
    C₀ * (|t| + |t| * w2 + |t|^3) ≤
    C₀ * (2 * |t| + 2 * |t|^3 + w2 * |t| + w2 * |t|^3) := by
  have h_diff : C₀ * (2 * |t| + 2 * |t|^3 + w2 * |t| + w2 * |t|^3) -
                C₀ * (|t| + |t| * w2 + |t|^3) =
                C₀ * (|t| + |t|^3 + w2 * |t|^3) := by ring
  linarith

/-- Transitivity helper for polynomial bounds. -/
lemma poly_bound_trans {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by linarith

/-! ### Gaussian integrability helpers -/

/-- Integrability of |t| + |t|^3 w.r.t. standard Gaussian. -/
lemma integrable_abs_add_abs_cube_gaussianReal :
    Integrable (fun t => |t| + |t|^3) (ProbabilityTheory.gaussianReal 0 1) := by
  refine Integrable.add (g := fun t : ℝ => |t| ^ 3) ?_ ?_
  · -- |t| is integrable (first moment)
    have h1 := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1
    have h1_int := h1.integrable le_rfl
    exact Integrable.norm h1_int
  · -- |t|^3 is integrable (third moment)
    have h3 := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 3
    have h3_int : Integrable (fun x => ‖id x‖ ^ (3 : ENNReal).toReal)
        (ProbabilityTheory.gaussianReal 0 1) := by
      rw [MeasureTheory.integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)]
      exact h3
    simp only [ENNReal.toReal_ofNat, id_eq] at h3_int
    simpa only [Real.norm_eq_abs, Real.rpow_ofNat] using h3_int

/-- Integrability of 1 + t^2 w.r.t. standard Gaussian. -/
lemma integrable_one_add_sq_gaussianReal :
    Integrable (fun t => 1 + t^2) (ProbabilityTheory.gaussianReal 0 1) := by
  refine Integrable.add (g := fun t : ℝ => t ^ 2) ?_ ?_
  · exact integrable_const 1
  · -- t² is integrable (second moment)
    have h2 := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2
    have h2_int : Integrable (fun x => ‖id x‖ ^ (2 : ENNReal).toReal)
        (ProbabilityTheory.gaussianReal 0 1) := by
      rw [MeasureTheory.integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)]
      exact h2
    simp only [ENNReal.toReal_ofNat, id_eq] at h2_int
    simpa only [Real.norm_eq_abs, Real.rpow_ofNat, sq_abs] using h2_int

/-- Bound on ‖deriv (g ∘ update z i ·) t‖ by ‖fderiv ℝ g (update z i t)‖: the chain-rule
    estimate for section derivatives. -/
lemma deriv_comp_update_norm_le {n : ℕ} (g : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hg : Differentiable ℝ g) :
    ‖deriv (fun s => g (Function.update z i s)) t‖ ≤ ‖fderiv ℝ g (Function.update z i t)‖ := by
  have hf1 : DifferentiableAt ℝ g (Function.update z i t) := hg.differentiableAt
  have hf2 : DifferentiableAt ℝ (fun s => Function.update z i s) t :=
    (hasDerivAt_update z i t).differentiableAt
  have h_chain : fderiv ℝ (g ∘ (fun s => Function.update z i s)) t =
      (fderiv ℝ g (Function.update z i t)).comp (fderiv ℝ (fun s => Function.update z i s) t) :=
    fderiv_comp t hf1 hf2
  have h_inner_fderiv : fderiv ℝ (fun s => Function.update z i s) t =
      ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ)) := fderiv_update z t
  calc ‖deriv (fun s => g (Function.update z i s)) t‖
      = ‖fderiv ℝ (fun s => g (Function.update z i s)) t 1‖ := by rw [fderiv_apply_one_eq_deriv]
    _ = ‖fderiv ℝ (g ∘ (fun s => Function.update z i s)) t 1‖ := rfl
    _ = ‖(fderiv ℝ g (Function.update z i t)).comp
          (fderiv ℝ (fun s => Function.update z i s) t) 1‖ := by rw [h_chain]
    _ = ‖fderiv ℝ g (Function.update z i t) (Pi.single i 1)‖ := by
        simp only [ContinuousLinearMap.comp_apply, h_inner_fderiv, clm_pi_single_id_apply_one]
    _ ≤ ‖fderiv ℝ g (Function.update z i t)‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ g (Function.update z i t)‖ := by rw [pi_single_one_norm, mul_one]

/-! ### Integrability lemmas for `gaussianIBP` -/

/-- `z ↦ z_i · g(z)` is integrable under the product Gaussian when `‖g(z)‖ ≤ C (1 + ‖z‖²)`. -/
lemma integrable_coord_mul_g_gaussianPi {n : ℕ} (g : (Fin n → ℝ) → ℝ) (i : Fin n)
    (hg : Differentiable ℝ g) (hg_growth : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^2)) :
    Integrable (fun z => z i * g z)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  obtain ⟨C₀, hC₀⟩ := hg_growth
  have hC₀_nonneg : 0 ≤ C₀ := C_nonneg_of_norm_polynomial_bound g hC₀
  have h_zi1_int : Integrable (fun z : Fin n → ℝ => |z i|)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    convert integrable_coord_abs_pow_gaussianPi i 1 using 2; simp
  have h_zi3_int : Integrable (fun z : Fin n → ℝ => |z i|^3)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_coord_abs_pow_gaussianPi i 3
  have h_zj3_int : ∀ j, Integrable (fun z : Fin n → ℝ => |z j|^3)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    fun j => integrable_coord_abs_pow_gaussianPi j 3
  have h_sum_int : Integrable (fun z : Fin n → ℝ => ∑ j, |z j|^3)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_finsetSum _ (fun j _ => h_zj3_int j)
  let K := C₀ * (1 + (n : ℝ)^2)
  have hK_nonneg : 0 ≤ K := mul_nonneg hC₀_nonneg (one_add_nat_sq_nonneg n)
  have h_dom_int : Integrable (fun z : Fin n → ℝ => K * (|z i| + |z i|^3 + ∑ j, |z j|^3))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    apply Integrable.const_mul
    exact (h_zi1_int.add h_zi3_int).add h_sum_int
  have h_meas : AEStronglyMeasurable (fun z => z i * g z)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    (measurable_pi_apply i).aestronglyMeasurable.mul hg.continuous.measurable.aestronglyMeasurable
  apply Integrable.mono' h_dom_int h_meas
  filter_upwards with z
  simp only [Real.norm_eq_abs, abs_mul]
  have hgz : |g z| ≤ C₀ * (1 + ‖z‖^2) := by
    calc |g z| = ‖g z‖ := (Real.norm_eq_abs _).symm
      _ ≤ C₀ * (1 + ‖z‖^2) := hC₀ z
  calc |z i| * |g z|
      ≤ |z i| * (C₀ * (1 + ‖z‖^2)) := mul_le_mul_of_nonneg_left hgz (abs_nonneg _)
    _ ≤ K * (|z i| + |z i|^3 + ∑ j : Fin n, |z j|^3) := coord_mul_polynomial_bound z i C₀ hC₀_nonneg

/-- `t ↦ t · g(update w i t)` is integrable under the one-dimensional Gaussian when
`‖g(z)‖ ≤ C (1 + ‖z‖²)`. -/
lemma integrable_t_mul_g_section_gaussianReal {n : ℕ} (g : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ)
    (i : Fin n) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^2)) :
    Integrable (fun t => t * g (Function.update w i t)) (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨C₀, hC₀⟩ := hg_growth
  have h_meas : AEStronglyMeasurable (fun t => t * g (Function.update w i t))
      (ProbabilityTheory.gaussianReal 0 1) := by
    apply AEStronglyMeasurable.mul
    · exact aestronglyMeasurable_id
    · apply Continuous.aestronglyMeasurable
      exact hg.continuous.comp (continuous_const.update i continuous_id)
  have hC₀_nonneg : 0 ≤ C₀ := C_nonneg_of_norm_polynomial_bound g hC₀
  let K := C₀ * (2 + ‖w‖^2)
  have hK_pos : 0 ≤ K := mul_nonneg hC₀_nonneg (two_add_sq_nonneg ‖w‖)
  have h_poly_integrable : Integrable (fun t => K * (|t| + |t|^3))
      (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.const_mul integrable_abs_add_abs_cube_gaussianReal K
  apply Integrable.mono' h_poly_integrable h_meas
  filter_upwards with t
  have h_norm_bound : ‖Function.update w i t‖^2 ≤ ‖w‖^2 + t^2 := ForMathlib.norm_sq_update_le w i t
  calc ‖t * g (Function.update w i t)‖
    _ = |t| * |g (Function.update w i t)| := by simp [Real.norm_eq_abs]
    _ ≤ |t| * (C₀ * (1 + ‖Function.update w i t‖^2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |g (Function.update w i t)| = ‖g (Function.update w i t)‖ := (Real.norm_eq_abs _).symm
          _ ≤ C₀ * (1 + ‖Function.update w i t‖^2) := hC₀ _
    _ ≤ |t| * (C₀ * (1 + ‖w‖^2 + t^2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hC₀_nonneg
        exact one_add_sq_le_of_sq_le h_norm_bound
    _ = C₀ * |t| * (1 + ‖w‖^2 + t^2) := by ring
    _ ≤ C₀ * (2 + ‖w‖^2) * (|t| + |t|^3) := by
        have ht2_eq : t^2 = |t|^2 := (sq_abs t).symm
        have hLHS : C₀ * |t| * (1 + ‖w‖^2 + t^2) = C₀ * (|t| + |t| * ‖w‖^2 + |t|^3) := by
          rw [ht2_eq]; ring
        have hRHS : C₀ * (2 + ‖w‖^2) * (|t| + |t|^3) =
            C₀ * (2 * |t| + 2 * |t|^3 + ‖w‖^2 * |t| + ‖w‖^2 * |t|^3) := by ring
        rw [hLHS, hRHS]
        have h_nonneg : 0 ≤ C₀ * (|t| + |t|^3 + ‖w‖^2 * |t|^3) :=
          mul_nonneg hC₀_nonneg (abs_poly_nonneg t (‖w‖^2) (sq_nonneg _))
        exact abs_poly_diff_le h_nonneg
    _ = K * (|t| + |t|^3) := rfl

/-- `t ↦ gradient' g (update z i t) i` is integrable under the one-dimensional Gaussian when
`‖fderiv ℝ g z‖ ≤ C (1 + ‖z‖²)`. -/
lemma integrable_gradient_section_gaussianReal {n : ℕ} (g : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (hg : Differentiable ℝ g)
    (hg_grad_growth : ∃ C : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^2)) :
    Integrable (fun t => gradient' g (Function.update z i t) i)
      (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨C₁, hC₁⟩ := hg_grad_growth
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
  have hC₁_nonneg : 0 ≤ C₁ := C_nonneg_of_norm_polynomial_bound (fun z => fderiv ℝ g z) hC₁
  let K := C₁ * (2 + ‖z‖^2)
  have hK_pos : 0 ≤ K := mul_nonneg hC₁_nonneg (two_add_sq_nonneg ‖z‖)
  have h_poly_integrable : Integrable (fun t => K * (1 + t^2))
      (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.const_mul integrable_one_add_sq_gaussianReal K
  apply Integrable.mono' h_poly_integrable h_meas
  filter_upwards with t
  have h_norm_bound : ‖Function.update z i t‖^2 ≤ ‖z‖^2 + t^2 := ForMathlib.norm_sq_update_le z i t
  have h_grad_eq : gradient' g (Function.update z i t) i =
      fderiv ℝ g (Function.update z i t) (Pi.single i 1) :=
    Gaussian.gradient'_apply_eq_fderiv_pi_single g _ hg.differentiableAt i
  calc ‖gradient' g (Function.update z i t) i‖
    _ = |gradient' g (Function.update z i t) i| := Real.norm_eq_abs _
    _ = |fderiv ℝ g (Function.update z i t) (Pi.single i 1)| := by rw [h_grad_eq]
    _ ≤ ‖fderiv ℝ g (Function.update z i t)‖ := by
        have h1 : |fderiv ℝ g (Function.update z i t) (Pi.single i 1)| =
            ‖fderiv ℝ g (Function.update z i t) (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
        rw [h1]
        calc ‖fderiv ℝ g (Function.update z i t) (Pi.single i 1)‖
          _ ≤ ‖fderiv ℝ g (Function.update z i t)‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ g (Function.update z i t)‖ := by rw [pi_single_one_norm, mul_one]
    _ ≤ C₁ * (1 + ‖Function.update z i t‖^2) := hC₁ _
    _ ≤ C₁ * (1 + ‖z‖^2 + t^2) := by
        have h_ineq : 1 + ‖Function.update z i t‖^2 ≤ 1 + ‖z‖^2 + t^2 :=
          one_add_sq_le_of_sq_le h_norm_bound
        exact mul_le_mul_of_nonneg_left h_ineq hC₁_nonneg
    _ ≤ C₁ * (2 + ‖z‖^2) * (1 + t^2) := by
        have h_ineq := one_add_add_le_prod (‖z‖^2) (t^2) (sq_nonneg _) (sq_nonneg _)
        calc C₁ * (1 + ‖z‖^2 + t^2) ≤ C₁ * ((2 + ‖z‖^2) * (1 + t^2)) :=
            mul_le_mul_of_nonneg_left h_ineq hC₁_nonneg
          _ = C₁ * (2 + ‖z‖^2) * (1 + t^2) := by ring
    _ = K * (1 + t^2) := by ring

/-- Section growth bound: if `g` and `fderiv ℝ g` grow at most quadratically, the section
`g_z(t) = g(update z i t)` satisfies `|g_z(t)| + |g_z'(t)| ≤ C (1 + |t|²) exp(t²/4)`, the growth
hypothesis of `gaussianIBP_1d`. -/
lemma section_polynomial_growth_bound {n : ℕ} (g : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (i : Fin n)
    (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^2))
    (hg_grad_growth : ∃ C : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^2)) :
    let g_z : ℝ → ℝ := fun t => g (Function.update z i t)
    ∃ C : ℝ, ∀ t, |g_z t| + |deriv g_z t| ≤ C * (1 + |t|^2) * Real.exp (t^2 / 4) := by
  intro g_z
  obtain ⟨C₀, hC₀⟩ := hg_growth
  obtain ⟨C₁, hC₁⟩ := hg_grad_growth
  use (C₀ + C₁) * (1 + ‖z‖^2)
  intro t
  have h_update_norm : ‖Function.update z i t‖^2 ≤ ‖z‖^2 + t^2 := ForMathlib.norm_sq_update_le z i t
  have h_gz_bound : |g_z t| ≤ C₀ * (1 + ‖z‖^2 + t^2) := by
    have h1 := hC₀ (Function.update z i t)
    have h2 : 1 + ‖Function.update z i t‖^2 ≤ 1 + ‖z‖^2 + t^2 :=
      one_add_sq_le_of_sq_le h_update_norm
    calc |g_z t| = ‖g (Function.update z i t)‖ := Real.norm_eq_abs _
      _ ≤ C₀ * (1 + ‖Function.update z i t‖^2) := h1
      _ ≤ C₀ * (1 + ‖z‖^2 + t^2) := mul_le_mul_of_pos_of_nonneg_bound
          (one_add_sq_pos ‖Function.update z i t‖) h2 (norm_nonneg _) h1
  have h_deriv_bound : |deriv g_z t| ≤ C₁ * (1 + ‖z‖^2 + t^2) := by
    have h_deriv_le : ‖deriv g_z t‖ ≤ ‖fderiv ℝ g (Function.update z i t)‖ :=
      deriv_comp_update_norm_le g z i t hg
    have h1 := hC₁ (Function.update z i t)
    have h2 : 1 + ‖Function.update z i t‖^2 ≤ 1 + ‖z‖^2 + t^2 :=
      one_add_sq_le_of_sq_le h_update_norm
    calc |deriv g_z t| = ‖deriv g_z t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ g (Function.update z i t)‖ := h_deriv_le
      _ ≤ C₁ * (1 + ‖Function.update z i t‖^2) := h1
      _ ≤ C₁ * (1 + ‖z‖^2 + t^2) := mul_le_mul_of_pos_of_nonneg_bound
          (one_add_sq_pos ‖Function.update z i t‖) h2 (norm_nonneg _) h1
  have h_poly_bound : |g_z t| + |deriv g_z t| ≤ (C₀ + C₁) * (1 + ‖z‖^2) * (1 + t^2) := by
    have h_sum : |g_z t| + |deriv g_z t| ≤ (C₀ + C₁) * (1 + ‖z‖^2 + t^2) := by
      calc |g_z t| + |deriv g_z t|
          ≤ C₀ * (1 + ‖z‖^2 + t^2) + C₁ * (1 + ‖z‖^2 + t^2) := add_le_add h_gz_bound h_deriv_bound
        _ = (C₀ + C₁) * (1 + ‖z‖^2 + t^2) := by ring
    have h_expand : (C₀ + C₁) * (1 + ‖z‖^2 + t^2) ≤ (C₀ + C₁) * (1 + ‖z‖^2) * (1 + t^2) := by
      have h1 : 1 + ‖z‖^2 + t^2 ≤ (1 + ‖z‖^2) * (1 + t^2) :=
        one_add_add_le_one_add_mul_one_add (‖z‖^2) (t^2) (sq_nonneg _) (sq_nonneg _)
      calc (C₀ + C₁) * (1 + ‖z‖^2 + t^2)
          ≤ (C₀ + C₁) * ((1 + ‖z‖^2) * (1 + t^2)) := mul_le_mul_of_pos_of_nonneg_bound
              (pos_of_two_sq_nonneg (sq_nonneg ‖z‖) (sq_nonneg t)) h1 (by positivity) h_sum
        _ = (C₀ + C₁) * (1 + ‖z‖^2) * (1 + t^2) := by ring
    exact poly_bound_trans h_sum h_expand
  have h_exp_ge_one : Real.exp (t^2 / 4) ≥ 1 := Real.one_le_exp (by positivity)
  have hC₀_nonneg : C₀ ≥ 0 := C_nonneg_of_norm_polynomial_bound g hC₀
  have hC₁_nonneg : C₁ ≥ 0 := C_nonneg_of_norm_polynomial_bound (fun z => fderiv ℝ g z) hC₁
  have hcoeff : (C₀ + C₁) * (1 + ‖z‖^2) ≥ 0 := by
    apply mul_nonneg
    · exact add_nonneg_of_nonneg hC₀_nonneg hC₁_nonneg
    · exact one_add_sq_nonneg ‖z‖
  have h1p : (1 + |t|^2) ≥ 0 := by positivity
  have h2p : (C₀ + C₁) * (1 + ‖z‖^2) * (1 + |t|^2) ≥ 0 := mul_nonneg hcoeff h1p
  calc |g_z t| + |deriv g_z t|
      ≤ (C₀ + C₁) * (1 + ‖z‖^2) * (1 + t^2) := h_poly_bound
    _ = (C₀ + C₁) * (1 + ‖z‖^2) * (1 + |t|^2) := by rw [sq_abs]
    _ = (C₀ + C₁) * (1 + ‖z‖^2) * (1 + |t|^2) * 1 := by ring
    _ ≤ (C₀ + C₁) * (1 + ‖z‖^2) * (1 + |t|^2) * Real.exp (t^2 / 4) :=
        mul_le_mul_of_nonneg_left h_exp_ge_one h2p

/-- Multivariate Gaussian integration by parts: `E[z_i · g(z)] = E[∂_i g(z)]` for `z ~ γⁿ`, when `g`
is differentiable and `g` and `fderiv ℝ g` grow at most quadratically.

By `integral_gaussianPi_resample`, both sides are integrals over `z` of one-dimensional integrals
over the resampled `i`-th coordinate `t ↦ update z i t`. For each `z`, the one-dimensional identity
`gaussianIBP_1d` applied to the section `t ↦ g(update z i t)` equates the inner integrals. -/
lemma gaussianIBP {n : ℕ} (g : (Fin n → ℝ) → ℝ) (i : Fin n) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^2))
    (hg_grad_growth : ∃ C : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^2)) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, z i * g z ∂γn = ∫ z, gradient' g z i ∂γn := by
  intro γn

  -- Step 1: rewrite both sides with the resampling identity `integral_gaussianPi_resample`.
  have h_resample : ∀ f : (Fin n → ℝ) → ℝ,
      Measurable f → Integrable f γn →
      (∀ z, Integrable (fun t => f (Function.update z i t)) (ProbabilityTheory.gaussianReal 0 1)) →
      ∫ z, f z ∂γn = ∫ z, ∫ t, f (Function.update z i t) ∂(ProbabilityTheory.gaussianReal 0 1) ∂γn :=
    fun f hf_meas hf_int hf_int_coord => integral_gaussianPi_resample i f hf_meas hf_int hf_int_coord

  have h_lhs_fubini : ∫ z, z i * g z ∂γn =
                      ∫ z, ∫ t, t * g (Function.update z i t) ∂(ProbabilityTheory.gaussianReal 0 1) ∂γn := by
    rw [h_resample (fun z => z i * g z)]
    · congr 1
      ext z
      congr 1
      ext t
      simp only [Function.update_self]
    · apply Measurable.mul
      · exact measurable_pi_apply i
      · exact hg.continuous.measurable
    · exact integrable_coord_mul_g_gaussianPi g i hg hg_growth
    · intro w
      have h_eq : (fun t => (Function.update w i t) i * g (Function.update w i t)) =
                  (fun t => t * g (Function.update w i t)) := by
        ext t; simp only [Function.update_self]
      rw [h_eq]
      exact integrable_t_mul_g_section_gaussianReal g w i hg hg_growth

  have h_rhs_fubini : ∫ z, gradient' g z i ∂γn =
                      ∫ z, ∫ t, gradient' g (Function.update z i t) i
                           ∂(ProbabilityTheory.gaussianReal 0 1) ∂γn := by
    have heq : (fun z => gradient' g z i) = (fun z => gradient' g (Function.update z i (z i)) i) := by
      ext z
      congr 1
      exact (Function.update_eq_self i z).symm
    rw [heq, h_resample (fun z => gradient' g (Function.update z i (z i)) i)]
    · congr 1
      ext z
      congr 1
      ext t
      congr 1
      simp only [Function.update_self, Function.update_idem]
    · have h_simp : (fun z => gradient' g (Function.update z i (z i)) i) = (fun z => gradient' g z i) := by
        ext z; congr 1; exact Function.update_eq_self i z
      rw [h_simp]
      have h_grad_eq : (fun z => gradient' g z i) = (fun z => fderiv ℝ g z (Pi.single i 1)) :=
        funext fun z => Gaussian.gradient'_apply_eq_fderiv_pi_single g z hg.differentiableAt i
      rw [h_grad_eq]
      exact measurable_fderiv_apply_const ℝ g (Pi.single i 1)
    · -- `|gradient' g z i| ≤ ‖fderiv ℝ g z‖ ≤ C₁ (1 + ‖z‖²)`, which is Gaussian-integrable.
      have h_simp : (fun z => gradient' g (Function.update z i (z i)) i) = (fun z => gradient' g z i) := by
        ext z; congr 1; exact Function.update_eq_self i z
      rw [h_simp]
      have h_grad_eq : (fun z => gradient' g z i) = (fun z => fderiv ℝ g z (Pi.single i 1)) :=
        funext fun z => Gaussian.gradient'_apply_eq_fderiv_pi_single g z hg.differentiableAt i
      rw [h_grad_eq]
      obtain ⟨C₁, hC₁⟩ := hg_grad_growth
      have hC₁_nonneg : 0 ≤ C₁ := C_nonneg_of_norm_polynomial_bound (fun z => fderiv ℝ g z) hC₁
      have h_meas : AEStronglyMeasurable (fun z => fderiv ℝ g z (Pi.single i 1)) γn :=
        (measurable_fderiv_apply_const ℝ g (Pi.single i 1)).aestronglyMeasurable
      have h_norm_sq_int : Integrable (fun z : Fin n → ℝ => ‖z‖^2) γn := integrable_norm_sq_gaussianPi n
      have h_dom_int : Integrable (fun z => C₁ * (1 + ‖z‖^2)) γn := by
        apply Integrable.const_mul
        exact Integrable.add (integrable_const 1) h_norm_sq_int
      apply Integrable.mono' h_dom_int h_meas
      filter_upwards with z
      calc ‖fderiv ℝ g z (Pi.single i 1)‖
        _ ≤ ‖fderiv ℝ g z‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ g z‖ := by rw [pi_single_one_norm, mul_one]
        _ ≤ C₁ * (1 + ‖z‖^2) := hC₁ z
    · intro z
      have h_simp_goal : (fun t => gradient' g (Function.update (Function.update z i t) i
            ((Function.update z i t) i)) i) = (fun t => gradient' g (Function.update z i t) i) := by
        ext t
        simp only [Function.update_self, Function.update_idem]
      rw [h_simp_goal]
      exact integrable_gradient_section_gaussianReal g z i hg hg_grad_growth

  rw [h_lhs_fubini, h_rhs_fubini]

  -- Step 2: for each fixed `z`, the inner integrals agree by one-dimensional IBP applied to the
  -- section `g_z(t) = g(update z i t)`.
  have h_section_ibp : ∀ z, ∫ t, t * g (Function.update z i t)
                              ∂(ProbabilityTheory.gaussianReal 0 1) =
                            ∫ t, gradient' g (Function.update z i t) i
                              ∂(ProbabilityTheory.gaussianReal 0 1) := by
    intro z
    let g_z : ℝ → ℝ := fun t => g (Function.update z i t)

    have hg_z_diff : Differentiable ℝ g_z := by
      intro t
      apply DifferentiableAt.comp
      · exact hg.differentiableAt
      · -- `t ↦ update z i t` is differentiable
        exact (hasDerivAt_update z i t).differentiableAt

    have hg_z_growth : ∃ C : ℝ, ∀ t, |g_z t| + |deriv g_z t| ≤ C * (1 + |t|^2) * Real.exp (t^2 / 4) :=
      section_polynomial_growth_bound g z i hg hg_growth hg_grad_growth


    have h_ibp := gaussianIBP_1d g_z hg_z_diff hg_z_growth

    -- `g_z' (t) = ∂_i g(update z i t)`
    have h_deriv_eq_grad : ∀ t, deriv g_z t = gradient' g (Function.update z i t) i := by
      intro t
      unfold gradient'
      simp only [Function.update_idem, Function.update_self]
      rw [← fderiv_apply_one_eq_deriv]
      rfl

    simp only [h_deriv_eq_grad] at h_ibp
    exact h_ibp

  -- Step 3: integrate the sectionwise identity over `z`.
  congr 1
  ext z
  exact h_section_ibp z
end Gaussian
