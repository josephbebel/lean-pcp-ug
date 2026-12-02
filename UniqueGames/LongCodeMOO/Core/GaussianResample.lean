import Gaussian.Linear.Resample
import Gaussian.Measure.Mean
import Gaussian.Bivariate.Moments

/-!
# Gaussian resampling of one coordinate

If a weight `A` on `ℝⁿ` does not depend on coordinate `k`, then under the standard Gaussian
measure `E[A z_k] = 0`, `E[A z_k²] = E[A]`, and `E[A z_k z_l] = 0` for `l ≠ k`. Each is proved by
resampling coordinate `k` (`Gaussian.integral_gaussianPi_resample`). These identities give the
first- and second-order Gaussian terms in the one-coordinate replacement step.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory

noncomputable section

/-- If `A` does not depend on coordinate `k`, then `E[A z_k] = 0` under the standard Gaussian. -/
theorem gaussianMean_mul_coord_eq_zero_of_update_invariant
    {n : ℕ} (k : Fin n)
    (A : (Fin n → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd : ∀ z : Fin n → ℝ, ∀ t : ℝ, A (Function.update z k t) = A z)
    (hprod_int :
      Integrable
        (fun z => A z * z k)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    gaussianMean n (fun z => A z * z k) = 0 := by
  let F : (Fin n → ℝ) → ℝ := fun z => A z * z k
  have hF_meas : Measurable F := hA_meas.mul (measurable_pi_apply k)
  have hF_sec :
      ∀ z, Integrable (fun t => F (Function.update z k t)) (gaussianReal 0 1) := by
    intro z
    have hEq :
        (fun t => F (Function.update z k t)) = fun t => A z * t := by
      funext t
      simp [F, hAupd]
    rw [hEq]
    simpa using _root_.Gaussian.integrable_id_gaussianReal.const_mul (A z)
  have hresample := Gaussian.integral_gaussianPi_resample k F hF_meas hprod_int hF_sec
  unfold gaussianMean
  rw [hresample]
  have hzero :
      (fun z : Fin n → ℝ => ∫ t, F (Function.update z k t) ∂gaussianReal 0 1)
        =
      fun _ => 0 := by
    funext z
    rw [show (∫ t, F (Function.update z k t) ∂gaussianReal 0 1)
        =
      ∫ t, A z * t ∂gaussianReal 0 1 by
        congr with t
        simp [F, hAupd]]
    rw [integral_const_mul, Gaussian.gaussianReal_mean]
    ring
  rw [hzero]
  simp

/-- If `A` does not depend on coordinate `k`, then `E[A z_k²] = E[A]` under the standard
Gaussian. -/
theorem gaussianMean_mul_coord_sq_eq_gaussianMean_of_update_invariant
    {n : ℕ} (k : Fin n)
    (A : (Fin n → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd : ∀ z : Fin n → ℝ, ∀ t : ℝ, A (Function.update z k t) = A z)
    (hprod_int :
      Integrable
        (fun z => A z * (z k) ^ 2)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    gaussianMean n (fun z => A z * (z k) ^ 2) = gaussianMean n A := by
  let F : (Fin n → ℝ) → ℝ := fun z => A z * (z k) ^ 2
  have hzk_meas : Measurable fun z : Fin n → ℝ => z k := measurable_pi_apply k
  have hF_meas : Measurable F := hA_meas.mul (hzk_meas.pow_const 2)
  have hF_sec :
      ∀ z, Integrable (fun t => F (Function.update z k t)) (gaussianReal 0 1) := by
    intro z
    have hEq :
        (fun t => F (Function.update z k t)) = fun t => A z * t ^ 2 := by
      funext t
      simp [F, hAupd]
    rw [hEq]
    simpa using _root_.Gaussian.integrable_sq_gaussianReal.const_mul (A z)
  have hresample := Gaussian.integral_gaussianPi_resample k F hF_meas hprod_int hF_sec
  unfold gaussianMean
  rw [hresample]
  refine integral_congr_ae ?_
  filter_upwards with z
  have hEq :
      (∫ t, F (Function.update z k t) ∂gaussianReal 0 1)
        =
      ∫ t, A z * t ^ 2 ∂gaussianReal 0 1 := by
    congr with t
    simp [F, hAupd]
  rw [hEq]
  rw [integral_const_mul]
  rw [Gaussian.gaussianReal_sq]
  ring

/-- If `A` does not depend on coordinate `k` and `l ≠ k`, then `E[A z_k z_l] = 0` under the
standard Gaussian. -/
theorem gaussianMean_mul_two_coords_eq_zero_of_update_invariant
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l)
    (A : (Fin n → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd : ∀ z : Fin n → ℝ, ∀ t : ℝ, A (Function.update z k t) = A z)
    (hprod_int :
      Integrable
        (fun z => A z * z k * z l)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    gaussianMean n (fun z => A z * z k * z l) = 0 := by
  let F : (Fin n → ℝ) → ℝ := fun z => A z * z k * z l
  have hk_meas : Measurable fun z : Fin n → ℝ => z k := measurable_pi_apply k
  have hl_meas : Measurable fun z : Fin n → ℝ => z l := measurable_pi_apply l
  have hF_meas : Measurable F := (hA_meas.mul hk_meas).mul hl_meas
  have hF_sec :
      ∀ z, Integrable (fun t => F (Function.update z k t)) (gaussianReal 0 1) := by
    intro z
    have hEq :
        (fun t => F (Function.update z k t)) = fun t => (A z * z l) * t := by
      funext t
      have hul : Function.update z k t l = z l := by
        have hlk : l ≠ k := hkl.symm
        simp [Function.update, hlk]
      simp [F, hAupd, hul, mul_left_comm, mul_comm]
    rw [hEq]
    simpa using _root_.Gaussian.integrable_id_gaussianReal.const_mul (A z * z l)
  have hresample := Gaussian.integral_gaussianPi_resample k F hF_meas hprod_int hF_sec
  unfold gaussianMean
  rw [hresample]
  have hzero :
      (fun z : Fin n → ℝ => ∫ t, F (Function.update z k t) ∂gaussianReal 0 1)
        =
      fun _ => 0 := by
    funext z
    rw [show (∫ t, F (Function.update z k t) ∂gaussianReal 0 1)
        =
      ∫ t, (A z * z l) * t ∂gaussianReal 0 1 by
        congr with t
        have hul : Function.update z k t l = z l := by
          have hlk : l ≠ k := hkl.symm
          simp [Function.update, hlk]
        simp [F, hAupd, hul, mul_left_comm, mul_comm]]
    rw [integral_const_mul, Gaussian.gaussianReal_mean]
    ring
  rw [hzero]
  simp

end

end
end UniqueGames
