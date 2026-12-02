import Gaussian.OU.PolynomialGrowth.TimesGaussian
import Gaussian.Borell.BivariateIBP.Arithmetic

/-!
# Integrability of `f · ∂ᵢᵢg` against the Gaussian

The Laplacian term in the integration by parts for the Ornstein–Uhlenbeck generator is
Gaussian-integrable when `f` and `∇²g` have polynomial growth.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-- Integrability of `f · ∂ᵢᵢg` (a diagonal Hessian entry, written with `iteratedFDeriv ℝ 2 g`)
against the standard Gaussian measure on `ℝⁿ`, when `f` and `iteratedFDeriv ℝ 2 g` have
polynomial growth. -/
lemma integrable_f_mul_hess
    {f g : (Fin n → ℝ) → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hg_diff : ContDiff ℝ 2 g)
    {Cf mf Cg' mg' : ℝ}
    (hCf_pos : 0 < Cf) (hmf_nn : 0 ≤ mf)
    (hCg'_pos : 0 < Cg') (hmg'_nn : 0 ≤ mg')
    (hf_bound : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖^mf))
    (hg'_bound : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ Cg' * (1 + ‖z‖^mg'))
    (i : Fin n) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    MeasureTheory.Integrable
      (fun x => f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) γn := by
  intro γn
  -- Product of polynomial growth functions has polynomial growth
  let m := mf + mg'
  have hm_nn : 0 ≤ m := by positivity
  let C := 4 * Cf * Cg'
  have h_bound : ∀ z : Fin n → ℝ, ‖f z * iteratedFDeriv ℝ 2 g z ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]‖ ≤
      C * (1 + ‖z‖^m) := fun z => by
    have h_hess_bound : ‖iteratedFDeriv ℝ 2 g z ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]‖ ≤
        ‖iteratedFDeriv ℝ 2 g z‖ := by
      let e_i : Fin n → ℝ := Pi.single i (1 : ℝ)
      have h_e_norm : ‖e_i‖ = 1 := by
        simpa [e_i] using
          (Pi.norm_single (ι := Fin n) (G := fun _ : Fin n => ℝ) (i := i) (y := (1 : ℝ)))
      have h_eq : ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] = ![e_i, e_i] := rfl
      rw [h_eq]
      have h_prod : ∏ j : Fin 2, ‖![e_i, e_i] j‖ = 1 := by
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                   h_e_norm, mul_one]
      calc ‖iteratedFDeriv ℝ 2 g z ![e_i, e_i]‖
          ≤ ‖iteratedFDeriv ℝ 2 g z‖ * ∏ j : Fin 2, ‖![e_i, e_i] j‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 g z‖ * 1 := by rw [h_prod]
        _ = ‖iteratedFDeriv ℝ 2 g z‖ := mul_one _
    calc ‖f z * iteratedFDeriv ℝ 2 g z ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]‖
        = ‖f z‖ * ‖iteratedFDeriv ℝ 2 g z ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]‖ := norm_mul _ _
      _ ≤ ‖f z‖ * ‖iteratedFDeriv ℝ 2 g z‖ := mul_le_mul_of_nonneg_left h_hess_bound (norm_nonneg _)
      _ ≤ (Cf * (1 + ‖z‖^mf)) * (Cg' * (1 + ‖z‖^mg')) := by
          have hf_nn : 0 ≤ Cf * (1 + ‖z‖^mf) := by positivity
          exact mul_le_mul (hf_bound z) (hg'_bound z) (norm_nonneg _) hf_nn
      _ ≤ C * (1 + ‖z‖^m) := by
          have h_poly := polyGrowthProductExponentSumBoundNorm hmf_nn hmg'_nn z
          calc (Cf * (1 + ‖z‖^mf)) * (Cg' * (1 + ‖z‖^mg'))
              = Cf * Cg' * ((1 + ‖z‖^mf) * (1 + ‖z‖^mg')) := by ring
            _ ≤ Cf * Cg' * (4 * (1 + ‖z‖^m)) := mul_le_mul_of_nonneg_left h_poly (by positivity)
            _ = C * (1 + ‖z‖^m) := by simp only [C]; ring
  have h_meas : AEStronglyMeasurable
      (fun x => f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) γn := by
    apply AEStronglyMeasurable.mul hf_diff.continuous.aestronglyMeasurable
    have h_cont : Continuous (iteratedFDeriv ℝ 2 g) := hg_diff.continuous_iteratedFDeriv le_rfl
    have h_eval_cont : Continuous (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Fin n → ℝ) ℝ =>
        M ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) := continuous_eval_const _
    exact (h_eval_cont.comp h_cont).aestronglyMeasurable
  have hdom : Integrable (fun z => C * (1 + ‖z‖^m)) γn := polynomial_times_gaussian_integrable C m hm_nn
  exact Integrable.mono' hdom h_meas (ae_of_all _ h_bound)

end Gaussian
