import Gaussian.NoiseStability.BorellDefs
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! # Boundary values of the `R_t` path

The functional Borell inequality is proved via the interpolation path
`R_t = E_ρ J(P_t f(X), P_t g(Y))`. These lemmas establish the value at `t = 0`:
`P_0 f = f`, hence `R_0 = E_ρ J(f(X), g(Y))`. -/

/-- The Ornstein–Uhlenbeck semigroup at `t = 0` is the identity: `P_0 f = f`.

At `t = 0` the correlation is `e^{-0} = 1` and the noise scale `√(1 - 1) = 0`, so
`(P_0 f)(x) = E_Z[f(1·x + 0·Z)] = f(x)`. -/
lemma ornsteinUhlenbeck'_at_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (_hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    ornsteinUhlenbeck' n 0 f x = f x := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  simp only [neg_zero, Real.exp_zero, one_pow, sub_self, Real.sqrt_zero]
  -- Simplify 1 * x i + 0 * z i = x i
  have h_simp : ∀ z : Fin n → ℝ, (fun i => 1 * x i + 0 * z i) = x := fun z => by
    ext i; ring
  simp_rw [h_simp]
  -- Integral of constant f(x) over probability measure = f(x)
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  simp [MeasureTheory.integral_const]

/-- `R_t` at `t = 0` is `gaussianNoiseStabilityJ' n ρ f g = E_ρ[J(f(X), g(Y))]`, since
`P_0 f = f` and `P_0 g = g`. -/
lemma R_t_at_zero {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int : MeasureTheory.Integrable g (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    R_t 0 f g ρ = gaussianNoiseStabilityJ' n ρ f g := by
  unfold R_t R_t' gaussianNoiseStabilityJ'
  -- Show the integrands are equal pointwise, then the integrals are equal
  apply MeasureTheory.integral_congr_ae
  refine ae_of_all _ ?_
  intro xy
  simp [ornsteinUhlenbeck'_at_zero f _ hf_int, ornsteinUhlenbeck'_at_zero g _ hg_int]

set_option maxHeartbeats 4000000



end Gaussian
