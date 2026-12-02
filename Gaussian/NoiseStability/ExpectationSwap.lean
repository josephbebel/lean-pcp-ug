import Gaussian.NoiseStability.Expectation
import Gaussian.Borell.RtDeriv.SwapBase

/-!
# Symmetry and the tower law for `gaussianExpectation`

* `gaussianExpectation_swap`: for `|ρ| < 1`, `gaussianExpectation` is invariant under swapping
  `X` and `Y`, by the coordinate-swap invariance of the bivariate Gaussian product measure.
* `gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp`: the tower-law identity
  `E_ρ[g(X) f(Y)] = E[g(X) · (U_ρ f)(X)]`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/--
For `|ρ| < 1` and `(x, y) ↦ F(x, y)` integrable for the correlated measure,
`E_ρ[F(Y, X)] = E_ρ[F(X, Y)]`: `gaussianExpectation` is symmetric under swapping the two
correlated Gaussian inputs, by the swap invariance of the bivariate Gaussian measure.
-/
lemma gaussianExpectation_swap
    (ρ : ℝ) (hρ : |ρ| < 1)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          F (fun i => (xy i).1) (fun i => (xy i).2))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    gaussianExpectation (n := n) ρ (fun x y => F y x) =
      gaussianExpectation (n := n) ρ (fun x y => F x y) := by
  classical
  -- Expand `gaussianExpectation` as an integral against the product bivariate Gaussian measure.
  simp only [gaussianExpectation]
  have hswap :=
    (bivariateGaussian_pi_swap_integral (n := n) ρ hρ
      (f := fun xy : Fin n → ℝ × ℝ =>
        F (fun i => (xy i).1) (fun i => (xy i).2))
      (hf := hF_int))

  -- Rewrite the swapped integrand.
  have hpt :
      (fun xy : Fin n → ℝ × ℝ =>
          F (fun i => ((coordSwap xy) i).1) (fun i => ((coordSwap xy) i).2)) =
        fun xy : Fin n → ℝ × ℝ =>
          F (fun i => (xy i).2) (fun i => (xy i).1) := by
    funext xy
    -- `coordSwap` swaps each coordinate pair.
    simp [coordSwap]

  -- `hswap` says the integral is invariant under `coordSwap`.
  simpa [hpt] using hswap

/--
Tower-law identity: for measurable `g`, `f` with `(x, z) ↦ g(x) f(ρx + √(1-ρ²) z)` integrable
for `γⁿ ⊗ γⁿ`, `E_ρ[g(X) f(Y)] = E[g(X) · (U_ρ f)(X)]`.

This is `gaussianExpectation_eq_iterated_integral` with `F(x, y) = g(x) f(y)`, followed by
pulling `g(x)` out of the inner integral.
-/
lemma gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp
    (ρ : ℝ)
    (g f : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hf_meas : Measurable f)
    (h_int :
      Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          (g z₁z₂.1) *
            f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        ((gaussianPi n).prod (gaussianPi n))) :
    gaussianExpectation (n := n) ρ (fun x y => g x * f y) =
      ∫ x, g x * gaussianNoiseOp n ρ f x ∂(gaussianPi n) := by
  -- Apply the tower law for `gaussianExpectation`.
  have hF_meas :
      Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (g xy.1) * (f xy.2)) := by
    exact (hg_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)

  have h_tower :=
    gaussianExpectation_eq_iterated_integral (n := n) ρ
      (F := fun x y => g x * f y)
      (hF_meas := by
        simpa using hF_meas)
      (hF_int := h_int)

  -- Rewrite the tower-law RHS: pull `g x` out of the inner integral.
  have h_pull :
      (∫ x : Fin n → ℝ,
          ∫ z : Fin n → ℝ,
            g x * f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂gaussianPi n
          ∂gaussianPi n) =
        ∫ x : Fin n → ℝ,
          g x *
            ∫ z : Fin n → ℝ,
              f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂gaussianPi n
            ∂gaussianPi n := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simpa using
      (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := g x)
        (f := fun z : Fin n → ℝ => f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)))

  -- Finish by chaining the tower-law identity with `h_pull`, then fold back `gaussianNoiseOp`.
  calc
    gaussianExpectation (n := n) ρ (fun x y => g x * f y) =
        ∫ x : Fin n → ℝ,
          ∫ z : Fin n → ℝ, g x * f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂gaussianPi n
          ∂gaussianPi n := h_tower
    _ =
        ∫ x : Fin n → ℝ,
          g x *
            ∫ z : Fin n → ℝ, f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂gaussianPi n
          ∂gaussianPi n := h_pull
    _ = ∫ x, g x * gaussianNoiseOp n ρ f x ∂gaussianPi n := by
          simp [gaussianNoiseOp, Gaussian.gaussianPi, _root_.gaussianPi, mul_comm]

end

end Gaussian
