import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Uniformizable
import Gaussian.OU.Differentiation.IntegralCLM
import Gaussian.OU.Differentiation.VarianceCLM

/-!
# The product of standard Gaussians is Gaussian

The measure `∏ᵢ N(0,1)` on `Fin n → ℝ` is an `IsGaussian` measure: every continuous linear
functional pushes it forward to a one-dimensional Gaussian.
-/

namespace Gaussian
/-- The `n`-dimensional product of standard Gaussians is a Gaussian measure.

The proof checks the characteristic-function criterion `isGaussian_of_charFunDual_eq`: the
characteristic function of the product is the product of the one-dimensional ones, and a
continuous linear functional `L(z) = ∑ᵢ aᵢ zᵢ` has mean `0` and variance `∑ᵢ aᵢ²` under the
product measure. -/
instance isGaussian_gaussianReal_pi (n : ℕ) :
    ProbabilityTheory.IsGaussian
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  induction n with
  | zero =>
    -- For `Fin 0` the space is a singleton and `Measure.pi` is the Dirac measure.
    have : Unique (Fin 0 → ℝ) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => ℝ)
    have h_eq : MeasureTheory.Measure.pi (fun _ : Fin 0 => ProbabilityTheory.gaussianReal 0 1) =
        MeasureTheory.Measure.dirac default := by
      apply MeasureTheory.Measure.pi_of_empty
    rw [h_eq]
    infer_instance
  | succ n ih =>
    -- Characteristic-function criterion: `charFunDual` of the product is the product of the
    -- one-dimensional factors `exp(-aᵢ²/2)`, which matches `exp(i μ[L] - Var[L]/2)`.
    apply ProbabilityTheory.isGaussian_of_charFunDual_eq
    intro L
    rw [MeasureTheory.charFunDual_pi]
    simp_rw [ProbabilityTheory.IsGaussian.charFunDual_eq]
    -- For `gaussianReal 0 1`, the variance of `L` is `(L 1)²`.
    simp only [ProbabilityTheory.variance_continuousLinearMap_gaussianReal, NNReal.coe_one,
               mul_one, Real.coe_toNNReal']
    simp only [max_eq_left (sq_nonneg _)]
    rw [← Complex.exp_sum]
    congr 1

    -- `∫ L ∂γⁿ = 0`
    let γ := fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1
    have h_integral_zero : ∫ x, L x ∂MeasureTheory.Measure.pi γ = 0 :=
      integral_continuousLinearMap_pi_gaussianReal L
    have h_integral_zero' :
        ∫ x, (↑(L x) : ℂ) ∂MeasureTheory.Measure.pi γ = 0 := by
      calc
        ∫ x, (↑(L x) : ℂ) ∂MeasureTheory.Measure.pi γ
            = ↑(∫ x, L x ∂MeasureTheory.Measure.pi γ) := by
                simpa only using
                  (integral_complex_ofReal (f := fun x => L x) (μ := MeasureTheory.Measure.pi γ))
        _ = 0 := by simp only [h_integral_zero, Complex.ofReal_zero]

    -- `Var[L] = ∑ᵢ (L(single i 1))²`
    have h_variance_eq : ProbabilityTheory.variance L (MeasureTheory.Measure.pi γ) =
        ∑ i : Fin (n + 1), ((L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ) i)) 1) ^ 2 :=
      variance_continuousLinearMap_pi_gaussianReal L
    have h_variance_eq' :
        (↑(ProbabilityTheory.variance L (MeasureTheory.Measure.pi γ)) : ℂ) =
          ↑(∑ i : Fin (n + 1), ((L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ) i)) 1) ^ 2) :=
      congrArg (fun r : ℝ => (r : ℂ)) h_variance_eq

    rw [h_integral_zero', h_variance_eq']
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.single_apply, Function.comp_apply,
      Complex.ofReal_pow, Finset.sum_sub_distrib, zero_mul, Complex.ofReal_sum, Finset.sum_div,
      zero_sub, sub_eq_neg_self]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have h_int_i_real :
        ∫ (x : ℝ), L (Pi.single i x) ∂ProbabilityTheory.gaussianReal 0 1 = 0 := by
      simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.single_apply,
        Function.comp_apply, Pi.single_zero, map_zero] using
        (ProbabilityTheory.integral_continuousLinearMap_gaussianReal (μ := 0) (v := 1) (L :=
          (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ) i))))
    have h_int_i :
        ∫ (x : ℝ), (↑(L (Pi.single i x)) : ℂ) ∂ProbabilityTheory.gaussianReal 0 1 = 0 := by
      calc
        ∫ (x : ℝ), (↑(L (Pi.single i x)) : ℂ) ∂ProbabilityTheory.gaussianReal 0 1
            = ↑(∫ (x : ℝ), L (Pi.single i x) ∂ProbabilityTheory.gaussianReal 0 1) := by
                simpa only using
                  (integral_complex_ofReal (f := fun x : ℝ => L (Pi.single i x)) (μ :=
                    ProbabilityTheory.gaussianReal 0 1))
        _ = 0 := by simp only [h_int_i_real, Complex.ofReal_zero]
    simp only [h_int_i, zero_mul]
end Gaussian
