import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian integrals of linear functionals

A continuous linear functional has integral `0` under `∏ᵢ N(0,1)`.
-/

namespace Gaussian
open _root_.MeasureTheory
/-- The integral of a continuous linear functional over a product of centered Gaussians is zero:
for `γⁿ = ∏ᵢ N(0,1)`, `∫ L(x) dγⁿ(x) = 0` for every continuous linear `L`.

**Proof**: `L(x) = ∑ᵢ aᵢ xᵢ` with `aᵢ = L(eᵢ)`, so by linearity of the integral
  ∫ L(x) dγⁿ = ∑ᵢ aᵢ (∫ xᵢ dγⁿ) = ∑ᵢ aᵢ (∫ t dN(0,1)) = 0,
using `integral_comp_eval` and `integral_id_gaussianReal`.
-/
lemma integral_continuousLinearMap_pi_gaussianReal {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    let γ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1
    ∫ x, L x ∂MeasureTheory.Measure.pi γ = 0 := by
  intro γ
  -- Step 1: `L(x) = ∑ᵢ xᵢ · L(eᵢ)`
  have h_decomp : ∀ x : Fin n → ℝ,
      L x = ∑ i : Fin n, x i * L (Pi.single i 1) := fun x => by
    calc L x = L.toLinearMap x := rfl
      _ = ∑ i, x i • L.toLinearMap (fun j => if i = j then 1 else 0) :=
          L.toLinearMap.pi_apply_eq_sum_univ x
      _ = ∑ i, x i * L (Pi.single i 1) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [smul_eq_mul, ContinuousLinearMap.coe_coe]
          congr 2
          ext j; simp only [Pi.single_apply, eq_comm]
  -- Step 2: Rewrite integrand using decomposition, then swap integral and sum
  have h_integral_eq : ∫ x, L x ∂MeasureTheory.Measure.pi γ =
      ∫ x, ∑ i : Fin n, x i * L (Pi.single i 1) ∂MeasureTheory.Measure.pi γ := by
    congr 1 with x; exact h_decomp x
  rw [h_integral_eq, MeasureTheory.integral_finsetSum Finset.univ]
  -- Step 3: Each term is aᵢ * ∫ xᵢ dγⁿ = aᵢ * ∫ id dγ = aᵢ * 0 = 0
  apply Finset.sum_eq_zero
  intro i _
  have hmul :
      ∫ a : Fin n → ℝ, a i * L (Pi.single i 1) ∂MeasureTheory.Measure.pi γ =
        (∫ a : Fin n → ℝ, a i ∂MeasureTheory.Measure.pi γ) * L (Pi.single i 1) := by
    simpa using (MeasureTheory.integral_mul_const
      (f := fun a : Fin n → ℝ => a i) (r := L (Pi.single i 1))
      (μ := MeasureTheory.Measure.pi γ))
  -- `∫ xᵢ dγⁿ = ∫ t dN(0,1)`
  have h_eval : ∫ x, x i ∂MeasureTheory.Measure.pi γ = ∫ t, t ∂γ i := by
    have h := MeasureTheory.integral_comp_eval (μ := γ) (i := i)
      (f := fun t : ℝ => t) aestronglyMeasurable_id
    exact h
  rw [hmul, h_eval, ProbabilityTheory.integral_id_gaussianReal, zero_mul]
  -- Integrability for integral_finsetSum
  · intro i _
    refine Integrable.mul_const ?_ _
    exact MeasureTheory.integrable_comp_eval ProbabilityTheory.IsGaussian.integrable_id
end Gaussian
