import Invariance.Mossel.CJ.Product.TaylorRemainder
import Invariance.Mossel.CJ.TensorPrefix.ZetaTaylor

/-!
# Tensor-prefix product Taylor expansion

This file applies the product Taylor remainder for a coordinatewise smooth product to the
tensor-prefix coefficient model, for the `truncProd` case of Theorems 4.1 and 4.2 of Mossel,
*Gaussian bounds for noise correlation of functions*. It is the product-side analogue of
`Invariance.Mossel.CJ.TensorPrefix.ZetaTaylor`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/--
Product Taylor remainder for the tensor-prefix evaluation of a vector coefficient model, after
splitting coordinate `i` into an inactive base plus an active increment.

This is the Taylor estimate needed for the `truncProd` case of Theorem 4.2 of Mossel.
-/
theorem abs_avg_productSmooth_tensorPrefixEval_sub_avg_productTaylorLowAlong_coordinateSplit_le
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (i : Fin (n + 1))
    {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃) :
    |(FiniteProbabilityMass.tensorPrefixMass prob n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            productSmooth ψ (Q.tensorPrefixEval prob E x)) -
        (FiniteProbabilityMass.tensorPrefixMass prob n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            productTaylorLowAlong ψ
              (fun j : Fin k => Q.tensorPrefixCoordinateInactiveValue prob E i j x)
              (fun j : Fin k => Q.tensorPrefixCoordinateActiveIncrement prob E i j x))|
      ≤ productLineThirdConstant D₁ D₂ D₃ / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass prob n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |Q.tensorPrefixCoordinateActiveIncrement prob E i a x *
                Q.tensorPrefixCoordinateActiveIncrement prob E i b x *
                Q.tensorPrefixCoordinateActiveIncrement prob E i c x|)) := by
  let μ := FiniteProbabilityMass.tensorPrefixMass prob n
  let base : NonemptyTensorPowerType Ω n → Fin k → ℝ :=
    fun x j => Q.tensorPrefixCoordinateInactiveValue prob E i j x
  let inc : NonemptyTensorPowerType Ω n → Fin k → ℝ :=
    fun x j => Q.tensorPrefixCoordinateActiveIncrement prob E i j x
  have hTaylor :=
    Invariance.Mossel.FiniteProbabilityMass.abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le_of_scalarProductC3Bounds
      μ Hψ base inc
  have hfirst :
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          productSmooth ψ (fun j : Fin k => base x j + inc x j))
        =
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          productSmooth ψ (Q.tensorPrefixEval prob E x)) := by
    refine congrArg (FiniteProbabilityMass.avg μ) ?_
    funext x
    refine congrArg (productSmooth ψ) ?_
    funext j
    exact (Q.tensorPrefixEval_coord_eq_inactive_add_active prob E i x j).symm
  simpa [μ, base, inc, hfirst] using hTaylor

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
