import Invariance.Mossel.CJ.ScalarTaylor
import Invariance.Mossel.CJ.TensorPrefix.ActiveData
import Invariance.Mossel.SmoothedTruncation.TailBudget

/-!
# Tensor-prefix Taylor expansion for the smoothed truncation `ζ`

This file applies the scalar Taylor remainder for the explicit smoothing `truncSmoothApprox` of
`ζ = trunc` to the tensor-prefix coefficient model, as in the proof of Theorem 4.1 of Mossel,
*Gaussian bounds for noise correlation of functions*. A polynomial is split into the part
inactive in coordinate `i` and the active increment in coordinate `i`; the Taylor remainder is
then bounded by the ordered triple absolute moments of the active increments.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/-- The part of a coefficient model whose monomials are inactive in coordinate `i`. -/
def coordinateInactivePart
    (Q : MultilinearCoefficientModel n m) (i : Fin n) :
    MultilinearCoefficientModel n m where
  coeff σ := if σ i = 0 then Q.coeff σ else 0

@[simp] theorem coordinateInactivePart_coeff
    (Q : MultilinearCoefficientModel n m) (i : Fin n) (σ : MultiIndex n m) :
    (Q.coordinateInactivePart i).coeff σ =
      if σ i = 0 then Q.coeff σ else 0 := rfl

/--
Tensor-prefix evaluation decomposes into the coordinate-inactive part plus the
coordinate-active increment.
-/
theorem tensorPrefixEval_eq_coordinateInactive_add_active
    (Q : MultilinearCoefficientModel (n + 1) m)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (i : Fin (n + 1)) :
    Q.tensorPrefixEval prob E =
      fun x : NonemptyTensorPowerType Ω n =>
        (Q.coordinateInactivePart i).tensorPrefixEval prob E x +
          (Q.coordinateActivePart i).tensorPrefixEval prob E x := by
  funext x
  unfold tensorPrefixEval FiniteOrthonormalEnsemble.tensorPrefixLinearEval tensorCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hcoord :
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) i = 0
  · simp [coordinateInactivePart, coordinateActivePart, hcoord]
  · simp [coordinateInactivePart, coordinateActivePart, hcoord]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/-- Coordinate-inactive tensor-prefix value of component `j` at coordinate `i`. -/
def tensorPrefixCoordinateInactiveValue
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (i : Fin (n + 1)) (j : Fin k) :
    NonemptyTensorPowerType Ω n → ℝ :=
  ((Q.coord j).coordinateInactivePart i).tensorPrefixEval prob E

/-- Each component of a vector tensor-prefix evaluation is its inactive value plus its active
increment in coordinate `i`. -/
theorem tensorPrefixEval_coord_eq_inactive_add_active
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (i : Fin (n + 1)) (x : NonemptyTensorPowerType Ω n) (j : Fin k) :
    Q.tensorPrefixEval prob E x j =
      Q.tensorPrefixCoordinateInactiveValue prob E i j x +
        Q.tensorPrefixCoordinateActiveIncrement prob E i j x := by
  have h :=
    (Q.coord j).tensorPrefixEval_eq_coordinateInactive_add_active prob E i
  simpa [tensorPrefixCoordinateInactiveValue, tensorPrefixCoordinateActiveIncrement,
    VectorMultilinearCoefficientModel.tensorPrefixEval] using congrFun h x

/--
Taylor remainder for `truncSmoothApprox` on the tensor-prefix evaluation of a vector
coefficient model, after splitting coordinate `i` into an inactive base plus an active
increment.

This is the Taylor estimate needed for the `trunc` case of Theorems 4.1 and 4.2 of Mossel.
-/
theorem abs_avg_truncSmoothApprox_tensorPrefixEval_sub_avg_scalarTaylor_coordinateSplit_le
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (i : Fin (n + 1)) {lam : ℝ} (hlam : 0 < lam) :
    |(FiniteProbabilityMass.tensorPrefixMass prob n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            truncSmoothApprox lam (Q.tensorPrefixEval prob E x)) -
        (FiniteProbabilityMass.tensorPrefixMass prob n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam)
              (fun j : Fin k => Q.tensorPrefixCoordinateInactiveValue prob E i j x)
              (fun j : Fin k => Q.tensorPrefixCoordinateActiveIncrement prob E i j x))|
      ≤ (40 / lam) / 6 *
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
    Invariance.Mossel.FiniteProbabilityMass.abs_avg_truncSmoothApprox_add_sub_avg_scalarTaylor_le_orderedTriple
      μ hlam base inc
  have hfirst :
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          truncSmoothApprox lam (fun j : Fin k => base x j + inc x j))
        =
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          truncSmoothApprox lam (Q.tensorPrefixEval prob E x)) := by
    refine congrArg (FiniteProbabilityMass.avg μ) ?_
    funext x
    refine congrArg (truncSmoothApprox lam) ?_
    funext j
    exact (Q.tensorPrefixEval_coord_eq_inactive_add_active prob E i x j).symm
  simpa [μ, base, inc, hfirst] using hTaylor

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
