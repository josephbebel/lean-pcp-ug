import Invariance.Mossel.SmoothedTruncation.TwoMass

/-!
# Pointwise low/high decomposition after tensor-prefix evaluation

The smoothed truncation estimates apply to a decomposition `full = low + tail` of a function.
For the coefficient model used in Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation
of functions*, this file proves that evaluating a multilinear polynomial at any point equals the
sum of the evaluations of its degree-`≤ d` and degree-`> d` parts, for scalar and vector-valued
models.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
For every `d` and every point `x`, the tensor-prefix evaluation of `Q` is the sum of the
evaluations of `Q.lowDegreePart d` and `Q.highDegreePart d` at `x`.
-/
theorem tensorPrefixEval_eq_lowDegreePart_add_highDegreePart
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) (x : NonemptyTensorPowerType Ω n) :
    Q.tensorPrefixEval P E x =
      (Q.lowDegreePart d).tensorPrefixEval P E x +
        (Q.highDegreePart d).tensorPrefixEval P E x := by
  unfold tensorPrefixEval FiniteOrthonormalEnsemble.tensorPrefixLinearEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [← add_mul]
  congr 1
  change Q.coeff
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)
    =
      (Q.lowDegreePart d).coeff
        (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) +
      (Q.highDegreePart d).coeff
        (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)
  exact Q.coeff_eq_lowDegreePart_add_highDegreePart d
    (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/--
Vector-valued form: each coordinate of the tensor-prefix evaluation of `Q` is the sum of the
corresponding coordinates of the evaluations of its low- and high-degree parts.
-/
theorem tensorPrefixEval_eq_lowDegreePart_add_highDegreePart
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) (x : NonemptyTensorPowerType Ω n) (j : Fin k) :
    Q.tensorPrefixEval P E x j =
      (Q.lowDegreePart d).tensorPrefixEval P E x j +
        (Q.highDegreePart d).tensorPrefixEval P E x j := by
  exact (Q.coord j).tensorPrefixEval_eq_lowDegreePart_add_highDegreePart P E d x

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
