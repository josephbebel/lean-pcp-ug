import Invariance.Mossel.Ensemble.Tensor
import Invariance.Mossel.Multilinear.Moments
import Invariance.Mossel.Tensorization.Pi

/-!
# Reindexing tensor-product orthonormal expansions to multi-indices

`Invariance.Mossel.Ensemble.Tensor` proves Parseval for coefficient arrays indexed by the
right-associated tensor type, while the rest of the Mossel formalization uses
`MultiIndex n m = Fin n -> Fin (m+1)`. This file gives the reindexing between the two
representations and proves the Parseval identity for tensor-product orthonormal ensembles in the
multi-index form.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

universe u

/--
Right-associated nonempty tensor powers are equivalent to functions on the
nonempty finite prefix.  This is the reindexing used to connect tensor-product
basis arrays to `MultiIndex (n+1) m`.
-/
def nonemptyTensorPowerFinEquiv (X : Type u) :
    (n : ℕ) → NonemptyTensorPowerType X n ≃ (Fin (n + 1) → X)
  | 0 =>
      (piFinOneEquiv (fun _ : Fin 1 => X)).symm
  | n + 1 =>
      ((Equiv.refl X).prodCongr (nonemptyTensorPowerFinEquiv X n)).trans
        ((piFinSuccEquiv (fun _ : Fin ((n + 1) + 1) => X)).symm)

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}
variable {P : FiniteProbabilityMass Ω}

/-- The coefficient second moment is nonnegative. -/
theorem secondMomentCoeff_nonneg
    (Q : MultilinearCoefficientModel n m) :
    0 ≤ Q.secondMomentCoeff := by
  unfold secondMomentCoeff
  exact Finset.sum_nonneg fun σ _hσ => Q.coeffSq_nonneg σ

/-- Coefficients of a `MultiIndex` model reindexed by tensor-product basis arrays. -/
def tensorCoeff (Q : MultilinearCoefficientModel (n + 1) m) :
    NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
  fun a =>
    Q.coeff
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)

/--
Tensor-product orthonormal evaluation of a multilinear coefficient model.

This is the finite orthonormal-ensemble interpretation used in Mossel's
Proposition 3.15.
-/
def tensorEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (E : FiniteOrthonormalEnsemble P m) :
    NonemptyTensorPowerType Ω n → ℝ :=
  E.tensorLinearEval n Q.tensorCoeff

/--
The tensor-array square sum is exactly the `MultiIndex` coefficient second
moment after reindexing.
-/
theorem sum_tensorCoeff_sq_eq_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m) :
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.tensorCoeff a ^ (2 : ℕ))
      = Q.secondMomentCoeff := by
  let e :=
    FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  unfold tensorCoeff secondMomentCoeff coeffSq
  change
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.coeff (e a) ^ (2 : ℕ))
      =
    ∑ σ : MultiIndex (n + 1) m, Q.coeff σ ^ (2 : ℕ)
  exact e.sum_comp (fun σ : MultiIndex (n + 1) m => Q.coeff σ ^ (2 : ℕ))

/--
Finite Parseval for a `MultiIndex` coefficient model in a tensor-product orthonormal ensemble:
the second moment of the evaluated polynomial is the sum of squared coefficients. This relates
coefficients to norms, as in Mossel's Proposition 3.15.
-/
theorem secondMoment_tensorEval_eq_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (E : FiniteOrthonormalEnsemble P m) :
    (FiniteProbabilityMass.tensorPowerMass P n).secondMoment (Q.tensorEval E)
      = Q.secondMomentCoeff := by
  unfold tensorEval
  calc
    (FiniteProbabilityMass.tensorPowerMass P n).secondMoment
        (E.tensorLinearEval n Q.tensorCoeff)
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.tensorCoeff a ^ (2 : ℕ) :=
        E.secondMoment_tensorLinearEval n Q.tensorCoeff
    _ = Q.secondMomentCoeff :=
        Q.sum_tensorCoeff_sq_eq_secondMomentCoeff

/--
`L^2` norm form of finite Parseval for tensor-product orthonormal ensembles, as used for
Mossel's Proposition 3.15.
-/
theorem lpNormReal_two_tensorEval_eq_sqrt_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (E : FiniteOrthonormalEnsemble P m) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) 2 (Q.tensorEval E)
      = Real.sqrt Q.secondMomentCoeff := by
  rw [Invariance.MOO.lpNormReal_two_eq_l2Norm]
  unfold Invariance.MOO.l2Norm
  rw [Q.secondMoment_tensorEval_eq_secondMomentCoeff E]

/-- Squared `L^2` norm form of tensor-product Parseval. -/
theorem lpNormReal_two_tensorEval_sq_eq_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (E : FiniteOrthonormalEnsemble P m) :
    (Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPowerMass P n) 2 (Q.tensorEval E)) ^ (2 : ℕ)
      = Q.secondMomentCoeff := by
  rw [Q.lpNormReal_two_tensorEval_eq_sqrt_secondMomentCoeff E]
  exact Real.sq_sqrt Q.secondMomentCoeff_nonneg

end MultilinearCoefficientModel

end

end Invariance.Mossel
