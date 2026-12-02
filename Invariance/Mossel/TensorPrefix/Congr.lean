import Invariance.Mossel.TensorPrefix.Permutation

/-!
# Congruence lemmas for finite product spaces

A product over the coordinates `0, …, n` (`tensorPrefixMass`, `tensorPrefixEval`) reads only the
laws and bases at those coordinates. These lemmas state that averages and evaluations agree when
two sequences agree on the first `n + 1` coordinates; they are used in the hybrid argument for
Mossel's invariance principle (`Invariance.Mossel.CJ.OrderedHybridStepData`) to avoid dependent
casts.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Tensor-prefix averages are unchanged when the two probability sequences agree
on the finite prefix and the integrands agree pointwise.
-/
theorem tensorPrefixMass_avg_congr_on_fin
    (P Q : ℕ → FiniteProbabilityMass Ω) {n : ℕ}
    (hprob : ∀ i : Fin (n + 1), P i = Q i)
    (f g : NonemptyTensorPowerType Ω n → ℝ)
    (hfg : ∀ x : NonemptyTensorPowerType Ω n, f x = g x) :
    (tensorPrefixMass P n).avg f =
      (tensorPrefixMass Q n).avg g := by
  unfold FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro x _hx
  have hweight :
      (tensorPrefixMass P n).weight x =
        (tensorPrefixMass Q n).weight x := by
    rw [tensorPrefixMass_weight_eq_finprod P x]
    rw [tensorPrefixMass_weight_eq_finprod Q x]
    refine Finset.prod_congr rfl ?_
    intro i _hi
    rw [hprob i]
  rw [hweight, hfg x]

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
The evaluation of a coefficient model on a product of ensembles depends only on the basis
functions at coordinates `0, …, n`.
-/
theorem tensorPrefixEval_congr_basis_on_fin
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P R : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (F : ∀ i : ℕ, FiniteOrthonormalEnsemble (R i) m)
    (hbasis : ∀ i : Fin (n + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
      (E i).basis a x = (F i).basis a x)
    (x : NonemptyTensorPowerType Ω n) :
    Q.tensorPrefixEval P E x = Q.tensorPrefixEval R F x := by
  unfold tensorPrefixEval FiniteOrthonormalEnsemble.tensorPrefixLinearEval
  refine Finset.sum_congr rfl ?_
  intro a _ha
  congr 1
  rw [FiniteOrthonormalEnsemble.tensorPrefixBasis_eq_finprod P E a x]
  rw [FiniteOrthonormalEnsemble.tensorPrefixBasis_eq_finprod R F a x]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  exact hbasis i
    ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
      (Fin (m + 1)) n a) i)
    ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i)

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/-- Vector-valued form of `tensorPrefixEval_congr_basis_on_fin`. -/
theorem tensorPrefixEval_congr_basis_on_fin
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P R : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (F : ∀ i : ℕ, FiniteOrthonormalEnsemble (R i) m)
    (hbasis : ∀ i : Fin (n + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
      (E i).basis a x = (F i).basis a x)
    (x : NonemptyTensorPowerType Ω n) :
    Q.tensorPrefixEval P E x = Q.tensorPrefixEval R F x := by
  funext j
  exact (Q.coord j).tensorPrefixEval_congr_basis_on_fin P R E F hbasis x

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
