import Invariance.Mossel.Ensemble.Complete

/-!
# Complete tensor-power ensembles as one-coordinate ensembles

A block of coordinates is a tensor power of a one-coordinate space, but in Mossel's block
invariance theorem it is treated as a single coordinate. This file shows that the tensor-product
basis of a complete one-coordinate ensemble is a complete orthonormal ensemble
(`tensorPowerAsCompleteEnsemble`) on the whole block, indexed by `Fin (M + 1)` through a
chosen equivalence with the tensor-product basis indices that sends `0` to the all-constant index.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

/-- The all-constant tensor-product basis index. -/
def nonemptyTensorPowerZeroIndex (m : ℕ) :
    (n : ℕ) → NonemptyTensorPowerType (Fin (m + 1)) n
  | 0 => (0 : Fin (m + 1))
  | n + 1 => (0, nonemptyTensorPowerZeroIndex m n)

@[simp]
theorem nonemptyTensorPowerZeroIndex_zero (m : ℕ) :
    nonemptyTensorPowerZeroIndex m 0 = (0 : Fin (m + 1)) := rfl

@[simp]
theorem nonemptyTensorPowerZeroIndex_succ (m n : ℕ) :
    nonemptyTensorPowerZeroIndex m (n + 1) =
      (0, nonemptyTensorPowerZeroIndex m n) := rfl

end FiniteProbabilityMass

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {P : FiniteProbabilityMass Ω} {m : ℕ}

/-- The all-zero tensor-product basis index is the constant basis vector. -/
theorem tensorBasis_zeroIndex
    (E : FiniteOrthonormalEnsemble P m) :
    ∀ n : ℕ,
      E.tensorBasis n
          (FiniteProbabilityMass.nonemptyTensorPowerZeroIndex m n)
        =
      fun _ : NonemptyTensorPowerType Ω n => 1
  | 0 => by
      funext x
      change E.basis 0 x = 1
      exact congrFun E.basis_zero x
  | n + 1 => by
      funext x
      have htail := congrFun (tensorBasis_zeroIndex E n) x.2
      have hhead := congrFun E.basis_zero x.1
      simp [FiniteProbabilityMass.nonemptyTensorPowerZeroIndex, tensorBasis,
        hhead, htail]

end FiniteOrthonormalEnsemble

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {P : FiniteProbabilityMass Ω} {m : ℕ}

/--
The tensor-product basis of a complete one-coordinate ensemble, as a complete orthonormal ensemble
on the tensor power, indexed by `Fin (M + 1)` through an equivalence `e` with `e 0` the
all-constant index.

The equivalence `e` is a parameter so that a block construction can choose one compatible with
its own description of supports.
-/
def tensorPowerAsCompleteEnsemble
    (E : CompleteFiniteOrthonormalEnsemble P m)
    (n M : ℕ)
    (e : Fin (M + 1) ≃ NonemptyTensorPowerType (Fin (m + 1)) n)
    (he0 : e 0 = FiniteProbabilityMass.nonemptyTensorPowerZeroIndex m n) :
    CompleteFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.tensorPowerMass P n) M where
  ensemble :=
    { basis := fun a x => E.ensemble.tensorBasis n (e a) x
      basis_zero := by
        funext x
        rw [he0]
        exact congrFun (E.ensemble.tensorBasis_zeroIndex n) x
      orthonormal := by
        intro a b
        rw [E.ensemble.avg_tensorBasis_mul_tensorBasis n (e a) (e b)]
        by_cases hab : a = b
        · subst hab
          simp
        · have hne : e a ≠ e b := by
            intro he
            exact hab (e.injective he)
          simp [hab, hne] }
  complete := by
    intro f
    funext x
    have hreconstruct := congrFun (E.tensorReconstruct_eq n f) x
    let F :
        NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
      fun b =>
        (FiniteProbabilityMass.tensorPowerMass P n).avg
            (fun ω : NonemptyTensorPowerType Ω n =>
              f ω * E.ensemble.tensorBasis n b ω) *
          E.ensemble.tensorBasis n b x
    calc
      (∑ a : Fin (M + 1),
          (FiniteProbabilityMass.tensorPowerMass P n).avg
              (fun ω : NonemptyTensorPowerType Ω n =>
                f ω * E.ensemble.tensorBasis n (e a) ω) *
            E.ensemble.tensorBasis n (e a) x)
          =
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n, F b := by
          simpa [F] using (e.sum_comp F)
      _ = f x := by
          simpa [F, tensorReconstruct, tensorCoeff,
            FiniteOrthonormalEnsemble.tensorLinearEval] using hreconstruct

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
