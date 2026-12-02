import Invariance.Mossel.Ensemble.CoefficientComparison
import Invariance.Mossel.Ensemble.ChangeOfBasisPrefix

/-!
# Low-degree influence does not depend on the complete basis

This file extends `Invariance.Mossel.Ensemble.CoefficientComparison` to tensor prefixes. For two
sequences `Eseq`, `Fseq` of complete bases over the same coordinate masses, the coordinatewise
transition matrices are orthogonal and fix the constant basis vector, so the prefix coefficient
models of a function in the two bases differ by a constant-preserving orthogonal change at each
coordinate. Hence its low-degree influences are the same in both bases
(`prefixCoefficientModel_lowDegreeInfluence_transitionBasisSeq`).
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- Coordinatewise transition matrices between two complete basis sequences. -/
def transitionBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m) :
    ℕ → ConstantPreservingOrthogonalMatrix m :=
  fun i : ℕ => transitionOrthogonalMatrix (Eseq i) (Fseq i)

/--
Changing a complete basis sequence by its coordinatewise transition matrices
recovers the target tensor-prefix basis pointwise.
-/
theorem tensorPrefixBasis_changeBasisSeq_transitionBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m) :
    ∀ (n : ℕ)
      (a : NonemptyTensorPowerType (Fin (m + 1)) n)
      (x : NonemptyTensorPowerType Ω n),
      FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
          (sequenceEnsemble
            (changeBasisSeq Eseq (transitionBasisSeq Eseq Fseq))) n a x
        =
      FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
          (sequenceEnsemble Fseq) n a x
  | 0, a, x => by
      change
        ((Eseq 0).ensemble.changeBasis
            (transitionOrthogonalMatrix (Eseq 0) (Fseq 0))).basis a x =
          (Fseq 0).ensemble.basis a x
      exact congrFun
        (changeBasis_transitionOrthogonalMatrix_basis (Eseq 0) (Fseq 0) a) x
  | n + 1, a, x => by
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => Pseq (i + 1)
      let Etail : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => Eseq (i + 1)
      let Ftail : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => Fseq (i + 1)
      have hhead :
          ((Eseq 0).ensemble.changeBasis
              (transitionOrthogonalMatrix (Eseq 0) (Fseq 0))).basis a.1 x.1 =
            (Fseq 0).ensemble.basis a.1 x.1 :=
        congrFun
          (changeBasis_transitionOrthogonalMatrix_basis (Eseq 0) (Fseq 0) a.1)
          x.1
      have htail :=
        tensorPrefixBasis_changeBasisSeq_transitionBasisSeq Etail Ftail n a.2 x.2
      change
        ((Eseq 0).ensemble.changeBasis
            (transitionOrthogonalMatrix (Eseq 0) (Fseq 0))).basis a.1 x.1 *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
            (sequenceEnsemble
              (changeBasisSeq Etail (transitionBasisSeq Etail Ftail))) n a.2 x.2
          =
        (Fseq 0).ensemble.basis a.1 x.1 *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
            (sequenceEnsemble Ftail) n a.2 x.2
      rw [hhead, htail]

theorem tensorPrefixCoeff_changeBasisSeq_transitionBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    tensorPrefixCoeff (changeBasisSeq Eseq (transitionBasisSeq Eseq Fseq)) n f a =
      tensorPrefixCoeff Fseq n f a := by
  unfold tensorPrefixCoeff
  refine congrArg (FiniteProbabilityMass.avg _) ?_
  funext x
  rw [tensorPrefixBasis_changeBasisSeq_transitionBasisSeq Eseq Fseq n a x]

theorem prefixCoefficientModel_changeBasisSeq_transitionBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    prefixCoefficientModel Fseq n f =
      (prefixCoefficientModel Eseq n f).orthogonalChange
        (prefixChangeMatrix (transitionBasisSeq Eseq Fseq) n) := by
  let U := transitionBasisSeq Eseq Fseq
  calc
    prefixCoefficientModel Fseq n f
        =
      prefixCoefficientModel (changeBasisSeq Eseq U) n f := by
        apply MultilinearCoefficientModel.ext_coeff
        intro σ
        let e := nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
        let a : NonemptyTensorPowerType (Fin (m + 1)) n := e.symm σ
        change
          tensorPrefixCoeff Fseq n f a =
            tensorPrefixCoeff (changeBasisSeq Eseq U) n f a
        exact (tensorPrefixCoeff_changeBasisSeq_transitionBasisSeq
          Eseq Fseq n f a).symm
    _ =
      (prefixCoefficientModel Eseq n f).orthogonalChange
        (prefixChangeMatrix U n) :=
        prefixCoefficientModel_changeBasisSeq Eseq U n f

/--
The low-degree influences of a function on a tensor prefix are the same whether its coefficient
model is computed in the complete basis sequence `Eseq` or `Fseq` over the same coordinate masses.
The proof applies `lowDegreeInfluence_orthogonalChange` to the coordinatewise transition matrices.
-/
theorem prefixCoefficientModel_lowDegreeInfluence_transitionBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (d : ℕ) (i : Fin (n + 1)) :
    (prefixCoefficientModel Fseq n f).lowDegreeInfluence d i =
      (prefixCoefficientModel Eseq n f).lowDegreeInfluence d i := by
  rw [prefixCoefficientModel_changeBasisSeq_transitionBasisSeq Eseq Fseq n f]
  exact (prefixCoefficientModel Eseq n f).lowDegreeInfluence_orthogonalChange
    (prefixChangeMatrix (transitionBasisSeq Eseq Fseq) n) d i

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
