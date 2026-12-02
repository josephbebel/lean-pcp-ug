import Invariance.Mossel.ARIT.CovarianceBridge
import Invariance.Mossel.Ensemble.Complete
import Invariance.Mossel.TensorPrefix.Congr

/-!
# Role-block coefficient embedding

In Theorem 6.6 of Mossel, "Gaussian bounds for noise correlation of functions" (products of
low-influence functions over pairwise-independent spaces), each coordinate space is a product
`I → Omega` of role spaces, and the combined orthonormal ensemble consists of the constant and
one block of nonconstant basis functions per role, indexed through
`decode : Fin (M + 1) ≃ Option (I × Fin m)`. This file moves each role function's marginal tensor
coefficients into this combined ensemble (`roleCoefficientModel`). The resulting model evaluates
to the role function both on the pairwise-independent source law and on the independent product
law (`tensorPrefixEval_roleCoefficientModel_of_basis`).
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {I Omega : Type*}

/-- The index in the combined ensemble of role `i`'s basis function `a`: `0` (the constant) goes
to `0`, and the nonconstant basis function `a + 1` goes to `decode.symm (some (i, a))`. -/
def roleBasisIndex
    {m M : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (i : I) : Fin (m + 1) -> Fin (M + 1) :=
  Fin.cases 0 (fun a => decode.symm (some (i, a)))

theorem roleBasisFamily_roleBasisIndex
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat} {mass : FiniteProbabilityMass (I -> Omega)}
    (E : forall i : I, FiniteOrthonormalEnsemble (coordinateMarginal mass i) m)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) (a : Fin (m + 1))
    (x : I -> Omega) :
    roleBasisFamily E decode (roleBasisIndex decode i a) x =
      (E i).basis a (x i) := by
  refine Fin.cases ?_ (fun u => ?_) a
  · simp [roleBasisFamily, roleBasisIndex, hzero, (E i).basis_zero]
  · simp [roleBasisFamily, roleBasisIndex]

/-- `roleBasisIndex decode i` applied in every factor of a nonempty tensor power of indices. -/
def tensorRoleBasisIndex
    {m M : Nat} (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (i : I) :
    (n : Nat) -> NonemptyTensorPowerType (Fin (m + 1)) n ->
      NonemptyTensorPowerType (Fin (M + 1)) n
  | 0, a => roleBasisIndex decode i a
  | n + 1, a =>
      (roleBasisIndex decode i a.1, tensorRoleBasisIndex decode i n a.2)

theorem tensorPrefixBasis_pairwiseIndependentRoleEnsemble
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) :
    forall (n : Nat) (a : NonemptyTensorPowerType (Fin (m + 1)) n)
        (x : NonemptyTensorPowerType (I -> Omega) n),
      FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
          (fun t => pairwiseIndependentRoleEnsemble (Pseq t)
            (fun j => (E t j).ensemble) (hpair t) decode hzero)
          n (tensorRoleBasisIndex decode i n a) x =
        FiniteOrthonormalEnsemble.tensorPrefixBasis
          (fun t => coordinateMarginal (Pseq t) i)
          (fun t => (E t i).ensemble) n a (tensorRoleProjection i n x)
  | 0, a, x => by
      exact roleBasisFamily_roleBasisIndex
        (fun j => (E 0 j).ensemble) decode hzero i a x
  | n + 1, a, x => by
      rw [FiniteOrthonormalEnsemble.tensorPrefixBasis,
        tensorRoleBasisIndex, tensorRoleProjection]
      change
        roleBasisFamily (fun j => (E 0 j).ensemble) decode
              (roleBasisIndex decode i a.1) x.1 *
            FiniteOrthonormalEnsemble.tensorPrefixBasis (fun t => Pseq (t + 1))
              (fun t => pairwiseIndependentRoleEnsemble (Pseq (t + 1))
                (fun j => (E (t + 1) j).ensemble) (hpair (t + 1)) decode hzero)
              n (tensorRoleBasisIndex decode i n a.2) x.2 =
          (E 0 i).ensemble.basis a.1 (x.1 i) *
            FiniteOrthonormalEnsemble.tensorPrefixBasis
              (fun t => coordinateMarginal (Pseq (t + 1)) i)
              (fun t => (E (t + 1) i).ensemble) n a.2
              (tensorRoleProjection i n x.2)
      rw [roleBasisFamily_roleBasisIndex
        (fun j => (E 0 j).ensemble) decode hzero i a.1 x.1]
      rw [tensorPrefixBasis_pairwiseIndependentRoleEnsemble
        (fun t => Pseq (t + 1)) (fun t j => E (t + 1) j)
        (fun t j l hjl => hpair (t + 1) j l hjl)
        decode hzero i n a.2 x.2]

theorem tensorPrefixBasis_piProductRoleEnsemble
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (i : I) :
    forall (n : Nat) (a : NonemptyTensorPowerType (Fin (m + 1)) n)
        (x : NonemptyTensorPowerType (I -> Omega) n),
      FiniteOrthonormalEnsemble.tensorPrefixBasis
          (fun t => piProductMass
            (fun j : I => coordinateMarginal (Pseq t) j))
          (fun t => piProductRoleEnsemble
            (fun j : I => coordinateMarginal (Pseq t) j)
            (fun j => (E t j).ensemble) decode hzero)
          n (tensorRoleBasisIndex decode i n a) x =
        FiniteOrthonormalEnsemble.tensorPrefixBasis
          (fun t => coordinateMarginal (Pseq t) i)
          (fun t => (E t i).ensemble) n a (tensorRoleProjection i n x)
  | 0, a, x => by
      exact roleBasisFamily_roleBasisIndex
        (fun j => piProductCoordinateEnsemble
          (fun l : I => coordinateMarginal (Pseq 0) l)
          (fun l => (E 0 l).ensemble) j) decode hzero i a x
  | n + 1, a, x => by
      rw [FiniteOrthonormalEnsemble.tensorPrefixBasis,
        tensorRoleBasisIndex, tensorRoleProjection]
      change
        roleBasisFamily
              (fun j => piProductCoordinateEnsemble
                (fun l : I => coordinateMarginal (Pseq 0) l)
                (fun l => (E 0 l).ensemble) j)
              decode (roleBasisIndex decode i a.1) x.1 *
            FiniteOrthonormalEnsemble.tensorPrefixBasis
              (fun t => piProductMass
                (fun j : I => coordinateMarginal (Pseq (t + 1)) j))
              (fun t => piProductRoleEnsemble
                (fun j : I => coordinateMarginal (Pseq (t + 1)) j)
                (fun j => (E (t + 1) j).ensemble) decode hzero)
              n (tensorRoleBasisIndex decode i n a.2) x.2 =
          (E 0 i).ensemble.basis a.1 (x.1 i) *
            FiniteOrthonormalEnsemble.tensorPrefixBasis
              (fun t => coordinateMarginal (Pseq (t + 1)) i)
              (fun t => (E (t + 1) i).ensemble) n a.2
              (tensorRoleProjection i n x.2)
      rw [roleBasisFamily_roleBasisIndex
        (fun j => piProductCoordinateEnsemble
          (fun l : I => coordinateMarginal (Pseq 0) l)
          (fun l => (E 0 l).ensemble) j)
        decode hzero i a.1 x.1]
      rw [tensorPrefixBasis_piProductRoleEnsemble
        (fun t => Pseq (t + 1)) (fun t j => E (t + 1) j)
        decode hzero i n a.2 x.2]
      rfl

/-- The coefficient model of a role function `f` on the combined ensemble: the coefficient at a
combined multi-index `sigma` is the tensor coefficient of `f` in role `i` at the role multi-index
that `tensorRoleBasisIndex` sends to `sigma`, and `0` if there is none. -/
def roleCoefficientModel
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m)) (i : I) :
    MultilinearCoefficientModel (n + 1) M where
  coeff sigma :=
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
      if tensorRoleBasisIndex decode i n a =
          (nonemptyTensorPowerFinEquiv (Fin (M + 1)) n).symm sigma then
        CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
          (fun t => E t i) n f a
      else 0

theorem roleCoefficientModel_tensorCoeff
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m)) (i : I)
    (b : NonemptyTensorPowerType (Fin (M + 1)) n) :
    (roleCoefficientModel E n f decode i).tensorCoeff b =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        if tensorRoleBasisIndex decode i n a = b then
          CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
            (fun t => E t i) n f a
        else 0 := by
  simp [roleCoefficientModel, MultilinearCoefficientModel.tensorCoeff]

/-- If the combined basis at the indices `tensorRoleBasisIndex decode i n a` agrees with role
`i`'s basis on the role projection (hypothesis `hbasis`), then the role coefficient model of `f`
evaluates to `f ∘ tensorRoleProjection i n`. The two instances of `hbasis` are
`tensorPrefixBasis_pairwiseIndependentRoleEnsemble` and
`tensorPrefixBasis_piProductRoleEnsemble`. -/
theorem tensorPrefixEval_roleCoefficientModel_of_basis
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (Rseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (B : forall t : Nat, FiniteOrthonormalEnsemble (Rseq t) M)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (n : Nat) (f : NonemptyTensorPowerType Omega n -> Real) (i : I)
    (hbasis : forall (a : NonemptyTensorPowerType (Fin (m + 1)) n)
        (x : NonemptyTensorPowerType (I -> Omega) n),
      FiniteOrthonormalEnsemble.tensorPrefixBasis Rseq B n
          (tensorRoleBasisIndex decode i n a) x =
        FiniteOrthonormalEnsemble.tensorPrefixBasis
          (fun t => coordinateMarginal (Pseq t) i)
          (fun t => (E t i).ensemble) n a (tensorRoleProjection i n x))
    (x : NonemptyTensorPowerType (I -> Omega) n) :
    (roleCoefficientModel E n f decode i).tensorPrefixEval Rseq B x =
      f (tensorRoleProjection i n x) := by
  unfold MultilinearCoefficientModel.tensorPrefixEval
    FiniteOrthonormalEnsemble.tensorPrefixLinearEval
  rw [show
    (∑ b : NonemptyTensorPowerType (Fin (M + 1)) n,
        (roleCoefficientModel E n f decode i).tensorCoeff b *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Rseq B n b x) =
      ∑ b : NonemptyTensorPowerType (Fin (M + 1)) n,
        (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          if tensorRoleBasisIndex decode i n a = b then
            CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
              (fun t => E t i) n f a
          else 0) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Rseq B n b x by
        apply Finset.sum_congr rfl
        intro b _hb
        rw [roleCoefficientModel_tensorCoeff]]
  calc
    (∑ b : NonemptyTensorPowerType (Fin (M + 1)) n,
        (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          if tensorRoleBasisIndex decode i n a = b then
            CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
              (fun t => E t i) n f a
          else 0) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Rseq B n b x) =
      ∑ b : NonemptyTensorPowerType (Fin (M + 1)) n,
        ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          (if tensorRoleBasisIndex decode i n a = b then
            CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
              (fun t => E t i) n f a
          else 0) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Rseq B n b x := by
        apply Finset.sum_congr rfl
        intro b _hb
        rw [Finset.sum_mul]
    _ = ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (M + 1)) n,
          (if tensorRoleBasisIndex decode i n a = b then
            CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
              (fun t => E t i) n f a
          else 0) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Rseq B n b x := by
        rw [Finset.sum_comm]
    _ = ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
            (fun t => E t i) n f a *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Rseq B n
            (tensorRoleBasisIndex decode i n a) x := by
        apply Finset.sum_congr rfl
        intro a _ha
        rw [Finset.sum_eq_single (tensorRoleBasisIndex decode i n a)]
        · simp
        · intro b _hb hne
          simp [Ne.symm hne]
        · intro hnot
          exact False.elim
            (hnot (Finset.mem_univ (tensorRoleBasisIndex decode i n a)))
    _ = ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff
            (fun t => E t i) n f a *
          FiniteOrthonormalEnsemble.tensorPrefixBasis
            (fun t => coordinateMarginal (Pseq t) i)
            (fun t => (E t i).ensemble) n a
              (tensorRoleProjection i n x) := by
        apply Finset.sum_congr rfl
        intro a _ha
        rw [hbasis a x]
    _ = f (tensorRoleProjection i n x) := by
        exact CompleteFiniteOrthonormalEnsemble.tensorPrefixReconstruct_apply
          (fun t => E t i) n f (tensorRoleProjection i n x)

end FiniteProbabilityMass

end

end Invariance.Mossel

