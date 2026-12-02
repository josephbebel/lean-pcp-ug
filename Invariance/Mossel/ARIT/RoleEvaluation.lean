import Invariance.Mossel.ARIT.CoefficientEmbedding
import Invariance.Mossel.SmoothedTruncation.TailBudget

/-!
# Evaluation of the role-block coefficient model

In the proof of Theorem 6.6 of Mossel, "Gaussian bounds for noise correlation of functions"
(products of low-influence functions over pairwise-independent spaces), the role-block coefficient
model of a role function `f` evaluates to `f` of the role-`i` projection both under the
pairwise-independent source ensemble (`tensorPrefixEval_roleCoefficientModel_source`) and under
the ensemble of the independent product of the marginals
(`tensorPrefixEval_roleCoefficientModel_target`). The vector versions, for one role function per
role, are in the namespace `VectorMultilinearCoefficientModel`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {I Omega : Type*}

/-- Under the pairwise-independent source ensemble, the role-`i` coefficient model of `f` evaluates
at `x` to `f` of the role-`i` projection of `x`. -/
theorem tensorPrefixEval_roleCoefficientModel_source
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (n : Nat)
    (f : NonemptyTensorPowerType Omega n -> Real) (i : I)
    (x : NonemptyTensorPowerType (I -> Omega) n) :
    (roleCoefficientModel E n f decode i).tensorPrefixEval Pseq
        (fun t => pairwiseIndependentRoleEnsemble (Pseq t)
          (fun j => (E t j).ensemble) (hpair t) decode hzero) x =
      f (tensorRoleProjection i n x) := by
  apply tensorPrefixEval_roleCoefficientModel_of_basis E
  intro a y
  exact tensorPrefixBasis_pairwiseIndependentRoleEnsemble
    Pseq E hpair decode hzero i n a y

/-- Under the ensemble of the independent product of the coordinate marginals, the role-`i`
coefficient model of `f` evaluates at `x` to `f` of the role-`i` projection of `x`. -/
theorem tensorPrefixEval_roleCoefficientModel_target
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) (n : Nat)
    (f : NonemptyTensorPowerType Omega n -> Real) (i : I)
    (x : NonemptyTensorPowerType (I -> Omega) n) :
    let targetMass : Nat -> FiniteProbabilityMass (I -> Omega) := fun t =>
      piProductMass (fun j : I => coordinateMarginal (Pseq t) j)
    (roleCoefficientModel E n f decode i).tensorPrefixEval targetMass
        (fun t => piProductRoleEnsemble
          (fun j : I => coordinateMarginal (Pseq t) j)
          (fun j => (E t j).ensemble) decode hzero) x =
      f (tensorRoleProjection i n x) := by
  dsimp only
  apply tensorPrefixEval_roleCoefficientModel_of_basis E
  intro a y
  exact tensorPrefixBasis_piProductRoleEnsemble
    Pseq E decode hzero i n a y

end FiniteProbabilityMass

namespace VectorMultilinearCoefficientModel

variable {I Omega : Type*}

/-- The vector coefficient model whose `j`-th coordinate is the role-block coefficient model of the
role function `f (role j)` in role `role j`. -/
def roleCoefficientModel
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    {Pseq : Nat -> FiniteProbabilityMass (I -> Omega)}
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble
        (FiniteProbabilityMass.coordinateMarginal (Pseq t) i) m)
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m)) :
    VectorMultilinearCoefficientModel (n + 1) M k where
  coord j :=
    FiniteProbabilityMass.roleCoefficientModel E n (f (role j)) decode (role j)

theorem tensorPrefixEval_roleCoefficientModel_source
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble
        (FiniteProbabilityMass.coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      FiniteProbabilityMass.pairwiseIndependent
        (FiniteProbabilityMass.coordinatePairMass (Pseq t) i j))
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) :
    (roleCoefficientModel E role f decode).tensorPrefixEval Pseq
        (fun t => FiniteProbabilityMass.pairwiseIndependentRoleEnsemble
          (Pseq t) (fun i => (E t i).ensemble) (hpair t) decode hzero) =
      fun x j => f (role j)
        (FiniteProbabilityMass.tensorRoleProjection (role j) n x) := by
  funext x j
  exact FiniteProbabilityMass.tensorPrefixEval_roleCoefficientModel_source
    Pseq E hpair decode hzero n (f (role j)) (role j) x

theorem tensorPrefixEval_roleCoefficientModel_target
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble
        (FiniteProbabilityMass.coordinateMarginal (Pseq t) i) m)
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) :
    let targetMass : Nat -> FiniteProbabilityMass (I -> Omega) := fun t =>
      FiniteProbabilityMass.piProductMass
        (fun i : I => FiniteProbabilityMass.coordinateMarginal (Pseq t) i)
    (roleCoefficientModel E role f decode).tensorPrefixEval targetMass
        (fun t => FiniteProbabilityMass.piProductRoleEnsemble
          (fun i : I => FiniteProbabilityMass.coordinateMarginal (Pseq t) i)
          (fun i => (E t i).ensemble) decode hzero) =
      fun x j => f (role j)
        (FiniteProbabilityMass.tensorRoleProjection (role j) n x) := by
  dsimp only
  funext x j
  exact FiniteProbabilityMass.tensorPrefixEval_roleCoefficientModel_target
    Pseq E decode hzero n (f (role j)) (role j) x

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
