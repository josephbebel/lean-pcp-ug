import Invariance.Mossel.ARIT.RoleEvaluation
import Invariance.Mossel.ARIT.ProductIndependence
import Invariance.Mossel.TensorPrefix.Permutation

/-!
# Factorization over roles under the independent product law

In the proof of Theorem 6.6 of Mossel, "Gaussian bounds for noise correlation of functions", a
tensor power of independent role laws is identified, by transposing tensor positions and roles, with
the independent product of the role tensor-power laws. Under this identification the expectation of
a product of role functions factors exactly (`avg_tensorPrefixMass_piProduct_roleProduct`).
-/

namespace Invariance.Mossel


open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {I Omega : Type*}

/-- The equivalence between `n + 1` tensor positions of role tuples and role tuples of
`n + 1` tensor positions, `((I → Omega)^(n+1)) ≃ (I → Omega^(n+1))`. -/
def tensorRoleTransposeEquiv (I Omega : Type*) :
    (n : Nat) ->
      NonemptyTensorPowerType (I -> Omega) n ≃
        (I -> NonemptyTensorPowerType Omega n)
  | 0 => Equiv.refl (I -> Omega)
  | n + 1 =>
      {
        toFun := fun x i => (x.1 i, tensorRoleTransposeEquiv I Omega n x.2 i)
        invFun := fun y =>
          (fun i => (y i).1,
            (tensorRoleTransposeEquiv I Omega n).symm (fun i => (y i).2))
        left_inv := by
          intro x
          apply Prod.ext
          · rfl
          · exact (tensorRoleTransposeEquiv I Omega n).symm_apply_apply x.2
        right_inv := by
          intro y
          funext i
          apply Prod.ext
          · rfl
          · exact congrFun
              ((tensorRoleTransposeEquiv I Omega n).apply_symm_apply
                (fun i => (y i).2)) i
      }

theorem tensorRoleTransposeEquiv_apply
    (i : I) :
    forall (n : Nat) (x : NonemptyTensorPowerType (I -> Omega) n),
      tensorRoleTransposeEquiv I Omega n x i = tensorRoleProjection i n x
  | 0, _x => rfl
  | n + 1, x => by
      change
        (x.1 i, tensorRoleTransposeEquiv I Omega n x.2 i) =
          (x.1 i, tensorRoleProjection i n x.2)
      rw [tensorRoleTransposeEquiv_apply i n x.2]

theorem nonemptyTensorPowerFinEquiv_tensorRoleProjection
    (i : I) :
    forall (n : Nat) (x : NonemptyTensorPowerType (I -> Omega) n)
      (t : Fin (n + 1)),
      nonemptyTensorPowerFinEquiv Omega n (tensorRoleProjection i n x) t =
        nonemptyTensorPowerFinEquiv (I -> Omega) n x t i
  | 0, x, t => by
      exact Fin.cases rfl (fun u => Fin.elim0 u) t
  | n + 1, x, t => by
      refine Fin.cases ?_ (fun u => ?_) t
      · rfl
      · exact nonemptyTensorPowerFinEquiv_tensorRoleProjection i n x.2 u

theorem tensorPrefixMass_piProduct_weight_transpose
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (Pseq : Nat -> I -> FiniteProbabilityMass Omega)
    (n : Nat) (x : NonemptyTensorPowerType (I -> Omega) n) :
    (tensorPrefixMass (fun t => piProductMass (Pseq t)) n).weight x =
      (piProductMass
        (fun i : I => tensorPrefixMass (fun t => Pseq t i) n)).weight
          (tensorRoleTransposeEquiv I Omega n x) := by
  rw [tensorPrefixMass_weight_eq_finprod]
  unfold piProductMass
  simp only
  calc
    (∏ t : Fin (n + 1),
        ∏ i : I,
          (Pseq t i).weight
            (nonemptyTensorPowerFinEquiv (I -> Omega) n x t i)) =
      ∏ i : I,
        ∏ t : Fin (n + 1),
          (Pseq t i).weight
            (nonemptyTensorPowerFinEquiv (I -> Omega) n x t i) := by
          rw [Finset.prod_comm]
    _ = ∏ i : I,
        (tensorPrefixMass (fun t => Pseq t i) n).weight
          (tensorRoleTransposeEquiv I Omega n x i) := by
          apply Finset.prod_congr rfl
          intro i _hi
          rw [tensorPrefixMass_weight_eq_finprod]
          apply Finset.prod_congr rfl
          intro t _ht
          rw [tensorRoleTransposeEquiv_apply]
          rw [nonemptyTensorPowerFinEquiv_tensorRoleProjection]

/--
Tensoring independent role laws and then transposing positions with roles
turns the joint expectation into the product of the role tensor expectations.
-/
theorem avg_tensorPrefixMass_piProduct_roleProduct
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (Pseq : Nat -> I -> FiniteProbabilityMass Omega)
    (n : Nat) (f : I -> NonemptyTensorPowerType Omega n -> Real) :
    (tensorPrefixMass (fun t => piProductMass (Pseq t)) n).avg
        (fun x => ∏ i : I, f i (tensorRoleProjection i n x)) =
      ∏ i : I, (tensorPrefixMass (fun t => Pseq t i) n).avg (f i) := by
  let e := tensorRoleTransposeEquiv I Omega n
  let roleMass : I -> FiniteProbabilityMass (NonemptyTensorPowerType Omega n) :=
    fun i => tensorPrefixMass (fun t => Pseq t i) n
  calc
    (tensorPrefixMass (fun t => piProductMass (Pseq t)) n).avg
        (fun x => ∏ i : I, f i (tensorRoleProjection i n x)) =
      (reindexEquiv e
        (tensorPrefixMass (fun t => piProductMass (Pseq t)) n)).avg
          (indexedPointwiseProduct (fun i y => f i (y i))) := by
            rw [reindexEquiv_avg]
            apply congrArg
              (FiniteProbabilityMass.avg
                (tensorPrefixMass (fun t => piProductMass (Pseq t)) n))
            funext x
            simp [indexedPointwiseProduct, e, tensorRoleTransposeEquiv_apply]
    _ = (piProductMass roleMass).avg
          (indexedPointwiseProduct (fun i y => f i (y i))) := by
            unfold Probability.FiniteProbabilityMass.avg reindexEquiv
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            rw [tensorPrefixMass_piProduct_weight_transpose
              Pseq n (e.symm y)]
            simp [e, roleMass]
    _ = ∏ i : I, (roleMass i).avg (f i) :=
      avg_indexedPointwiseProduct_piProductMass roleMass f
    _ = ∏ i : I,
        (tensorPrefixMass (fun t => Pseq t i) n).avg (f i) := by
          rfl

/--
The product-target `truncProd` expectation of the role coefficient
model is exactly the product of the clamped marginal role expectations.
-/
theorem avg_truncProd_roleCoefficientModel_target
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) :
    let targetMass : Nat -> FiniteProbabilityMass (I -> Omega) := fun t =>
      piProductMass (fun i : I => coordinateMarginal (Pseq t) i)
    let targetEnsemble : forall t : Nat,
        FiniteOrthonormalEnsemble (targetMass t) M := fun t =>
      piProductRoleEnsemble (fun i : I => coordinateMarginal (Pseq t) i)
        (fun i => (E t i).ensemble) decode hzero
    (tensorPrefixMass targetMass n).avg
        (fun x => truncProd
          ((VectorMultilinearCoefficientModel.roleCoefficientModel
            E role f decode).tensorPrefixEval targetMass targetEnsemble x)) =
      ∏ i : I,
        (tensorPrefixMass (fun t => coordinateMarginal (Pseq t) i) n).avg
          (fun y => clamp01 (f i y)) := by
  dsimp only
  rw [VectorMultilinearCoefficientModel.tensorPrefixEval_roleCoefficientModel_target
    Pseq E role f decode hzero]
  unfold truncProd
  calc
    (tensorPrefixMass
        (fun t => piProductMass
          (fun i : I => coordinateMarginal (Pseq t) i)) n).avg
        (fun x => ∏ j : Fin k,
          clamp01 (f (role j) (tensorRoleProjection (role j) n x))) =
      (tensorPrefixMass
        (fun t => piProductMass
          (fun i : I => coordinateMarginal (Pseq t) i)) n).avg
        (fun x => ∏ i : I,
          clamp01 (f i (tensorRoleProjection i n x))) := by
            apply congrArg
              (FiniteProbabilityMass.avg
                (tensorPrefixMass
                  (fun t => piProductMass
                    (fun i : I => coordinateMarginal (Pseq t) i)) n))
            funext x
            exact role.prod_comp
              (fun i => clamp01 (f i (tensorRoleProjection i n x)))
    _ = ∏ i : I,
        (tensorPrefixMass (fun t => coordinateMarginal (Pseq t) i) n).avg
          (fun y => clamp01 (f i y)) := by
            exact avg_tensorPrefixMass_piProduct_roleProduct
              (fun t i => coordinateMarginal (Pseq t) i) n
              (fun i y => clamp01 (f i y))

/--
The source `truncProd` expectation of the role coefficient model is
the product of the clamped source role functions.
-/
theorem avg_truncProd_roleCoefficientModel_source
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) :
    let sourceEnsemble : forall t : Nat,
        FiniteOrthonormalEnsemble (Pseq t) M := fun t =>
      pairwiseIndependentRoleEnsemble (Pseq t)
        (fun i => (E t i).ensemble) (hpair t) decode hzero
    (tensorPrefixMass Pseq n).avg
        (fun x => truncProd
          ((VectorMultilinearCoefficientModel.roleCoefficientModel
            E role f decode).tensorPrefixEval Pseq sourceEnsemble x)) =
      (tensorPrefixMass Pseq n).avg
        (fun x => ∏ i : I,
          clamp01 (f i (tensorRoleProjection i n x))) := by
  dsimp only
  rw [VectorMultilinearCoefficientModel.tensorPrefixEval_roleCoefficientModel_source
    Pseq E hpair role f decode hzero]
  unfold truncProd
  apply congrArg (FiniteProbabilityMass.avg (tensorPrefixMass Pseq n))
  funext x
  exact role.prod_comp
    (fun i => clamp01 (f i (tensorRoleProjection i n x)))


end FiniteProbabilityMass

end

end Invariance.Mossel
