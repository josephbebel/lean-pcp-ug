import Invariance.Mossel.ARIT.RelationLaw
import Invariance.Mossel.ARIT.StabilityAssembly

/-!
# Relation-density normalization

This file converts a stability lower bound under the conditional relation law into a lower bound for
the ambient guarded expectation of Theorem 6.6 of Mossel, "Gaussian bounds for noise correlation of
functions", with the exact power of the relation density.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

namespace FiniteProbabilityMass

variable {I Omega : Type*}

/--
If the role-product expectation under `n + 1` copies of the conditional relation law is within
`error` of the product of the role marginal expectations, then the ambient expectation of the
role product guarded by `R` in every copy is at least `density(R)^(n+1)` times
`(∏ᵢ E[f i] - error)`.
-/
theorem relationAmbientGuardedRoleProduct_lowerBound
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R]
    [Nonempty (RelationPoint R)]
    (n : Nat) (f : I -> NonemptyTensorPowerType Omega n -> Real)
    (error : Real)
    (hstab :
      |(tensorPowerMass (relationLaw R) n).avg
          (fun x => ∏ i : I, f i (tensorRoleProjection i n x)) -
        ∏ i : I,
          (tensorPowerMass (coordinateMarginal (relationLaw R) i) n).avg
            (f i)|
        <= error) :
    relationDensity R ^ (n + 1) *
        ((∏ i : I,
          (tensorPowerMass (coordinateMarginal (relationLaw R) i) n).avg
            (f i)) - error)
      <=
    (tensorPowerMass (relationAmbientUniformMass R) n).avg
      (fun x =>
        if tensorAll (fun y => decide (R y)) n x then
          ∏ i : I, f i (tensorRoleProjection i n x)
        else 0) := by
  have hlower :
      (∏ i : I,
        (tensorPowerMass (coordinateMarginal (relationLaw R) i) n).avg
          (f i)) - error <=
        (tensorPowerMass (relationLaw R) n).avg
          (fun x => ∏ i : I, f i (tensorRoleProjection i n x)) := by
    have hright := (abs_sub_le_iff.mp hstab).2
    linarith
  have hdensity : 0 <= relationDensity R ^ (n + 1) := by
    apply pow_nonneg
    unfold relationDensity
    positivity
  calc
    relationDensity R ^ (n + 1) *
          ((∏ i : I,
            (tensorPowerMass (coordinateMarginal (relationLaw R) i) n).avg
              (f i)) - error)
        <=
      relationDensity R ^ (n + 1) *
        (tensorPowerMass (relationLaw R) n).avg
          (fun x => ∏ i : I, f i (tensorRoleProjection i n x)) :=
            mul_le_mul_of_nonneg_left hlower hdensity
    _ =
      (tensorPowerMass (relationAmbientUniformMass R) n).avg
        (fun x =>
          if tensorAll (fun y => decide (R y)) n x then
            ∏ i : I, f i (tensorRoleProjection i n x)
          else 0) := by
            symm
            exact relationTensorEvent_avg_eq_density_pow_mul_relationTensor_avg
              R n (fun x => ∏ i : I, f i (tensorRoleProjection i n x))

end FiniteProbabilityMass

end

end Invariance.Mossel
