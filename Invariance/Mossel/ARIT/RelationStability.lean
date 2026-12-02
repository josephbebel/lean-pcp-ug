import Invariance.Mossel.ARIT.RelationNormalization

/-!
# Quantitative relation stability in the ambient space

This file applies the quantitative role-function stability theorem to the law of a pairwise-smooth
relation and converts its conclusion into a lower bound for the ambient guarded expectation (Theorem
6.6 of Mossel, "Gaussian bounds for noise correlation of functions").
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {I Omega : Type*}

/--
Finite quantitative form of Mossel's Theorem 6.6 in the ambient space, for `[0,1]`-valued role
functions of a pairwise-smooth relation `R` whose source and product-of-marginals laws have
nonzero atoms of mass at least `alpha > 0`. There is `K0` such that for every `K ≥ K0` there are
`c, C > 0` with the following property: for `0 < gamma < 1`, `0 < tau < 1/2` and
`d = smoothedTruncationPowerDegree c K tau`, if the summed `d`-low-degree influences are at most
`tau`, the summed low-degree variance is at most `1` and the summed high-degree variance is at
most `exp(-gamma d)^2`, then the ambient expectation of `∏ᵢ fᵢ` guarded by `R` in each of the
`n + 2` copies is at least `density(R)^(n+2) (∏ᵢ E[fᵢ] - C tau^(c gamma / K))`.
-/
theorem aritRelationStability_roleFunctions_exists_constants
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (R : (I -> Omega) -> Prop) [DecidablePred R]
    [Nonempty (RelationPoint R)]
    (hR : relationPairwiseSmooth R)
    {m M n k : Nat}
    (E : forall i : I,
      CompleteFiniteOrthonormalEnsemble
        (coordinateMarginal (relationLaw R) i) m)
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega (n + 1) -> Real)
    (hf : forall i y, 0 <= f i y ∧ f i y <= 1)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none)
    {alpha : Real}
    (hatomSource :
      Invariance.MOO.nonzeroAtomMassAtLeast
        (relationLaw R) alpha)
    (hatomTarget :
      Invariance.MOO.nonzeroAtomMassAtLeast
        (piProductMass
          (fun i : I => coordinateMarginal (relationLaw R) i)) alpha)
    (halpha : 0 < alpha) :
    ∃ K0 : Real, forall K : Real, K0 <= K ->
      ∃ c C : Real,
        0 < c ∧ 0 < C ∧
          forall gamma tau : Real,
            0 < gamma ->
            gamma < 1 ->
            0 < tau ->
            tau < 1 / 2 ->
            let d := smoothedTruncationPowerDegree c K tau
            (forall t : Fin ((n + 1) + 1),
              (∑ j : Fin k,
                (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                  (fun _ => E (role j)) (n + 1)
                  (f (role j))).lowDegreeInfluence d t) <= tau) ->
            (∑ j : Fin k,
              (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                (fun _ => E (role j)) (n + 1)
                (f (role j))).lowDegreeVariance d) <= 1 ->
            (∑ j : Fin k,
              (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                (fun _ => E (role j)) (n + 1)
                (f (role j))).highDegreeVariance d) <=
                (Real.exp (-gamma * d)) ^ (2 : Nat) ->
            relationDensity R ^ ((n + 1) + 1) *
                ((∏ i : I,
                  (tensorPowerMass
                    (coordinateMarginal (relationLaw R) i) (n + 1)).avg
                    (f i)) -
                  C * tau ^ (c * gamma / K))
              <=
            (tensorPowerMass (relationAmbientUniformMass R) (n + 1)).avg
              (fun x =>
                if tensorAll (fun y => decide (R y)) (n + 1) x then
                  ∏ i : I, f i (tensorRoleProjection i (n + 1) x)
                else 0) := by
  dsimp only
  let Pseq : Nat -> FiniteProbabilityMass (I -> Omega) :=
    fun _ => relationLaw R
  let Eseq : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m :=
    fun _ i => E i
  have hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j) :=
    fun _ i j hij => hR i j hij
  rcases aritStability_roleFunctions_exists_constants
      Pseq Eseq hpair role f hf decode hzero
      (fun _ => hatomSource) (fun _ => hatomTarget) halpha with
    ⟨K0, hK0⟩
  refine ⟨K0, ?_⟩
  intro K hK
  rcases hK0 K hK with ⟨c, C, hc, hC, H⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro gamma tau hgamma0 hgamma1 htau0 htauhalf hsmall hvar htail
  have hconditional := H gamma tau hgamma0 hgamma1 htau0 htauhalf
    hsmall hvar htail
  apply FiniteProbabilityMass.relationAmbientGuardedRoleProduct_lowerBound
    R (n + 1) f (C * tau ^ (c * gamma / K))
  simpa [Pseq, tensorPowerMass] using hconditional

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
