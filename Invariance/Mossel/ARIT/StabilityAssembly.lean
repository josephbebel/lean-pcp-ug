import Invariance.Mossel.ARIT.SmoothedAssembly
import Invariance.Mossel.ARIT.StabilityEndpoint
import Invariance.Mossel.ARIT.CoefficientVariance

/-!
# Role-product stability with low-degree hypotheses

This file proves a finite quantitative form of the role-product stability inequality of
Theorem 6.6 of Mossel, "Gaussian bounds for noise correlation of functions", for `[0,1]`-valued
role functions over a pairwise-independent law (`aritStability_roleFunctions_exists_constants`). It
combines the smoothed invariance theorem for the pairwise-independent role law
(`Invariance.Mossel.ARIT.SmoothedAssembly`), the product bound for `[0,1]`-valued functions
(`Invariance.Mossel.ARIT.StabilityEndpoint`), and the identification of the influences and
variances of the role-block coefficient model with those of the role functions
(`Invariance.Mossel.ARIT.CoefficientVariance`).
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {I Omega : Type*}

/--
Finite quantitative role-product stability (Theorem 6.6 of Mossel) for `[0,1]`-valued role
functions. Suppose the pairwise-independent laws `Pseq t` and the products of their marginals have
all nonzero atoms of mass at least `α > 0`. Then there is `K0` such that for every `K ≥ K0` there
are `c, C > 0` with the following property: for `0 < γ < 1` and `0 < τ < 1/2`, with
`d = smoothedTruncationPowerDegree c K τ`, if the role functions' summed degree-`≤ d` influences are
at most `τ` at every coordinate, their summed low-degree variance is at most `1`, and their summed
high-degree variance is at most `e^{-2γd}`, then
`|E[∏ᵢ fᵢ(xᵢ)] - ∏ᵢ E[fᵢ]| ≤ C τ^{cγ/K}`.
-/
theorem aritStability_roleFunctions_exists_constants
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega (n + 1) -> Real)
    (hf : forall i y, 0 <= f i y ∧ f i y <= 1)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none)
    {alpha : Real}
    (hatomSource : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast (Pseq t) alpha)
    (hatomTarget : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (piProductMass (fun i : I => coordinateMarginal (Pseq t) i)) alpha)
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
                  (fun s => E s (role j)) (n + 1)
                  (f (role j))).lowDegreeInfluence d t) <= tau) ->
            (∑ j : Fin k,
              (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                (fun s => E s (role j)) (n + 1)
                (f (role j))).lowDegreeVariance d) <= 1 ->
            (∑ j : Fin k,
              (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                (fun s => E s (role j)) (n + 1)
                (f (role j))).highDegreeVariance d) <=
                (Real.exp (-gamma * d)) ^ (2 : Nat) ->
            |(tensorPrefixMass Pseq (n + 1)).avg
                (fun x => ∏ i : I,
                  f i (tensorRoleProjection i (n + 1) x)) -
              ∏ i : I,
                (tensorPrefixMass
                  (fun t => coordinateMarginal (Pseq t) i) (n + 1)).avg
                  (f i)|
              <= C * tau ^ (c * gamma / K) := by
  rcases smoothedTheorem_roleFunctions_pairwiseIndependent_to_piProduct
      Pseq E hpair role f decode hzero hatomSource hatomTarget halpha with
    ⟨K0, hK0⟩
  refine ⟨K0, ?_⟩
  intro K hK
  rcases hK0 K hK with ⟨_hzeta, hproduct⟩
  rcases hproduct with ⟨c, C, H⟩
  refine ⟨c, C, ?_⟩
  have Hrole := roleFunctionProductSmoothedEndpoint_of_orderedHybrid_of_mem_Icc
    Pseq E hpair role f hf decode hzero K c C H
  dsimp only at Hrole
  rcases Hrole with ⟨hc, hC, Hrole⟩
  refine ⟨hc, hC, ?_⟩
  intro gamma tau hgamma0 hgamma1 htau0 htauhalf
  dsimp only
  intro hsmall hvar htail
  apply Hrole gamma tau hgamma0 hgamma1 htau0 htauhalf
  · intro t
    rw [roleCoefficientModel_lowDegreeInfluence E role f decode hzero]
    exact hsmall t
  · rw [roleCoefficientModel_lowDegreeVariance E role f decode hzero]
    exact hvar
  · rw [roleCoefficientModel_highDegreeVariance E role f decode hzero]
    exact htail

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
