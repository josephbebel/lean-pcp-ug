import Invariance.Mossel.ARIT.ProductTargetFactorization
import Invariance.Mossel.SmoothedTheorem.Final

/-!
# Role-product stability for pairwise-independent laws

This file rewrites the ordered-hybrid product bound for the role coefficient model, which is stated
through coefficient evaluation and the independent product law, as the role-product stability
inequality of Theorem 6.6 of Mossel, "Gaussian bounds for noise correlation of functions":
`|E[∏ᵢ fᵢ] - ∏ᵢ E[fᵢ]| ≤ C tau^(c gamma / K)` for low-influence role functions.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {I Omega : Type*}

/--
The ordered-hybrid `truncProd` bound (`OrderedHybridProductSmoothedEndpoint`) for the role
coefficient model implies the role-product inequality for the clamped role functions
`clamp01 ∘ fᵢ`.
-/
theorem roleFunctionProductSmoothedEndpoint_of_orderedHybrid
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega (n + 1) -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none)
    (K c C : Real)
    (H :
      let Q : VectorMultilinearCoefficientModel ((n + 1) + 1) M k :=
        roleCoefficientModel E role f decode
      let targetMass : Nat -> FiniteProbabilityMass (I -> Omega) := fun t =>
        piProductMass (fun i : I => coordinateMarginal (Pseq t) i)
      let sourceEnsemble : forall t : Nat,
          FiniteOrthonormalEnsemble (Pseq t) M := fun t =>
        pairwiseIndependentRoleEnsemble (Pseq t)
          (fun i => (E t i).ensemble) (hpair t) decode hzero
      let targetEnsemble : forall t : Nat,
          FiniteOrthonormalEnsemble (targetMass t) M := fun t =>
        piProductRoleEnsemble (fun i : I => coordinateMarginal (Pseq t) i)
          (fun i => (E t i).ensemble) decode hzero
      OrderedHybridProductSmoothedEndpoint
        Q Pseq targetMass sourceEnsemble targetEnsemble K c C) :
    let Q : VectorMultilinearCoefficientModel ((n + 1) + 1) M k :=
      roleCoefficientModel E role f decode
    0 < c ∧ 0 < C ∧
      forall gamma tau : Real,
        0 < gamma ->
        gamma < 1 ->
        0 < tau ->
        tau < 1 / 2 ->
        let d := smoothedTruncationPowerDegree c K tau
        (forall t : Fin ((n + 1) + 1), Q.lowDegreeInfluence d t <= tau) ->
        Q.lowDegreeVariance d <= 1 ->
        Q.highDegreeVariance d <=
          (Real.exp (-gamma * d)) ^ (2 : Nat) ->
        |(tensorPrefixMass Pseq (n + 1)).avg
            (fun x => ∏ i : I,
              clamp01 (f i (tensorRoleProjection i (n + 1) x))) -
          ∏ i : I,
            (tensorPrefixMass
              (fun t => coordinateMarginal (Pseq t) i) (n + 1)).avg
              (fun y => clamp01 (f i y))|
          <= C * tau ^ (c * gamma / K) := by
  dsimp only at H ⊢
  rcases H with ⟨hc, hC, H⟩
  refine ⟨hc, hC, ?_⟩
  intro gamma tau hgamma0 hgamma1 htau0 htauhalf hsmall hvar htail
  have hend := H gamma tau hgamma0 hgamma1 htau0 htauhalf
    hsmall hvar htail
  rw [FiniteProbabilityMass.avg_truncProd_roleCoefficientModel_source
    Pseq E hpair role f decode hzero] at hend
  rw [FiniteProbabilityMass.avg_truncProd_roleCoefficientModel_target
    Pseq E role f decode hzero] at hend
  exact hend

/--
The role-product inequality of Mossel's Theorem 6.6 for `[0,1]`-valued role functions: given the
ordered-hybrid bound, for `0 < gamma < 1`, `0 < tau < 1/2` and
`d = smoothedTruncationPowerDegree c K tau`, if the `d`-low-degree influences are at most `tau`,
the low-degree variance is at most `1` and the high-degree variance is at most `exp(-gamma d)^2`,
then `|E[∏ᵢ fᵢ] - ∏ᵢ E[fᵢ]| ≤ C tau^(c gamma / K)`. Since each `fᵢ` takes values in `[0,1]`, the
clamping in `roleFunctionProductSmoothedEndpoint_of_orderedHybrid` disappears.
-/
theorem roleFunctionProductSmoothedEndpoint_of_orderedHybrid_of_mem_Icc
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
    (K c C : Real)
    (H :
      let Q : VectorMultilinearCoefficientModel ((n + 1) + 1) M k :=
        roleCoefficientModel E role f decode
      let targetMass : Nat -> FiniteProbabilityMass (I -> Omega) := fun t =>
        piProductMass (fun i : I => coordinateMarginal (Pseq t) i)
      let sourceEnsemble : forall t : Nat,
          FiniteOrthonormalEnsemble (Pseq t) M := fun t =>
        pairwiseIndependentRoleEnsemble (Pseq t)
          (fun i => (E t i).ensemble) (hpair t) decode hzero
      let targetEnsemble : forall t : Nat,
          FiniteOrthonormalEnsemble (targetMass t) M := fun t =>
        piProductRoleEnsemble (fun i : I => coordinateMarginal (Pseq t) i)
          (fun i => (E t i).ensemble) decode hzero
      OrderedHybridProductSmoothedEndpoint
        Q Pseq targetMass sourceEnsemble targetEnsemble K c C) :
    let Q : VectorMultilinearCoefficientModel ((n + 1) + 1) M k :=
      roleCoefficientModel E role f decode
    0 < c ∧ 0 < C ∧
      forall gamma tau : Real,
        0 < gamma ->
        gamma < 1 ->
        0 < tau ->
        tau < 1 / 2 ->
        let d := smoothedTruncationPowerDegree c K tau
        (forall t : Fin ((n + 1) + 1), Q.lowDegreeInfluence d t <= tau) ->
        Q.lowDegreeVariance d <= 1 ->
        Q.highDegreeVariance d <=
          (Real.exp (-gamma * d)) ^ (2 : Nat) ->
        |(tensorPrefixMass Pseq (n + 1)).avg
            (fun x => ∏ i : I, f i (tensorRoleProjection i (n + 1) x)) -
          ∏ i : I,
            (tensorPrefixMass
              (fun t => coordinateMarginal (Pseq t) i) (n + 1)).avg (f i)|
          <= C * tau ^ (c * gamma / K) := by
  have Hclamped :=
    roleFunctionProductSmoothedEndpoint_of_orderedHybrid
      Pseq E hpair role f decode hzero K c C H
  dsimp only at Hclamped ⊢
  rcases Hclamped with ⟨hc, hC, Hclamped⟩
  refine ⟨hc, hC, ?_⟩
  intro gamma tau hgamma0 hgamma1 htau0 htauhalf hsmall hvar htail
  have hend := Hclamped gamma tau hgamma0 hgamma1 htau0 htauhalf
    hsmall hvar htail
  have hclamp : forall i y, clamp01 (f i y) = f i y :=
    fun i y => clamp01_of_mem_Icc (hf i y).1 (hf i y).2
  simp_rw [hclamp] at hend
  exact hend

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
