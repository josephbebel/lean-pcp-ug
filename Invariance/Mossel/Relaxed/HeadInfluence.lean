import Invariance.Mossel.Relaxed.HeadCoefficients
import Invariance.Mossel.Averaging.FiberInfluence
import Invariance.Mossel.Relaxed.PairAveraging

/-!
# Head-coordinate fiber influence and coefficient influence

The averaging step in the proof of the relaxed Majority Is Stablest bound (Mossel's
Proposition 1.15) is stated with the fiber influence of a coordinate: the average over the other
coordinates of the variance along that coordinate. The coordinate-selection step supplies the
coefficient influence of the orthonormal expansion. This file proves the head-coordinate
Parseval identity showing that the two agree.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
For a complete tensor-prefix expansion, the coordinate-active part at the head
coordinate evaluates to the difference between the original function and its
head-coordinate conditional average.
-/
theorem tensorPrefixEval_coordinateActivePart_zero_eq_sub_headAverage
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (x : NonemptyTensorPowerType Ω (n + 1)) :
    (((prefixCoefficientModel Eseq (n + 1) f).coordinateActivePart 0).tensorPrefixEval
        Pseq (sequenceEnsemble Eseq) x)
      =
    f x - tensorPrefixHeadAverage (Pseq 0) f x := by
  let Q := prefixCoefficientModel Eseq (n + 1) f
  have hdecomp :=
    congrFun
      (Q.tensorPrefixEval_eq_coordinateInactive_add_active
        Pseq (sequenceEnsemble Eseq) 0) x
  have hQeval :
      Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq) x = f x := by
    exact congrFun (tensorPrefixEval_prefixCoefficientModel Eseq (n + 1) f) x
  have hinactive :
      (Q.coordinateInactivePart 0).tensorPrefixEval Pseq (sequenceEnsemble Eseq) x =
        tensorPrefixHeadAverage (Pseq 0) f x := by
    rw [← prefixCoefficientModel_tensorPrefixHeadAverage Eseq f]
    exact congrFun
      (tensorPrefixEval_prefixCoefficientModel Eseq (n + 1)
        (tensorPrefixHeadAverage (Pseq 0) f)) x
  rw [hQeval, hinactive] at hdecomp
  linarith

/--
The head-coordinate fiber influence equals the coefficient influence of the complete
tensor-prefix model at coordinate `0`.
-/
theorem coordinateInfluence_head_eq_prefixCoefficientModel_influence
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    coordinateInfluence
        (tensorPrefixMass (fun i : ℕ => Pseq (i + 1)) n)
        (Pseq 0)
        (fun z : NonemptyTensorPowerType Ω n × Ω => f (z.2, z.1))
      =
    (prefixCoefficientModel Eseq (n + 1) f).influence 0 := by
  let Ptail : FiniteProbabilityMass (NonemptyTensorPowerType Ω n) :=
    tensorPrefixMass (fun i : ℕ => Pseq (i + 1)) n
  let Phead : FiniteProbabilityMass Ω := Pseq 0
  let F : NonemptyTensorPowerType Ω n × Ω → ℝ :=
    fun z => f (z.2, z.1)
  let Q := prefixCoefficientModel Eseq (n + 1) f
  have hfiber :=
    (secondMoment_sub_fiberAverageReplacement_eq_coordinateInfluence
      Ptail Phead F).symm
  have hprod :
      (productMass Ptail Phead).secondMoment
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            F z - fiberAverageReplacement Phead F z)
        =
      (tensorPrefixMass Pseq (n + 1)).secondMoment
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            f x - tensorPrefixHeadAverage (Pseq 0) f x) := by
    unfold Probability.FiniteProbabilityMass.secondMoment
    rw [productMass_swap_avg Phead Ptail]
    rw [← prod_avg_eq_productMass_avg Phead Ptail]
    rfl
  have hactive_fun :
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          f x - tensorPrefixHeadAverage (Pseq 0) f x)
        =
      (Q.coordinateActivePart 0).tensorPrefixEval Pseq (sequenceEnsemble Eseq) := by
    funext x
    exact
      (tensorPrefixEval_coordinateActivePart_zero_eq_sub_headAverage
        Eseq f x).symm
  calc
    coordinateInfluence Ptail Phead F
        =
      (productMass Ptail Phead).secondMoment
        (fun z : NonemptyTensorPowerType Ω n × Ω =>
          F z - fiberAverageReplacement Phead F z) := hfiber
    _ =
      (tensorPrefixMass Pseq (n + 1)).secondMoment
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          f x - tensorPrefixHeadAverage (Pseq 0) f x) := hprod
    _ =
      (tensorPrefixMass Pseq (n + 1)).secondMoment
        ((Q.coordinateActivePart 0).tensorPrefixEval Pseq (sequenceEnsemble Eseq)) := by
        rw [hactive_fun]
    _ = Q.influence 0 := by
        exact
          Q.secondMoment_tensorPrefixEval_coordinateActivePart_eq_influence
            Pseq (sequenceEnsemble Eseq) 0

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
