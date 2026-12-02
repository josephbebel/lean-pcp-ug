import Invariance.Mossel.MIST.Bonami.Final

/-!
# Complement-pair coefficient bookkeeping for MIST

For the lower bound in the Majority is Stablest theorem (MIST, Theorem 6.3 of Mossel, *Gaussian
bounds for noise correlation of functions*), the pair `(f, 1 - g)` converts a lower bound into an
upper bound of Borell type. At the coefficient level of the complete source ensemble,
complementing a scalar function only changes the constant coefficient, so all nonconstant
squared coefficients, variances, and low-degree influences are unchanged. The file then collects
the remaining hypotheses of the Bonami-smoothed two-function MIST statement into
`BonamiMISTPairInputs`.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m N : ℕ}

theorem avg_tensorPrefixBasis_of_ne_zeroIndex
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (a : NonemptyTensorPowerType (Fin (m + 1)) N)
    (ha : a ≠ FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N) :
    (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
        (fun x : NonemptyTensorPowerType Ω N =>
          FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
            (sequenceEnsemble Eseq) N a x)
      = 0 := by
  let z := FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N
  have horth :=
    FiniteOrthonormalEnsemble.avg_tensorPrefixBasis_mul_tensorPrefixBasis
      Pseq (sequenceEnsemble Eseq) N a z
  have hprod :
      (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
          (fun x : NonemptyTensorPowerType Ω N =>
            FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
                (sequenceEnsemble Eseq) N a x *
              FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
                (sequenceEnsemble Eseq) N z x)
        =
      (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
          (fun x : NonemptyTensorPowerType Ω N =>
            FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
              (sequenceEnsemble Eseq) N a x) := by
    refine congrArg (FiniteProbabilityMass.avg _) ?_
    funext x
    have hz :=
      FiniteOrthonormalEnsemble.tensorPrefixBasis_zeroIndex
        Pseq (sequenceEnsemble Eseq) N x
    simp [z, hz]
  have hif : (if a = z then (1 : ℝ) else 0) = 0 := by
    simp [z, ha]
  rw [hprod] at horth
  simpa [hif] using horth

theorem tensorPrefixCoeff_one_sub_of_ne_zeroIndex
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) N)
    (ha : a ≠ FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N) :
    tensorPrefixCoeff Eseq N (fun x : NonemptyTensorPowerType Ω N => 1 - f x) a
      =
    -tensorPrefixCoeff Eseq N f a := by
  let basis : NonemptyTensorPowerType Ω N → ℝ :=
    fun x =>
      FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
        (sequenceEnsemble Eseq) N a x
  have hbasis :
      (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg basis = 0 := by
    simpa [basis] using avg_tensorPrefixBasis_of_ne_zeroIndex Eseq a ha
  unfold tensorPrefixCoeff
  calc
    (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
        (fun x : NonemptyTensorPowerType Ω N => (1 - f x) * basis x)
        =
      (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
        (fun x : NonemptyTensorPowerType Ω N => basis x - f x * basis x) := by
        refine congrArg (FiniteProbabilityMass.avg _) ?_
        funext x
        ring
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg basis -
        (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
          (fun x : NonemptyTensorPowerType Ω N => f x * basis x) := by
        unfold Probability.FiniteProbabilityMass.avg
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _hx
        ring
    _ = -tensorPrefixCoeff Eseq N f a := by
        rw [hbasis]
        unfold tensorPrefixCoeff basis
        ring

theorem tensorPrefixCoeff_one_sub
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) N) :
    tensorPrefixCoeff Eseq N (fun x : NonemptyTensorPowerType Ω N => 1 - f x) a
      =
    (if a = FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N then 1 else 0) -
      tensorPrefixCoeff Eseq N f a := by
  by_cases ha : a = FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N
  · subst a
    have hbasis :
        ∀ x : NonemptyTensorPowerType Ω N,
          FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
              (sequenceEnsemble Eseq) N
              (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N) x
            = 1 :=
      FiniteOrthonormalEnsemble.tensorPrefixBasis_zeroIndex
        Pseq (sequenceEnsemble Eseq) N
    have hcoeff :
        tensorPrefixCoeff Eseq N f
            (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N)
          =
        (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg f := by
      unfold tensorPrefixCoeff
      refine congrArg (FiniteProbabilityMass.avg _) ?_
      funext x
      rw [hbasis x]
      ring
    unfold tensorPrefixCoeff
    calc
      (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
          (fun x : NonemptyTensorPowerType Ω N =>
            (1 - f x) *
              FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
                (sequenceEnsemble Eseq) N
                (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N) x)
          =
        (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
          (fun x : NonemptyTensorPowerType Ω N => 1 - f x) := by
          refine congrArg (FiniteProbabilityMass.avg _) ?_
          funext x
          rw [hbasis x]
          ring
      _ =
        1 - (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg f :=
          FiniteProbabilityMass.avg_one_sub
            (FiniteProbabilityMass.tensorPrefixMass Pseq N) f
      _ =
        (if FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N =
              FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N then 1 else 0) -
          tensorPrefixCoeff Eseq N f
            (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N) := by
          simp [hcoeff]
  · have hcoeff := tensorPrefixCoeff_one_sub_of_ne_zeroIndex Eseq f a ha
    rw [hcoeff]
    simp [ha]

theorem tensorPrefixEval_prefixCoefficientModel_one_sub
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ) :
    (prefixCoefficientModel Eseq N
        (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).tensorPrefixEval
        Rseq Fseq
      =
    fun x : NonemptyTensorPowerType Ω N =>
      1 - (prefixCoefficientModel Eseq N f).tensorPrefixEval Rseq Fseq x := by
  let z : NonemptyTensorPowerType (Fin (m + 1)) N :=
    FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N
  let oneCoeff : NonemptyTensorPowerType (Fin (m + 1)) N → ℝ :=
    fun a => if a = z then 1 else 0
  have hcoeff :
      (fun a : NonemptyTensorPowerType (Fin (m + 1)) N =>
          (prefixCoefficientModel Eseq N
            (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).tensorCoeff a)
        =
      fun a : NonemptyTensorPowerType (Fin (m + 1)) N =>
        oneCoeff a - (prefixCoefficientModel Eseq N f).tensorCoeff a := by
    funext a
    rw [prefixCoefficientModel_tensorCoeff, prefixCoefficientModel_tensorCoeff]
    simpa [oneCoeff, z] using tensorPrefixCoeff_one_sub Eseq f a
  funext x
  have hone :
      FiniteOrthonormalEnsemble.tensorPrefixLinearEval Rseq Fseq N oneCoeff x = 1 := by
    unfold FiniteOrthonormalEnsemble.tensorPrefixLinearEval oneCoeff z
    rw [Finset.sum_eq_single (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N)]
    · simp [FiniteOrthonormalEnsemble.tensorPrefixBasis_zeroIndex Rseq Fseq N x]
    · intro a _ha hane
      simp [hane]
    · intro hnot
      exact False.elim
        (hnot (Finset.mem_univ (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N)))
  unfold MultilinearCoefficientModel.tensorPrefixEval
  change
    FiniteOrthonormalEnsemble.tensorPrefixLinearEval Rseq Fseq N
        (fun a : NonemptyTensorPowerType (Fin (m + 1)) N =>
          (prefixCoefficientModel Eseq N
            (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).tensorCoeff a) x
      =
    1 -
      FiniteOrthonormalEnsemble.tensorPrefixLinearEval Rseq Fseq N
        (fun a : NonemptyTensorPowerType (Fin (m + 1)) N =>
          (prefixCoefficientModel Eseq N f).tensorCoeff a) x
  rw [hcoeff]
  calc
    FiniteOrthonormalEnsemble.tensorPrefixLinearEval Rseq Fseq N
        (fun a : NonemptyTensorPowerType (Fin (m + 1)) N =>
          oneCoeff a - (prefixCoefficientModel Eseq N f).tensorCoeff a) x
        =
      FiniteOrthonormalEnsemble.tensorPrefixLinearEval Rseq Fseq N oneCoeff x -
        FiniteOrthonormalEnsemble.tensorPrefixLinearEval Rseq Fseq N
          (fun a : NonemptyTensorPowerType (Fin (m + 1)) N =>
            (prefixCoefficientModel Eseq N f).tensorCoeff a) x := by
        unfold FiniteOrthonormalEnsemble.tensorPrefixLinearEval
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring
    _ =
      1 -
        FiniteOrthonormalEnsemble.tensorPrefixLinearEval Rseq Fseq N
          (fun a : NonemptyTensorPowerType (Fin (m + 1)) N =>
            (prefixCoefficientModel Eseq N f).tensorCoeff a) x := by
        rw [hone]

theorem targetVectorPrefixEval_complementPairVector
    {PR PS : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (f g : NonemptyTensorPowerType Ω N → ℝ) :
    targetVectorPrefixEval ER ES N (complementPairVector f g)
      =
    complementPairVector
      (fun x : NonemptyTensorPowerType Ω N =>
        targetVectorPrefixEval ER ES N (pairVector f g) x 0)
      (fun x : NonemptyTensorPowerType Ω N =>
        targetVectorPrefixEval ER ES N (pairVector f g) x 1) := by
  funext x j
  fin_cases j
  · simp [targetVectorPrefixEval, vectorPrefixCoefficientModel, pairVector,
      complementPairVector]
  · have h :=
      congrFun
        (tensorPrefixEval_prefixCoefficientModel_one_sub
          ER ES (fun y : NonemptyTensorPowerType Ω N => g y)) x
    simpa [targetVectorPrefixEval, sourceVectorModel, vectorPrefixCoefficientModel,
      pairVector, complementPairVector] using h

theorem prefixCoefficientModel_one_sub_coeffSq_of_ne_zero
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ)
    (σ : MultiIndex (N + 1) m)
    (hσ : σ ≠ zeroMultiIndex (N + 1) m) :
    (prefixCoefficientModel Eseq N
        (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).coeffSq σ
      =
    (prefixCoefficientModel Eseq N f).coeffSq σ := by
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N
  let a : NonemptyTensorPowerType (Fin (m + 1)) N := e.symm σ
  have ha : a ≠ FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N := by
    intro haz
    apply hσ
    have hz := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_zeroIndex m N
    have hmap : e a = zeroMultiIndex (N + 1) m := by
      simpa [e, a, haz] using hz
    simpa [e, a] using hmap
  have hcoeff :=
    tensorPrefixCoeff_one_sub_of_ne_zeroIndex Eseq f a ha
  unfold MultilinearCoefficientModel.coeffSq prefixCoefficientModel
  change
    tensorPrefixCoeff Eseq N (fun x : NonemptyTensorPowerType Ω N => 1 - f x) a ^
        (2 : ℕ)
      =
    tensorPrefixCoeff Eseq N f a ^ (2 : ℕ)
  rw [hcoeff]
  ring

theorem prefixCoefficientModel_one_sub_lowDegreeInfluence
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ)
    (d : ℕ) (i : Fin (N + 1)) :
    (prefixCoefficientModel Eseq N
        (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).lowDegreeInfluence d i
      =
    (prefixCoefficientModel Eseq N f).lowDegreeInfluence d i := by
  unfold MultilinearCoefficientModel.lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hactive : σ i ≠ 0
  · have hne : σ ≠ zeroMultiIndex (N + 1) m := by
      intro hzero
      apply hactive
      rw [hzero]
      rfl
    have hsq :=
      prefixCoefficientModel_one_sub_coeffSq_of_ne_zero Eseq f σ hne
    have hdegree :
        (prefixCoefficientModel Eseq N
          (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).degree σ =
        (prefixCoefficientModel Eseq N f).degree σ := by
      rfl
    by_cases hdeg : (prefixCoefficientModel Eseq N f).degree σ ≤ d
    · simp [hactive, hdeg, hsq, hdegree]
    · simp [hactive, hdeg, hdegree]
  · simp [hactive]

theorem prefixCoefficientModel_one_sub_variance
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ) :
    (prefixCoefficientModel Eseq N
        (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).variance
      =
    (prefixCoefficientModel Eseq N f).variance := by
  unfold MultilinearCoefficientModel.variance
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex (N + 1) m
  · simp [hzero]
  · have hsq :=
      prefixCoefficientModel_one_sub_coeffSq_of_ne_zero Eseq f σ hzero
    simp [hzero, hsq]

theorem sourceVectorModel_complementPairVector_lowDegreeInfluence
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (f g : NonemptyTensorPowerType Ω N → ℝ)
    (d : ℕ) (i : Fin (N + 1)) :
    (sourceVectorModel ER N (complementPairVector f g)).lowDegreeInfluence d i
      =
    (sourceVectorModel ER N (pairVector f g)).lowDegreeInfluence d i := by
  unfold sourceVectorModel vectorPrefixCoefficientModel
    VectorMultilinearCoefficientModel.lowDegreeInfluence
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  simp [pairVector, complementPairVector,
    prefixCoefficientModel_one_sub_lowDegreeInfluence]

theorem sourceVectorModel_complementPairVector_variance
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (f g : NonemptyTensorPowerType Ω N → ℝ) :
    (sourceVectorModel ER N (complementPairVector f g)).variance
      =
    (sourceVectorModel ER N (pairVector f g)).variance := by
  unfold sourceVectorModel vectorPrefixCoefficientModel
    VectorMultilinearCoefficientModel.variance
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  simp [pairVector, complementPairVector,
    prefixCoefficientModel_one_sub_variance]

/-- Both scalar functions in the MIST pair are `[0,1]`-valued. -/
def PairFunctionsMemIcc
    (f g : NonemptyTensorPowerType Ω N → ℝ) : Prop :=
  (∀ x : NonemptyTensorPowerType Ω N, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ x : NonemptyTensorPowerType Ω N, 0 ≤ g x ∧ g x ≤ 1

/--
Product smoothing error for the Bonami-smoothed MIST pair: `E[f g]` and the expectation of the
product of the Bonami-smoothed functions `bonamiSmoothedFirst`, `bonamiSmoothedSecond` differ by
at most `ε / 2`.
-/
def BonamiProductSmoothingError
    (PR : ℕ → FiniteProbabilityMass Ω) (n : ℕ) (γ ε : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
    (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        bonamiSmoothedFirst PR γ f g x *
          bonamiSmoothedSecond PR γ f g x)| ≤ ε / 2

/--
Target-side range for the upper Bonami-smoothed pair: both coordinates of the target-ensemble
evaluation of `bonamiPairSmoothVector PR γ f g` take values in `[0,1]`.
-/
def BonamiTargetUpperRange
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (n : ℕ) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
    0 ≤ targetVectorPrefixEval ER ES (n + 1)
        (bonamiPairSmoothVector PR γ f g) x j ∧
      targetVectorPrefixEval ER ES (n + 1)
        (bonamiPairSmoothVector PR γ f g) x j ≤ 1

/--
Target-side range for the lower (complement) Bonami-smoothed pair: both coordinates of the
target-ensemble evaluation of the smoothed complement pair `(f, 1 - g)` take values in `[0,1]`.
-/
def BonamiTargetLowerRange
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (n : ℕ) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
    0 ≤ targetVectorPrefixEval ER ES (n + 1)
        (sourceBonamiSmoothVector PR (n + 1) (1 - γ)
          (complementPairVector f g)) x j ∧
      targetVectorPrefixEval ER ES (n + 1)
        (sourceBonamiSmoothVector PR (n + 1) (1 - γ)
          (complementPairVector f g)) x j ≤ 1

theorem bonamiTargetLowerRange_of_upperRange
    {PR PS : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (n : ℕ) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (H : BonamiTargetUpperRange PR PS ER ES n γ f g) :
    BonamiTargetLowerRange PR PS ER ES n γ f g := by
  intro x j
  let upperPair : NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    bonamiPairSmoothVector PR γ f g
  have hpair :
      pairVector (bonamiSmoothedFirst PR γ f g)
          (bonamiSmoothedSecond PR γ f g)
        =
      upperPair := by
    simpa [upperPair] using
      pairVector_bonamiSmoothed_eq_bonamiPairSmoothVector PR γ f g
  have hcomp :
      complementPairVector (bonamiSmoothedFirst PR γ f g)
          (bonamiSmoothedSecond PR γ f g)
        =
      sourceBonamiSmoothVector PR (n + 1) (1 - γ)
        (complementPairVector f g) := by
    exact complementPairVector_bonamiSmoothed_eq_bonamiSmoothComplementPair
      PR γ f g
  have htarget :
      targetVectorPrefixEval ER ES (n + 1)
          (sourceBonamiSmoothVector PR (n + 1) (1 - γ)
            (complementPairVector f g)) x j
        =
      complementPairVector
          (fun y : NonemptyTensorPowerType Ω (n + 1) =>
            targetVectorPrefixEval ER ES (n + 1) upperPair y 0)
          (fun y : NonemptyTensorPowerType Ω (n + 1) =>
            targetVectorPrefixEval ER ES (n + 1) upperPair y 1)
        x j := by
    rw [← hcomp, ← hpair]
    exact congrFun
      (congrFun
        (targetVectorPrefixEval_complementPairVector ER ES
          (bonamiSmoothedFirst PR γ f g)
          (bonamiSmoothedSecond PR γ f g)) x) j
  change
    0 ≤ targetVectorPrefixEval ER ES (n + 1)
        (sourceBonamiSmoothVector PR (n + 1) (1 - γ)
          (complementPairVector f g)) x j ∧
      targetVectorPrefixEval ER ES (n + 1)
        (sourceBonamiSmoothVector PR (n + 1) (1 - γ)
          (complementPairVector f g)) x j ≤ 1
  rw [htarget]
  fin_cases j
  · simpa [upperPair, complementPairVector] using H x 0
  · have h := H x 1
    constructor
    · exact sub_nonneg.mpr h.2
    · exact sub_le_self 1 h.1

/--
Low-degree influence bound for the original pair `(f, g)`: every coordinate has low-degree
influence at most `τ`, at the degree `smoothedTruncationPowerDegree c K τ`.
-/
def PairLowDegreeInfluenceBound
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (c K τ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  ∀ i : Fin ((n + 1) + 1),
    (sourceVectorModel ER (n + 1) (pairVector f g)).lowDegreeInfluence
        (smoothedTruncationPowerDegree c K τ) i
      ≤ τ

/-- The coefficient model of the original pair `(f, g)` has variance at most `1`. -/
def PairVarianceLeOne
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (n : ℕ) (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  (sourceVectorModel ER (n + 1) (pairVector f g)).variance ≤ 1

/--
Clamped Borell comparison for the upper Bonami-smoothed target pair: the expectation of the
product of the `[0,1]`-clamped target evaluations is at most `stabThrMax₂ ρ` of their means.
-/
def BonamiClampedUpperBound
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (n : ℕ) (ρ γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        clamp01
            (targetVectorPrefixEval
              ER ES (n + 1)
              (pairVector (bonamiSmoothedFirst PR γ f g)
                (bonamiSmoothedSecond PR γ f g)) x 0) *
          clamp01
            (targetVectorPrefixEval
              ER ES (n + 1)
              (pairVector (bonamiSmoothedFirst PR γ f g)
                (bonamiSmoothedSecond PR γ f g)) x 1))
    ≤
  stabThrMax₂ ρ
    ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        clamp01
          (targetVectorPrefixEval
            ER ES (n + 1)
            (pairVector (bonamiSmoothedFirst PR γ f g)
              (bonamiSmoothedSecond PR γ f g)) x 0)))
    ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        clamp01
          (targetVectorPrefixEval
            ER ES (n + 1)
            (pairVector (bonamiSmoothedFirst PR γ f g)
              (bonamiSmoothedSecond PR γ f g)) x 1)))

/--
Clamped Borell comparison for the lower (complement) Bonami-smoothed target pair, stated as for
`BonamiClampedUpperBound` with the complement pair in place of the pair.
-/
def BonamiClampedLowerBound
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (n : ℕ) (ρ γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
  (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        clamp01
            (targetVectorPrefixEval
              ER ES (n + 1)
              (complementPairVector (bonamiSmoothedFirst PR γ f g)
                (bonamiSmoothedSecond PR γ f g)) x 0) *
          clamp01
            (targetVectorPrefixEval
              ER ES (n + 1)
              (complementPairVector (bonamiSmoothedFirst PR γ f g)
                (bonamiSmoothedSecond PR γ f g)) x 1))
    ≤
  stabThrMax₂ ρ
    ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        clamp01
          (targetVectorPrefixEval
            ER ES (n + 1)
            (complementPairVector (bonamiSmoothedFirst PR γ f g)
              (bonamiSmoothedSecond PR γ f g)) x 0)))
    ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        clamp01
          (targetVectorPrefixEval
            ER ES (n + 1)
            (complementPairVector (bonamiSmoothedFirst PR γ f g)
              (bonamiSmoothedSecond PR γ f g)) x 1)))

/--
The hypotheses of the Bonami-smoothed two-function MIST statement at fixed parameters, apart from
those that follow from the complement-coefficient identities: product smoothing error, upper
target range, four low-degree influence bounds, unit variance, and the two clamped Borell
comparisons.

The four low-influence fields are all stated for the original pair `(f, g)`. The corresponding
bounds for `(f, 1 - g)` follow from them by
`sourceVectorModel_complementPairVector_lowDegreeInfluence`.
-/
structure BonamiMISTPairInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχUpper cζUpper cχLower cζLower : ℝ}
    (n : ℕ) (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop where
  smoothingProduct : BonamiProductSmoothingError PR n γ ε f g
  targetUpper : BonamiTargetUpperRange PR PS ER ES n γ f g
  smallUpperχ : PairLowDegreeInfluenceBound ER n cχUpper K τ f g
  smallUpperζ : PairLowDegreeInfluenceBound ER n cζUpper K τ f g
  smallLowerχ : PairLowDegreeInfluenceBound ER n cχLower K τ f g
  smallLowerζ : PairLowDegreeInfluenceBound ER n cζLower K τ f g
  pairVariance : PairVarianceLeOne ER n f g
  clampedUpper : BonamiClampedUpperBound PR PS ER ES n ρ γ f g
  clampedLower : BonamiClampedLowerBound PR PS ER ES n ρ γ f g

/--
The bundled pair inputs `BonamiMISTPairInputs` yield the complete-source input
bundle `CompleteSourceMISTTwoFunctionInputs` for the Bonami-smoothed pair.
-/
theorem completeSourceMISTTwoFunctionInputs_of_bonamiPairInputs
    {n : ℕ}
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper cζUpper cχLower cζLower : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g)
    (H : BonamiMISTPairInputs PR PS ER ES
      (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
      (cχUpper := cχUpper) (cζUpper := cζUpper)
      (cχLower := cχLower) (cζLower := cζLower)
      n f g) :
    CompleteSourceMISTTwoFunctionInputs PR PS ER ES
      (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
      (cχUpper := cχUpper) (cζUpper := cζUpper)
      (cχLower := cχLower) (cζLower := cζLower)
      f g (bonamiSmoothedFirst PR γ f g) (bonamiSmoothedSecond PR γ f g) := by
  have hsmallLowerχ :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) (complementPairVector f g)).lowDegreeInfluence
          (smoothedTruncationPowerDegree cχLower K τ) i
          ≤ τ := by
    intro i
    rw [sourceVectorModel_complementPairVector_lowDegreeInfluence]
    exact H.smallLowerχ i
  have hsmallLowerζ :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) (complementPairVector f g)).lowDegreeInfluence
          (smoothedTruncationPowerDegree cζLower K τ) i
          ≤ τ := by
    intro i
    rw [sourceVectorModel_complementPairVector_lowDegreeInfluence]
    exact H.smallLowerζ i
  have hvarLower :
      (sourceVectorModel ER (n + 1) (complementPairVector f g)).variance ≤ 1 := by
    rw [sourceVectorModel_complementPairVector_variance]
    exact H.pairVariance
  have htargetLower :
      BonamiTargetLowerRange PR PS ER ES n γ f g :=
    bonamiTargetLowerRange_of_upperRange ER ES n γ f g H.targetUpper
  exact completeSourceMISTTwoFunctionInputs_of_bonamiSmoothing
    PR PS ER ES hγ0 hγ1 f g hfg.1 hfg.2 H.smoothingProduct H.targetUpper
    htargetLower H.smallUpperχ H.smallUpperζ hsmallLowerχ hsmallLowerζ
    H.pairVariance hvarLower H.clampedUpper H.clampedLower

/--
Bonami-smoothed two-function MIST statement for the complete source, with the single bundled
hypothesis `BonamiMISTPairInputs` in place of the separate target-range, influence and clamped
inequalities. The lower target range for `(f, 1 - g)` is derived from the upper one by linearity
of the target coefficient evaluation.
-/
theorem exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing_pairInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {n : ℕ} {α γ : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i)
        ((sequenceEnsemble ER i).basis)
        (ES i).basis)
    (hα0 : 0 < α)
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∃ cχUpper CχUpper cζUpper CζUpper : ℝ,
      ∃ cχLower CχLower cζLower CζLower : ℝ,
        0 < cχUpper ∧ 0 < CχUpper ∧
        0 < cζUpper ∧ 0 < CζUpper ∧
        0 < cχLower ∧ 0 < CχLower ∧
        0 < cζLower ∧ 0 < CζLower ∧
        ∀ ρ ε : ℝ,
          0 < ρ ∧ ρ < 1 →
          0 < ε →
          0 < K →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 / 2 ∧
            ∀ τ : ℝ,
              0 < τ →
              τ ≤ τ₀ →
              BonamiMISTPairInputs PR PS ER ES
                (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
                (cχUpper := cχUpper) (cζUpper := cζUpper)
                (cχLower := cχLower) (cζLower := cζLower)
                n f g →
              CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  rcases FiniteProbabilityMass.exists_tauThreshold_twoFunctionTwoSided_of_completeSourceMISTInputs
        PR PS ER ES hatomR hatomS hmatch hα0 f g
        (bonamiSmoothedFirst PR γ f g) (bonamiSmoothedSecond PR γ f g) with
    ⟨K₀, hK₀⟩
  refine ⟨K₀, ?_⟩
  intro K hK
  rcases hK₀ K hK with
    ⟨cχUpper, CχUpper, cζUpper, CζUpper,
      cχLower, CχLower, cζLower, CζLower,
      hcχUpper, hCχUpper, hcζUpper, hCζUpper,
      hcχLower, hCχLower, hcζLower, hCζLower, hcore⟩
  refine
    ⟨cχUpper, CχUpper, cζUpper, CζUpper,
      cχLower, CχLower, cζLower, CζLower,
      hcχUpper, hCχUpper, hcζUpper, hCζUpper,
      hcχLower, hCχLower, hcζLower, hCζLower, ?_⟩
  intro ρ ε hρ hε hKpos
  rcases hcore ρ ε γ hρ hε hγ0 hγ1 hKpos with
    ⟨τ₀, hτ₀, hτ₀half, hτcore⟩
  refine ⟨τ₀, hτ₀, hτ₀half, ?_⟩
  intro τ hτ hτle H
  have Hinputs :=
    completeSourceMISTTwoFunctionInputs_of_bonamiPairInputs
      PR PS ER ES hγ0.le hγ1.le f g hfg H
  exact hτcore τ hτ hτle Hinputs

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
