import Invariance.Mossel.MIST.Hybrid.Scalar
import Invariance.Mossel.MIST.Block.Law

/-!
# Ordered mixed scalar certificates for MIST

This file turns the ordered mixed scalar hybrid of `Invariance.Mossel.MIST.Hybrid.Scalar` into a
`ScalarSmoothZetaHybridCertificate`, for the proof of Mossel's Theorem 6.3 (Majority Is Stablest,
MIST). The main work is identifying each ordered coordinate step with the source and target of
the mixed finite/Gaussian one-coordinate `ζ` replacement.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
A finite weighted average commutes with a Gaussian mean, under sectionwise integrability.

The explicit sectionwise integrability hypotheses make the statement usable inside the ordered
mixed target law.
-/
theorem avg_gaussianMean_comm
    (prob : FiniteProbabilityMass Ω) (n : ℕ)
    (g : Ω → (Fin n → ℝ) → ℝ)
    (hg_int : ∀ a : Ω, Integrable (g a) (gaussianPi n)) :
    prob.avg (fun a : Ω => gaussianMean n (g a))
      =
    gaussianMean n (fun y : Fin n → ℝ => prob.avg (fun a : Ω => g a y)) := by
  classical
  unfold FiniteProbabilityMass.avg gaussianMean
  calc
    (∑ a : Ω, prob.weight a * ∫ y : Fin n → ℝ, g a y ∂gaussianPi n)
        =
      ∑ a : Ω, ∫ y : Fin n → ℝ, prob.weight a * g a y ∂gaussianPi n := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [MeasureTheory.integral_const_mul]
    _ =
      ∫ y : Fin n → ℝ, ∑ a : Ω, prob.weight a * g a y ∂gaussianPi n := by
        rw [MeasureTheory.integral_finsetSum]
        intro a _ha
        exact (hg_int a).const_mul (prob.weight a)

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/-- The scalar base of the ordered mixed one-coordinate step at coordinate `i`: the ordered mixed
evaluation at time `i` of the part of `Q` not involving coordinate `i`. -/
def orderedMixedScalarStepBase
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1))
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) (_ : Fin 1) : ℝ :=
  (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z x

/-- The scalar active coefficient of the ordered mixed one-coordinate step at coordinate `i`: the
coefficient vector of coordinate `i` in the ordered mixed hybrid at time `i`. -/
def orderedMixedScalarStepCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1))
    (_ : Fin 1)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) : Fin (m + 1) → ℝ :=
  Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ) z x i

@[simp] theorem orderedMixedScalarStepCoeff_zero
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1))
    (j : Fin 1)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    Q.orderedMixedScalarStepCoeff probSeq E i j z x 0 = 0 := by
  simp [orderedMixedScalarStepCoeff]

/--
Source side of the mixed finite/Gaussian one-coordinate theorem is exactly the
ordered hybrid at time `i`.  The tensor-prefix resampling identity turns the
fresh active finite sample back into the original tensor-prefix coordinate.
-/
theorem mixedFiniteGaussianZetaSource_orderedMixedScalarStep_eq
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) (lam : ℝ) :
    FiniteProbabilityMass.mixedFiniteGaussianZetaSource
        (FiniteProbabilityMass.tensorPrefixMass probSeq n)
        (probSeq i) (E i) lam
        (Q.orderedMixedScalarStepBase probSeq E i)
        (Q.orderedMixedScalarStepCoeff probSeq E i)
      =
    Q.orderedMixedScalarSmoothZetaMean probSeq E (i : ℕ) lam := by
  unfold FiniteProbabilityMass.mixedFiniteGaussianZetaSource
    orderedMixedScalarSmoothZetaMean
  refine Gaussian.gaussianMean_eq_of_pointwise ?_
  intro z
  rw [show
      ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
          (fun p : NonemptyTensorPowerType Ω n × Ω =>
            truncSmoothApprox lam
              (fun j : Fin 1 =>
                Q.orderedMixedScalarStepBase probSeq E i z p.1 j +
                  fiberLinearIncrement (E i).basis
                    (fun j β => Q.orderedMixedScalarStepCoeff probSeq E i j z β) j p))
        =
      ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
          (fun p : NonemptyTensorPowerType Ω n × Ω =>
            UniqueGames.mooExplicitZeta lam
              (Q.orderedMixedScalarEval probSeq E (i : ℕ) z
                (orderedMixedScalarUpdateTensor p.1 i p.2))) by
    refine congrArg (FiniteProbabilityMass.avg _) ?_
    funext p
    rw [show
        (fun j : Fin 1 =>
          Q.orderedMixedScalarStepBase probSeq E i z p.1 j +
            fiberLinearIncrement (E i).basis
              (fun j β => Q.orderedMixedScalarStepCoeff probSeq E i j z β) j p)
        =
        fun _j : Fin 1 =>
          Q.orderedMixedScalarEval probSeq E (i : ℕ) z
            (orderedMixedScalarUpdateTensor p.1 i p.2) by
      funext j
      rw [Q.orderedMixedScalarEval_update_active_eq_inactive_add_finiteLinear]
      simp [orderedMixedScalarStepBase, orderedMixedScalarStepCoeff,
        fiberLinearIncrement]]
    simp [truncSmoothApprox]]
  simpa using
    tensorPrefixMass_avg_orderedMixedScalarUpdateTensor
      (Ω := Ω) (n := n) probSeq i
      (fun x : NonemptyTensorPowerType Ω n =>
        UniqueGames.mooExplicitZeta lam
          (Q.orderedMixedScalarEval probSeq E (i : ℕ) z x))

/--
Replacing the active Gaussian block in the ambient coefficient target realizes
the target-side pointwise ordered step.
-/
theorem orderedMixedScalarEval_time_succ_blockReplace
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (tail active : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) :
    Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active) x =
      Q.orderedMixedScalarStepBase probSeq E i tail x 0 +
        basisLinearEval
          (fun a y => gaussianCoordBasisValue y i a)
          (Q.orderedMixedScalarStepCoeff probSeq E i 0 tail x)
          active := by
  rw [Q.orderedMixedScalarEval_time_succ_eq_inactive_add_gaussianLinear]
  unfold orderedMixedScalarStepBase orderedMixedScalarStepCoeff
  congr 1
  · unfold orderedMixedScalarEval
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    by_cases hσi : σ i = 0
    · have hcoeff :
          (Q.coordinateInactivePart i).coeff σ = Q.coeff σ := by
        simp [coordinateInactivePart, hσi]
      rw [hcoeff]
      change
        Q.coeff σ *
            (∏ i_1,
              orderedMixedScalarBasisValue probSeq E (i : ℕ)
                (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
                x i_1 (σ i_1))
          =
        Q.coeff σ *
            (∏ i_1,
              orderedMixedScalarBasisValue probSeq E (i : ℕ) tail x i_1 (σ i_1))
      refine congrArg (fun r => Q.coeff σ * r) ?_
      refine Finset.prod_congr rfl ?_
      intro j _hj
      by_cases hji : j = i
      · subst j
        simp [orderedMixedScalarBasisValue, hσi]
      · by_cases hjlt : (j : ℕ) < (i : ℕ)
        · simp [orderedMixedScalarBasisValue, hjlt,
            GaussianCoordinateReplacement.gaussianCoordBasisValue_blockReplace_of_ne hji]
        · have hjlt_succ : ¬ (j : ℕ) < (i : ℕ) + 1 := by
            intro h
            have hle : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_not_lt hjlt
            have hji_val : (j : ℕ) = (i : ℕ) := by omega
            exact hji (Fin.ext hji_val)
          simp [orderedMixedScalarBasisValue, hjlt]
    · have hcoeff :
          (Q.coordinateInactivePart i).coeff σ = 0 := by
        simp [coordinateInactivePart, hσi]
      rw [hcoeff]
      ring
  · unfold basisLinearEval
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [show
        Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ)
            (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
            x i a =
          Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ) tail x i a by
      unfold orderedMixedScalarActiveCoeff
      refine Finset.sum_congr rfl ?_
      intro σ _hσ
      by_cases hterm : σ i = a ∧ a ≠ 0
      · have htail :
            orderedMixedScalarTailMonomial probSeq E (i : ℕ)
                (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
                x i σ =
              orderedMixedScalarTailMonomial probSeq E (i : ℕ) tail x i σ := by
          unfold orderedMixedScalarTailMonomial
          refine Finset.prod_congr rfl ?_
          intro j hj
          have hji : j ≠ i := by
            intro h
            subst j
            simp at hj
          by_cases hjlt : (j : ℕ) < (i : ℕ)
          · simp [orderedMixedScalarBasisValue, hjlt,
              GaussianCoordinateReplacement.gaussianCoordBasisValue_blockReplace_of_ne hji]
          · simp [orderedMixedScalarBasisValue, hjlt]
        simp [hterm, htail]
      · simp [hterm]]
    simp

/--
The active Gaussian block section of the next ordered hybrid is integrable for
the scalar smooth-`ζ_λ` evaluator.  Pointwise, this section is an affine
one-block Gaussian linear form, so the one-coordinate Gaussian
integrability lemma applies directly.
-/
theorem integrable_mooExplicitZeta_orderedMixedScalarEval_time_succ_blockReplace
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (tail : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun active : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        UniqueGames.mooExplicitZeta lam
          (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
            (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active) x))
      (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
  let b : ℝ := Q.orderedMixedScalarStepBase probSeq E i tail x 0
  let c : Fin (m + 1) → ℝ :=
    Q.orderedMixedScalarStepCoeff probSeq E i 0 tail x
  have hbase :=
    GaussianCoordinateReplacement.integrable_mooExplicitZeta_const_add_basisLinearEval_gaussianCoordBasis
      (n := n + 1) (m := m) i hlam b c
  refine hbase.congr ?_
  filter_upwards with active
  rw [Q.orderedMixedScalarEval_time_succ_blockReplace probSeq E tail active x i]

/--
Target side of the mixed finite/Gaussian one-coordinate theorem is exactly the
next ordered hybrid state.  The proof combines the pointwise block-replacement
identity with the Gaussian block-law preservation theorem, then commutes the
finite outside average with the Gaussian mean.
-/
theorem mixedFiniteGaussianZetaTarget_orderedMixedScalarStep_eq
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {lam : ℝ} (hlam : 0 < lam)
    (htarget_int : ∀ x : NonemptyTensorPowerType Ω n,
      Integrable
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          UniqueGames.mooExplicitZeta lam
            (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1) z x))
        (gaussianPi (gaussianCoeffTargetDim (n + 1) m))) :
    FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
        (FiniteProbabilityMass.tensorPrefixMass probSeq n) i lam
        (Q.orderedMixedScalarStepBase probSeq E i)
        (Q.orderedMixedScalarStepCoeff probSeq E i)
      =
    Q.orderedMixedScalarSmoothZetaMean probSeq E ((i : ℕ) + 1) lam := by
  classical
  let D := gaussianCoeffTargetDim (n + 1) m
  let PB := FiniteProbabilityMass.tensorPrefixMass probSeq n
  unfold FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
    orderedMixedScalarSmoothZetaMean
  change
    gaussianMean D
        (fun tail : Fin D → ℝ =>
          PB.avg
            (fun β : NonemptyTensorPowerType Ω n =>
              gaussianMean D
                (fun active : Fin D → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin 1 =>
                      Q.orderedMixedScalarStepBase probSeq E i tail β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (Q.orderedMixedScalarStepCoeff probSeq E i j tail β)
                          active))))
      =
    gaussianMean D
        (fun z : Fin D → ℝ =>
          PB.avg
            (fun x : NonemptyTensorPowerType Ω n =>
              UniqueGames.mooExplicitZeta lam
                (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1) z x)))
  rw [show
      (fun tail : Fin D → ℝ =>
          PB.avg
            (fun β : NonemptyTensorPowerType Ω n =>
              gaussianMean D
                (fun active : Fin D → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin 1 =>
                      Q.orderedMixedScalarStepBase probSeq E i tail β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (Q.orderedMixedScalarStepCoeff probSeq E i j tail β)
                          active))))
        =
      fun tail : Fin D → ℝ =>
          PB.avg
            (fun β : NonemptyTensorPowerType Ω n =>
              gaussianMean D
                (fun active : Fin D → ℝ =>
                  UniqueGames.mooExplicitZeta lam
                    (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
                      (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
                      β))) by
    funext tail
    refine congrArg (PB.avg) ?_
    funext β
    refine congrArg (gaussianMean D) ?_
    funext active
    simp [truncSmoothApprox,
      orderedMixedScalarEval_time_succ_blockReplace, D]]
  rw [show
      (fun tail : Fin D → ℝ =>
          PB.avg
            (fun β : NonemptyTensorPowerType Ω n =>
              gaussianMean D
                (fun active : Fin D → ℝ =>
                  UniqueGames.mooExplicitZeta lam
                    (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
                      (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
                      β))))
        =
      fun tail : Fin D → ℝ =>
        gaussianMean D
          (fun active : Fin D → ℝ =>
            PB.avg
              (fun β : NonemptyTensorPowerType Ω n =>
                UniqueGames.mooExplicitZeta lam
                  (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
                    (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
                    β))) by
    funext tail
    rw [Invariance.Mossel.FiniteProbabilityMass.avg_gaussianMean_comm PB D
      (fun β active =>
        UniqueGames.mooExplicitZeta lam
          (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
            (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)
            β))]
    intro β
    exact Q.integrable_mooExplicitZeta_orderedMixedScalarEval_time_succ_blockReplace
      probSeq E tail β i hlam]
  rw [GaussianCoordinateReplacement.gaussianMean_gaussianMean_gaussianCoordBlockReplace_eq
    (n := n + 1) (m := m) i
    (fun z : Fin D → ℝ =>
      PB.avg
        (fun β : NonemptyTensorPowerType Ω n =>
          UniqueGames.mooExplicitZeta lam
            (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1) z β)))]
  have hsections :
      ∀ β : NonemptyTensorPowerType Ω n,
        Integrable
          (fun z : Fin D → ℝ =>
            UniqueGames.mooExplicitZeta lam
              (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1) z β))
          (gaussianPi D) := htarget_int
  unfold PB FiniteProbabilityMass.avg
  exact integrable_finsetSum (s := Finset.univ) (fun β _hβ =>
    (hsections β).const_mul ((FiniteProbabilityMass.tensorPrefixMass probSeq n).weight β))

/--
The mixed-source cubic budget for the ordered scalar step is exactly the
Gaussian average of the ordered active-coordinate `L^3` moment.  This is the
bookkeeping identity needed before applying the mixed product
hypercontractive estimate.
-/
theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            (FiniteProbabilityMass.tensorPrefixMass probSeq n)
            (probSeq i) (E i)
            (Q.orderedMixedScalarStepCoeff probSeq E i) z)
      =
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |(Q.coordinateActivePart i).orderedMixedScalarEval
                probSeq E (i : ℕ) z x| ^ (3 : ℕ))) := by
  refine Gaussian.gaussianMean_eq_of_pointwise ?_
  intro z
  unfold FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
  rw [show
      (∑ j : Fin 1,
        ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
          (fun p : NonemptyTensorPowerType Ω n × Ω =>
            |fiberLinearIncrement (E i).basis
              (fun j β => Q.orderedMixedScalarStepCoeff probSeq E i j z β) j p| ^
                (3 : ℕ)))
        =
      ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
        (fun p : NonemptyTensorPowerType Ω n × Ω =>
          |basisLinearEval (E i).basis
            (Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ) z p.1 i)
            p.2| ^ (3 : ℕ)) by
    rw [Fin.sum_univ_one]
    rfl]
  rw [show
      ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
        (fun p : NonemptyTensorPowerType Ω n × Ω =>
          |basisLinearEval (E i).basis
            (Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ) z p.1 i)
            p.2| ^ (3 : ℕ))
        =
      ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
        (fun p : NonemptyTensorPowerType Ω n × Ω =>
          |(Q.coordinateActivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z
            (orderedMixedScalarUpdateTensor p.1 i p.2)| ^ (3 : ℕ)) by
    refine congrArg (FiniteProbabilityMass.avg _) ?_
    funext p
    have hfinite : ¬ (i : ℕ) < (i : ℕ) := by omega
    have hactive :=
      Q.orderedMixedScalarActiveEval_eq_basisLinearEval_activeCoeff
        probSeq E (i : ℕ) z (orderedMixedScalarUpdateTensor p.1 i p.2) i hfinite
    rw [hactive]
    rw [show
        (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
          (orderedMixedScalarUpdateTensor p.1 i p.2)) i = p.2 by
      simp]
    congr 2
    unfold basisLinearEval
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [Q.orderedMixedScalarActiveCoeff_update_active probSeq E (i : ℕ) z p.1 i p.2 a]]
  simpa using
    tensorPrefixMass_avg_orderedMixedScalarUpdateTensor
      (Ω := Ω) (n := n) probSeq i
      (fun x : NonemptyTensorPowerType Ω n =>
        |(Q.coordinateActivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z x| ^
          (3 : ℕ))

/--
The scalar hybrid certificate for `Q` given by the ordered mixed scalar chain: its chain is the
ordered mixed smooth-`ζ_λ` mean at each hybrid time, its endpoints are the finite source and the
Gaussian target, and its step bounds are the hypothesis `hstep`.
-/
def scalarSmoothZetaHybridCertificate_orderedMixed
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (α lam : ℝ) (d : ℕ)
    (hstep : ∀ i : Fin (n + 1),
      |Q.orderedMixedScalarSmoothZetaMean probSeq E ((i : ℕ) + 1) lam -
        Q.orderedMixedScalarSmoothZetaMean probSeq E (i : ℕ) lam|
        ≤ Q.gaussianScalarZetaStepInfluenceBudget α lam d i) :
    ScalarSmoothZetaHybridCertificate Q
      ((FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          UniqueGames.mooExplicitZeta lam (Q.tensorPrefixEval probSeq E x)))
      (Q.gaussianSmoothZetaMean lam) α lam d where
  E := fun t => Q.orderedMixedScalarSmoothZetaMean probSeq E t lam
  sourceLow_eq := by
    exact Q.orderedMixedScalarSmoothZetaMean_zero_time probSeq E lam
  target_eq := by
    exact Q.orderedMixedScalarSmoothZetaMean_all_gaussian probSeq E lam
  step := hstep

end MultilinearCoefficientModel

end

end Invariance.Mossel
