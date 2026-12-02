import Invariance.Mossel.MIST.Hybrid.LowDegreeCertificate
import Invariance.Mossel.MIST.Hybrid.Integrability
import Invariance.Mossel.MIST.Hybrid.Hypercontractivity

/-!
# Ordered mixed scalar one-step budgets

This file applies the mixed finite/Gaussian one-coordinate `ζ_λ` replacement theorem to the
ordered mixed scalar hybrid of the proof of Mossel's Theorem 6.3 (Majority Is Stablest, MIST),
and proves the integrability facts it needs. The main estimate is the low-degree step bound
`abs_orderedMixedScalarSmoothZetaMean_lowDegreePart_step_le_gaussianScalarStepBudget`, which
gives the step field of `ScalarSmoothZetaHybridCertificate`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Β Ω : Type*} [Fintype Β] [Fintype Ω]
variable {m n k r : ℕ}

/--
The mixed finite/Gaussian one-coordinate `ζ_λ` replacement, with only the source-cubic budget
required to be integrable.

`abs_mixedFiniteGaussianZetaSource_sub_target_le_sourceCubic` also requires integrability of the
intermediate budget containing both the source and the target cubics. Here the pointwise
Gaussian-active cubic comparison is applied before integrating, so the source-cubic budget
suffices.
-/
theorem abs_mixedFiniteGaussianZetaSource_sub_target_le_sourceBudget
    (PB : FiniteProbabilityMass Β)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    {lam : ℝ} (hlam : 0 < lam)
    (base : (Fin r → ℝ) → Β → Fin k → ℝ)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ)
    (hcoeff0 : ∀ (j : Fin k) (y : Fin r → ℝ) (β : Β),
      coeff j y β 0 = 0)
    (hsource_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y z.1 j + fiberLinearIncrement E.basis
                    (fun j β => coeff j y β) j z)))
        (gaussianPi r))
    (htarget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          PB.avg
            (fun β : Β =>
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin k =>
                      base y β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (coeff j y β) x))))
        (gaussianPi r))
    (hsourceBudget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y))
        (gaussianPi r))
    (htarget_smooth_int : ∀ (y : Fin r → ℝ) (β : Β),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y β j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_low_int : ∀ (y : Fin r → ℝ) (β : Β),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base y β)
            (fun j : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_cube_int : ∀ (y : Fin r → ℝ) (β : Β) (j : Fin k),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x| ^
              (3 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
      mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
      ≤
    gaussianMean r
      (fun y : Fin r → ℝ =>
        (40 / lam) / 6 *
          (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y)) := by
  let source : (Fin r → ℝ) → ℝ :=
    fun y =>
      (PB.prod prob).avg
        (fun z : Β × Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y z.1 j + fiberLinearIncrement E.basis
                (fun j β => coeff j y β) j z))
  let target : (Fin r → ℝ) → ℝ :=
    fun y =>
      PB.avg
        (fun β : Β =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y β j +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j y β) x)))
  let budget : (Fin r → ℝ) → ℝ :=
    fun y =>
      (40 / lam) / 6 *
        (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y)
  have hpoint : ∀ y : Fin r → ℝ, |source y - target y| ≤ budget y := by
    intro y
    have hdiag :=
      abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
        (PB := PB) E i hlam (base y) (fun j β => coeff j y β)
        (fun β => htarget_smooth_int y β)
        (fun β => htarget_low_int y β)
        (fun β j => htarget_cube_int y β j)
    have htarget :=
      mixedFiniteGaussianTargetCubic_le_two_sourceCubic
        (m := m) PB prob E i coeff hcoeff0 y
    have hfactor_nonneg : 0 ≤ (40 / lam) / 6 := by
      positivity
    have hdiag_to_budget :
        (40 / lam) / 6 *
            (mixedFiniteGaussianSourceCubic PB prob E coeff y +
              mixedFiniteGaussianTargetCubic (m := m) PB i coeff y)
          ≤ budget y := by
      dsimp [budget]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hfactor_nonneg
    have hdiag' :
        |source y - target y|
          ≤
        (40 / lam) / 6 *
            (mixedFiniteGaussianSourceCubic PB prob E coeff y +
              mixedFiniteGaussianTargetCubic (m := m) PB i coeff y) := by
      simpa [source, target, mixedFiniteGaussianSourceCubic,
        mixedFiniteGaussianTargetCubic, fiberLinearIncrement] using hdiag
    exact hdiag'.trans hdiag_to_budget
  have hdiff_int : Integrable (fun y : Fin r → ℝ => source y - target y)
      (gaussianPi r) := by
    have hsource_int' : Integrable source (gaussianPi r) := by
      simpa [source] using hsource_int
    have htarget_int' : Integrable target (gaussianPi r) := by
      simpa [target] using htarget_int
    exact hsource_int'.sub htarget_int'
  have habs_int : Integrable (fun y : Fin r → ℝ => |source y - target y|)
      (gaussianPi r) := hdiff_int.abs
  have hsource_int' : Integrable source (gaussianPi r) := by
    simpa [source] using hsource_int
  have htarget_int' : Integrable target (gaussianPi r) := by
    simpa [target] using htarget_int
  have hcore :
      |gaussianMean r source - gaussianMean r target| ≤ gaussianMean r budget := by
    calc
      |gaussianMean r source - gaussianMean r target|
          = |gaussianMean r (fun y : Fin r → ℝ => source y - target y)| := by
          change
            |(∫ y : Fin r → ℝ, source y ∂gaussianPi r) -
              (∫ y : Fin r → ℝ, target y ∂gaussianPi r)|
              =
            |∫ y : Fin r → ℝ, source y - target y ∂gaussianPi r|
          rw [integral_sub hsource_int' htarget_int']
      _ ≤ gaussianMean r (fun y : Fin r → ℝ => |source y - target y|) := by
          unfold gaussianMean
          exact MeasureTheory.abs_integral_le_integral_abs
      _ ≤ gaussianMean r budget := by
          exact UniqueGames.gaussianMean_mono_of_integrable
            r habs_int (by simpa [budget] using hsourceBudget_int) hpoint
  simpa [mixedFiniteGaussianZetaSource, mixedFiniteGaussianZetaTarget,
    source, target, budget] using hcore

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
Source-side integrability for the ordered mixed scalar one-coordinate source
fiber.  Pointwise in the outside Gaussian coefficients, the mixed finite source
is the ordered hybrid at time `i` after resampling the active finite coordinate.
-/
theorem integrable_mixedFiniteGaussianZetaSource_orderedMixedScalarStep
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
          (fun p : NonemptyTensorPowerType Ω n × Ω =>
            truncSmoothApprox lam
              (fun j : Fin 1 =>
                Q.orderedMixedScalarStepBase probSeq E i z p.1 j +
                  fiberLinearIncrement (E i).basis
                    (fun j β => Q.orderedMixedScalarStepCoeff probSeq E i j z β)
                    j p)))
      (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
  classical
  let PB := (FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)
  unfold FiniteProbabilityMass.avg
  refine integrable_finsetSum (s := Finset.univ) ?_
  intro p _hp
  have hp_int :
      Integrable
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          UniqueGames.mooExplicitZeta lam
            (Q.orderedMixedScalarEval probSeq E (i : ℕ) z
              (orderedMixedScalarUpdateTensor p.1 i p.2)))
        (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) :=
    Q.integrable_mooExplicitZeta_orderedMixedScalarEval
      probSeq E (i : ℕ) (orderedMixedScalarUpdateTensor p.1 i p.2) hlam
  refine (hp_int.const_mul (PB.weight p)).congr ?_
  filter_upwards with z
  congr 1
  have harg :
      (fun j : Fin 1 =>
          Q.orderedMixedScalarStepBase probSeq E i z p.1 j +
            fiberLinearIncrement (E i).basis
              (fun j β => Q.orderedMixedScalarStepCoeff probSeq E i j z β) j p)
        =
      fun _j : Fin 1 =>
        Q.orderedMixedScalarEval probSeq E (i : ℕ) z
          (orderedMixedScalarUpdateTensor p.1 i p.2) := by
    funext j
    rw [Q.orderedMixedScalarEval_update_active_eq_inactive_add_finiteLinear]
    simp [orderedMixedScalarStepBase, orderedMixedScalarStepCoeff,
      fiberLinearIncrement]
  have h0 := congrFun harg 0
  rw [← h0]
  simp [truncSmoothApprox]

/--
Target-side integrability for the ordered mixed scalar one-coordinate target
fiber.  This is the Fubini/block-replacement integrability counterpart of
`mixedFiniteGaussianZetaTarget_orderedMixedScalarStep_eq_integrable`.
-/
theorem integrable_mixedFiniteGaussianZetaTarget_orderedMixedScalarStep
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
          (fun β : NonemptyTensorPowerType Ω n =>
            gaussianMean (gaussianCoeffTargetDim (n + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
                truncSmoothApprox lam
                  (fun j : Fin 1 =>
                    Q.orderedMixedScalarStepBase probSeq E i z β j +
                      basisLinearEval
                        (fun a x => gaussianCoordBasisValue x i a)
                        (Q.orderedMixedScalarStepCoeff probSeq E i j z β) x))))
      (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
  classical
  let D := gaussianCoeffTargetDim (n + 1) m
  let PB := FiniteProbabilityMass.tensorPrefixMass probSeq n
  unfold FiniteProbabilityMass.avg
  refine integrable_finsetSum (s := Finset.univ) ?_
  intro β _hβ
  let μ := gaussianPi D
  let F : (Fin D → ℝ) → ℝ :=
    fun z => UniqueGames.mooExplicitZeta lam
      (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1) z β)
  let φ : (Fin D → ℝ) × (Fin D → ℝ) → Fin D → ℝ :=
    fun xz => GaussianCoordinateReplacement.gaussianCoordBlockReplace i xz.1 xz.2
  have hφ_meas : Measurable φ := by
    simpa [φ, D] using
      (GaussianCoordinateReplacement.measurable_gaussianCoordBlockReplace
        (n := n + 1) (m := m) i)
  have hmap : Measure.map φ (μ.prod μ) = μ := by
    simpa [φ, μ, D] using
      (GaussianCoordinateReplacement.gaussianPi_prod_map_gaussianCoordBlockReplace
        (n := n + 1) (m := m) i)
  have hF_int : Integrable F μ := by
    simpa [F, μ, D] using
      Q.integrable_mooExplicitZeta_orderedMixedScalarEval
        probSeq E ((i : ℕ) + 1) β hlam
  have hF_map_int : Integrable F (Measure.map φ (μ.prod μ)) := by
    simpa [hmap, μ, D] using hF_int
  have hcomp_int :
      Integrable (fun xz : (Fin D → ℝ) × (Fin D → ℝ) => F (φ xz))
        (μ.prod μ) :=
    hF_map_int.comp_measurable hφ_meas
  have hinter :
      Integrable
        (fun tail : Fin D → ℝ =>
          ∫ active : Fin D → ℝ, F (φ (tail, active)) ∂μ)
        μ :=
    hcomp_int.integral_prod_left
  refine (hinter.const_mul (PB.weight β)).congr ?_
  filter_upwards with tail
  congr 1
  unfold gaussianMean
  congr
  funext active
  change
    UniqueGames.mooExplicitZeta lam
        (Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
          (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active) β)
      =
    truncSmoothApprox lam
      (fun j : Fin 1 =>
        Q.orderedMixedScalarStepBase probSeq E i tail β j +
          basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a)
            (Q.orderedMixedScalarStepCoeff probSeq E i j tail β) active)
  have h0 :
      Q.orderedMixedScalarStepBase probSeq E i tail β 0 +
          basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a)
            (Q.orderedMixedScalarStepCoeff probSeq E i 0 tail β) active
        =
      Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1)
        (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active) β := by
    rw [Q.orderedMixedScalarEval_time_succ_blockReplace probSeq E tail active β i]
  rw [← h0]
  simp [truncSmoothApprox]

/--
Pointwise form of the ordered mixed source-cubic identity.  The theorem in
`Invariance.Mossel.MIST.Hybrid.ScalarCertificate` integrates this equality; the
pointwise version is useful for integrability of the mixed Taylor budget.
-/
theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMomentFiber
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1))
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ) :
    FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
        (FiniteProbabilityMass.tensorPrefixMass probSeq n)
        (probSeq i) (E i)
        (Q.orderedMixedScalarStepCoeff probSeq E i) z
      =
    (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
      (fun x : NonemptyTensorPowerType Ω n =>
        |(Q.coordinateActivePart i).orderedMixedScalarEval
          probSeq E (i : ℕ) z x| ^ (3 : ℕ)) := by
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

/-- The ordered mixed source-cubic fiber is Gaussian-integrable. -/
theorem integrable_mixedFiniteGaussianSourceCubic_orderedMixedScalarStep
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) :
    Integrable
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
          (FiniteProbabilityMass.tensorPrefixMass probSeq n)
          (probSeq i) (E i)
          (Q.orderedMixedScalarStepCoeff probSeq E i) z)
      (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
  classical
  let PB := FiniteProbabilityMass.tensorPrefixMass probSeq n
  have hright :
      Integrable
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          PB.avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |(Q.coordinateActivePart i).orderedMixedScalarEval
                probSeq E (i : ℕ) z x| ^ (3 : ℕ)))
        (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
    unfold FiniteProbabilityMass.avg
    refine integrable_finsetSum (s := Finset.univ) ?_
    intro x _hx
    let R :=
      (Q.coordinateActivePart i).orderedMixedScalarGaussianFiberModel
        probSeq E (i : ℕ) x
    have hmem : MemLp
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          R.gaussianTargetEval z)
        (3 : ENNReal)
        (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) :=
      R.memLp_gaussianTargetEval_three
    have hint :
        Integrable
          (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            ‖R.gaussianTargetEval z‖ ^ ((3 : ENNReal).toReal))
          (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) :=
      hmem.integrable_norm_rpow (by norm_num) (by simp)
    have hx_int :
        Integrable
          (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            |(Q.coordinateActivePart i).orderedMixedScalarEval
              probSeq E (i : ℕ) z x| ^ (3 : ℕ))
          (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
      refine hint.congr ?_
      filter_upwards with z
      rw [(Q.coordinateActivePart i).orderedMixedScalarGaussianFiberModel_gaussianTargetEval
        probSeq E (i : ℕ) z x]
      simp [Real.norm_eq_abs]
    exact hx_int.const_mul (PB.weight x)
  refine hright.congr ?_
  filter_upwards with z
  rw [Q.mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMomentFiber
    probSeq E i z]

/--
Each step of the ordered mixed scalar chain for `Q^{≤ d}` is bounded by the one-coordinate
influence budget `gaussianScalarZetaStepInfluenceBudget α lam d i` of `Q`, when all atoms of the
source have mass at least `α > 0` and `λ > 0`.
-/
theorem abs_orderedMixedScalarSmoothZetaMean_lowDegreePart_step_le_gaussianScalarStepBudget
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {α lam : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq t) α)
    (d : ℕ) (hlam : 0 < lam) :
    |(Q.lowDegreePart d).orderedMixedScalarSmoothZetaMean probSeq E
        ((i : ℕ) + 1) lam -
      (Q.lowDegreePart d).orderedMixedScalarSmoothZetaMean probSeq E
        (i : ℕ) lam|
      ≤ Q.gaussianScalarZetaStepInfluenceBudget α lam d i := by
  let R := Q.lowDegreePart d
  let PB := FiniteProbabilityMass.tensorPrefixMass probSeq n
  let D := gaussianCoeffTargetDim (n + 1) m
  have hsource_int :
      Integrable
        (fun z : Fin D → ℝ =>
          (PB.prod (probSeq i)).avg
            (fun p : NonemptyTensorPowerType Ω n × Ω =>
              truncSmoothApprox lam
                (fun j : Fin 1 =>
                  R.orderedMixedScalarStepBase probSeq E i z p.1 j +
                    fiberLinearIncrement (E i).basis
                      (fun j β => R.orderedMixedScalarStepCoeff probSeq E i j z β)
                      j p)))
        (gaussianPi D) := by
    simpa [R, PB, D] using
      R.integrable_mixedFiniteGaussianZetaSource_orderedMixedScalarStep
        probSeq E i hlam
  have htarget_int :
      Integrable
        (fun z : Fin D → ℝ =>
          PB.avg
            (fun β : NonemptyTensorPowerType Ω n =>
              gaussianMean (gaussianCoeffTargetDim (n + 1) m)
                (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin 1 =>
                      R.orderedMixedScalarStepBase probSeq E i z β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (R.orderedMixedScalarStepCoeff probSeq E i j z β) x))))
        (gaussianPi D) := by
    simpa [R, PB, D] using
      R.integrable_mixedFiniteGaussianZetaTarget_orderedMixedScalarStep
        probSeq E i hlam
  have hsourceBudget_int :
      Integrable
        (fun z : Fin D → ℝ =>
          (40 / lam) / 6 *
            (3 *
              FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
                PB (probSeq i) (E i)
                (R.orderedMixedScalarStepCoeff probSeq E i) z))
        (gaussianPi D) := by
    have hsourceCubic_int :
        Integrable
          (fun z : Fin D → ℝ =>
            FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
              PB (probSeq i) (E i)
              (R.orderedMixedScalarStepCoeff probSeq E i) z)
          (gaussianPi D) := by
      simpa [R, PB, D] using
        R.integrable_mixedFiniteGaussianSourceCubic_orderedMixedScalarStep
          probSeq E i
    simpa [mul_assoc] using
      (hsourceCubic_int.const_mul 3).const_mul ((40 / lam) / 6)
  have htarget_smooth_int :
      ∀ (z : Fin D → ℝ) (β : NonemptyTensorPowerType Ω n),
        Integrable
          (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            truncSmoothApprox lam
              (fun j : Fin 1 =>
                R.orderedMixedScalarStepBase probSeq E i z β j +
                  basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a)
                    (R.orderedMixedScalarStepCoeff probSeq E i j z β) x))
          (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
    intro z β
    exact
      GaussianCoordinateReplacement.integrable_truncSmoothApprox_const_add_basisLinearEval_gaussianCoordBasis
        (n := n + 1) (m := m) i hlam
        (R.orderedMixedScalarStepBase probSeq E i z β)
        (fun j => R.orderedMixedScalarStepCoeff probSeq E i j z β)
  have htarget_low_int :
      ∀ (z : Fin D → ℝ) (β : NonemptyTensorPowerType Ω n),
        Integrable
          (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam)
              (R.orderedMixedScalarStepBase probSeq E i z β)
              (fun j : Fin 1 =>
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (R.orderedMixedScalarStepCoeff probSeq E i j z β) x))
          (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
    intro z β
    exact
      GaussianCoordinateReplacement.integrable_scalarTaylor2Sum_gaussianCoordBasis
        (n := n + 1) (m := m) i (UniqueGames.mooExplicitZeta lam)
        (R.orderedMixedScalarStepBase probSeq E i z β)
        (fun j => R.orderedMixedScalarStepCoeff probSeq E i j z β)
  have htarget_cube_int :
      ∀ (z : Fin D → ℝ) (β : NonemptyTensorPowerType Ω n) (j : Fin 1),
        Integrable
          (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a)
              (R.orderedMixedScalarStepCoeff probSeq E i j z β) x| ^
                (3 : ℕ))
          (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
    intro z β j
    exact
      GaussianCoordinateReplacement.integrable_abs_basisLinearEval_gaussianCoordBasis_pow_three_of_zero
        (n := n + 1) (m := m) i
        (R.orderedMixedScalarStepCoeff probSeq E i j z β)
        (R.orderedMixedScalarStepCoeff_zero probSeq E i j z β)
  have hstep_sourceBudget :
      |FiniteProbabilityMass.mixedFiniteGaussianZetaSource
          PB (probSeq i) (E i) lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i) -
        FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
          (m := m) PB i lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i)|
      ≤
      gaussianMean D
        (fun z : Fin D → ℝ =>
          (40 / lam) / 6 *
            (3 *
              FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
                PB (probSeq i) (E i)
                (R.orderedMixedScalarStepCoeff probSeq E i) z)) := by
    simpa [R, PB, D] using
      FiniteProbabilityMass.abs_mixedFiniteGaussianZetaSource_sub_target_le_sourceBudget
        (PB := PB) (prob := probSeq i) (E i) i hlam
        (R.orderedMixedScalarStepBase probSeq E i)
        (R.orderedMixedScalarStepCoeff probSeq E i)
        (by intro j z β; exact R.orderedMixedScalarStepCoeff_zero probSeq E i j z β)
        hsource_int htarget_int hsourceBudget_int
        htarget_smooth_int htarget_low_int htarget_cube_int
  have hcubic :
      gaussianMean D
        (fun z : Fin D → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            PB (probSeq i) (E i)
            (R.orderedMixedScalarStepCoeff probSeq E i) z)
        ≤
      propBddCjAlphaFactor α d *
        (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
    simpa [R, PB, D] using
      Q.mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_lowDegreePart_le_propBddCjAlphaFactor_hypercontractive
        probSeq E i hα0 hatom d
  have hstep_budget :
      |FiniteProbabilityMass.mixedFiniteGaussianZetaSource
          PB (probSeq i) (E i) lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i) -
        FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
          (m := m) PB i lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i)|
      ≤ Q.gaussianScalarZetaStepInfluenceBudget α lam d i := by
    have hmean :
        gaussianMean D
          (fun z : Fin D → ℝ =>
            (40 / lam) / 6 *
              (3 *
                FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
                  PB (probSeq i) (E i)
                  (R.orderedMixedScalarStepCoeff probSeq E i) z))
          =
        (20 / lam) *
          gaussianMean D
            (fun z : Fin D → ℝ =>
              FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
                PB (probSeq i) (E i)
                (R.orderedMixedScalarStepCoeff probSeq E i) z) := by
      unfold gaussianMean
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_const_mul]
      ring
    calc
      |FiniteProbabilityMass.mixedFiniteGaussianZetaSource
          PB (probSeq i) (E i) lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i) -
        FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
          (m := m) PB i lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i)|
          ≤
        gaussianMean D
          (fun z : Fin D → ℝ =>
            (40 / lam) / 6 *
              (3 *
                FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
                  PB (probSeq i) (E i)
                  (R.orderedMixedScalarStepCoeff probSeq E i) z)) :=
        hstep_sourceBudget
      _ =
        (20 / lam) *
          gaussianMean D
            (fun z : Fin D → ℝ =>
              FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
                PB (probSeq i) (E i)
                (R.orderedMixedScalarStepCoeff probSeq E i) z) := hmean
      _ ≤
        (20 / lam) *
          (propBddCjAlphaFactor α d *
            (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))) := by
        exact mul_le_mul_of_nonneg_left hcubic (by positivity)
      _ = Q.gaussianScalarZetaStepInfluenceBudget α lam d i := by
        simp [gaussianScalarZetaStepInfluenceBudget]
        ring
  have hsource_eq :
      FiniteProbabilityMass.mixedFiniteGaussianZetaSource
          PB (probSeq i) (E i) lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i)
        =
      R.orderedMixedScalarSmoothZetaMean probSeq E (i : ℕ) lam := by
    simpa [R, PB] using
      R.mixedFiniteGaussianZetaSource_orderedMixedScalarStep_eq probSeq E i lam
  have htarget_eq :
      FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
          (m := m) PB i lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i)
        =
      R.orderedMixedScalarSmoothZetaMean probSeq E ((i : ℕ) + 1) lam := by
    simpa [R, PB] using
      R.mixedFiniteGaussianZetaTarget_orderedMixedScalarStep_eq_integrable
        probSeq E i hlam
  calc
    |R.orderedMixedScalarSmoothZetaMean probSeq E ((i : ℕ) + 1) lam -
      R.orderedMixedScalarSmoothZetaMean probSeq E (i : ℕ) lam|
        =
      |FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
          (m := m) PB i lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i) -
        FiniteProbabilityMass.mixedFiniteGaussianZetaSource
          PB (probSeq i) (E i) lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i)| := by
        rw [← hsource_eq, ← htarget_eq]
    _ =
      |FiniteProbabilityMass.mixedFiniteGaussianZetaSource
          PB (probSeq i) (E i) lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i) -
        FiniteProbabilityMass.mixedFiniteGaussianZetaTarget
          (m := m) PB i lam
          (R.orderedMixedScalarStepBase probSeq E i)
          (R.orderedMixedScalarStepCoeff probSeq E i)| := by
        rw [abs_sub_comm]
    _ ≤ Q.gaussianScalarZetaStepInfluenceBudget α lam d i := hstep_budget

/--
The hybrid certificate for the low-degree part of `Q`, with the step bounds supplied by
`abs_orderedMixedScalarSmoothZetaMean_lowDegreePart_step_le_gaussianScalarStepBudget` (which uses
the hypercontractive one-coordinate source-cubic estimate).
-/
def scalarSmoothZetaHybridCertificate_orderedMixed_lowDegreePart_hypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    {α lam : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq t) α)
    (d : ℕ) (hlam : 0 < lam) :
    ScalarSmoothZetaHybridCertificate Q
      (Q.scalarLowDegreeFiniteSmoothZetaMean probSeq E d lam)
      ((Q.lowDegreePart d).gaussianSmoothZetaMean lam)
      α lam d :=
  Q.scalarSmoothZetaHybridCertificate_orderedMixed_lowDegreePart
    probSeq E α lam d
    (fun i =>
      Q.abs_orderedMixedScalarSmoothZetaMean_lowDegreePart_step_le_gaussianScalarStepBudget
        probSeq E i hα0 hatom d hlam)

end MultilinearCoefficientModel

end

end Invariance.Mossel
