import Invariance.Mossel.MIST.Diagonal.SmallTruncRoute
import Invariance.Mossel.MIST.Theorem
import Invariance.Mossel.SmoothedTheorem.Parameter

/-!
# Mossel's MIST theorem by the paper's argument

`mossel_thm_MIST_paper` in `Invariance.Mossel.MIST.Theorem` states Theorem 6.3 (Majority Is
Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*, for a fixed
prefix length `N` chosen before `τ`, and proves it by a finite-prefix variance-collapse argument.
This file follows the paper's own argument instead:

* choose the Bonami smoothing parameter from the SVD/max-correlation smoothing step (Lemma 6.1);
* use the canonical diagonal Gaussian coefficient joint law and Borell's theorem;
* reduce the conclusion to a Gaussian `ζ` truncation estimate for the Bonami-smoothed
  coefficient targets.

The main theorems below take as hypothesis the analytic estimate that the paper obtains from its
Theorem 4.2: the Gaussian coefficient clamp-error estimate, either in the small-`ζ` form
`MistPaperDiagonalGaussianSmallTruncTransfer` or in the power-law form
`MistPaperDiagonalGaussianZetaPowerTransfer`.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble
open ForMathlib

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
A uniform version of Mossel's Lemma 6.1 after the finite SVD diagonalization: one Bonami
parameter `γ`, depending only on `ρ` and `ε`, bounds the product-smoothing error of every bounded
pair `(f, g)`.

The basic post-SVD smoothing theorem chooses `γ` for a fixed pair `(f, g)`, but its proof uses
only `ρ` and `ε`. The proof of Theorem 6.3 needs this uniformity: choose `γ` once, then choose
the influence threshold `τ`.
-/
theorem exists_gamma_forall_pairBonamiProductSmoothingError_of_finiteSVD
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
          PairBonamiProductSmoothingError PXY
            (fun i : ℕ => marginalLeft (PXY i))
            (fun i : ℕ => marginalRight (PXY i))
            N γ ε f g := by
  let β : ℝ := min (ε / 4) (1 / 4)
  have hβ0 : 0 < β := by
    dsimp [β]
    exact lt_min (by positivity) (by norm_num)
  have hβnonneg : 0 ≤ β := hβ0.le
  have hβ1 : β ≤ 1 := by
    have hβquarter : β ≤ 1 / 4 := by
      dsimp [β]
      exact min_le_right _ _
    linarith
  have htwoβ_le : 2 * β ≤ ε / 2 := by
    have hβ_le_eps_quarter : β ≤ ε / 4 := by
      dsimp [β]
      exact min_le_left _ _
    linarith
  rcases
      MultilinearCoefficientModel.exists_nat_pow_le_of_lt_one
        hρ0 hρ1 hβ0 with
    ⟨D, hDpos, hρD⟩
  let θ : ℝ := 1 - β / (D : ℝ)
  have hθ :=
    MultilinearCoefficientModel.one_sub_smoothingTheta_pow_le
      (ε := β) (D := D) hβ0 hβ1 hDpos
  have hθ0 : 0 ≤ θ := hθ.1
  have hθlt : θ < 1 := hθ.2.1
  have hθle : θ ≤ 1 := hθ.2.2.1
  have hθD : 1 - θ ^ D ≤ β := hθ.2.2.2
  have hθpos : 0 < θ := by
    have hDreal : 0 < (D : ℝ) := Nat.cast_pos.mpr hDpos
    have hDone : (1 : ℝ) ≤ D := by
      exact_mod_cast (Nat.succ_le_of_lt hDpos)
    have hdiv_le_beta : β / (D : ℝ) ≤ β := by
      rw [div_le_iff₀ hDreal]
      nlinarith [mul_le_mul_of_nonneg_left hDone hβ0.le]
    have hβquarter : β ≤ 1 / 4 := by
      dsimp [β]
      exact min_le_right _ _
    dsimp [θ]
    linarith
  let γ : ℝ := 1 - θ
  have hγ0 : 0 < γ := by
    dsimp [γ]
    linarith
  have hγ1 : γ < 1 := by
    dsimp [γ]
    linarith
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro f g hfg
  let EXsvd : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m :=
    fun i : ℕ =>
      (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i))
  let EYsvd : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m :=
    fun i : ℕ =>
      (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i))
  let Pmodel := pairLeftSourceModel EXsvd N f
  let Qmodel := pairRightSourceModel EYsvd N g
  let W : MultiIndex (N + 1) m → ℝ :=
    pairTensorPrefixMultiIndexWeight
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i)) N
  have Hlaw :
      PairBonamiWeightedDiagonalProductLaw PXY
        (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i))
        EXsvd EYsvd
        N ρ W f g :=
    by
      simpa [EXsvd, EYsvd, W] using
        pairBonamiWeightedDiagonalProductLaw_of_finiteSVD
          PXY EX EY hρ0 hmax f g
  have hPvar : Pmodel.variance ≤ 1 := by
    have hquarter :
        Pmodel.variance ≤ 1 / 4 :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        EXsvd N f hfg.1
    linarith
  have hQvar : Qmodel.variance ≤ 1 := by
    have hquarter :
        Qmodel.variance ≤ 1 / 4 :=
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        EYsvd N g hfg.2
    linarith
  have hnoise :
      |MultilinearCoefficientModel.diagonalCenteredBilinear Pmodel Qmodel W -
        MultilinearCoefficientModel.diagonalCenteredBilinear
          (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) W|
        ≤ 2 * β := by
    have hγθ : 1 - γ = θ := by
      dsimp [γ]
      ring
    rw [hγθ]
    exact
      MultilinearCoefficientModel.abs_diagonalCenteredBilinear_sub_noise_noise_le_of_weightBound_cutoff
        Pmodel Qmodel W hβnonneg hρ0 hρ1.le hθ0 hθle hρD hθD
        hPvar hQvar Hlaw.weightBound
  have hmain :
      |pairBonamiRawProductAvg PXY N f g -
        pairBonamiSmoothedProductAvg PXY
          (fun i : ℕ => marginalLeft (PXY i))
          (fun i : ℕ => marginalRight (PXY i)) N γ f g| ≤ ε / 2 := by
    calc
      |pairBonamiRawProductAvg PXY N f g -
          pairBonamiSmoothedProductAvg PXY
            (fun i : ℕ => marginalLeft (PXY i))
            (fun i : ℕ => marginalRight (PXY i)) N γ f g|
          =
        |pairBonamiWeightedDiagonalRawProductForm
            EXsvd EYsvd
            N W f g -
          pairBonamiWeightedDiagonalSmoothedProductForm
            EXsvd EYsvd
            N W γ f g| := by
            rw [Hlaw.raw, Hlaw.smoothed γ]
      _ =
        |MultilinearCoefficientModel.diagonalCenteredBilinear Pmodel Qmodel W -
          MultilinearCoefficientModel.diagonalCenteredBilinear
            (Pmodel.noise (1 - γ)) (Qmodel.noise (1 - γ)) W| := by
            simp [pairBonamiWeightedDiagonalRawProductForm,
              pairBonamiWeightedDiagonalSmoothedProductForm, pairBonamiMeanProduct,
              Pmodel, Qmodel]
      _ ≤ 2 * β := hnoise
      _ ≤ ε / 2 := htwoβ_le
  simpa [PairBonamiProductSmoothingError] using hmain

/--
The two-sided two-function conclusion of Mossel's Theorem 6.3 for a fixed Bonami parameter `γ`,
by the diagonal Gaussian coefficient argument.

This is the version of
`exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_diagonalGaussianCoefficientSmallTrunc`
without the existential: the caller supplies the Bonami smoothing error for the chosen `γ`, and
the proof performs the same SVD, diagonal-Gaussian and Borell transfer.
-/
theorem pairTwoFunctionTwoSided_of_finiteSVD_fixedGamma_and_diagonalGaussianCoefficientSmallTrunc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε γ ζ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε : 0 < ε)
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hsmooth :
      PairBonamiProductSmoothingError PXY
        (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i)) N γ ε f g)
    (hζlin : ζ ≤ ε / 4)
    (hζquad : ζ ≤ (ε / 16) ^ (2 : ℕ))
    (htrunc :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget
            (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
            (pairBonamiSmoothedLeft
              (fun i : ℕ => marginalLeft (PXY i)) N γ f))
          (gaussianCoefficientScalarTarget
            (pairSVDRightChangedEnsembleSeq PXY EX EY) N
            (pairBonamiSmoothedRight
              (fun i : ℕ => marginalRight (PXY i)) N γ g))
        ≤ ζ) :
    stabThrMin₂ ρ
        ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
        ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
      ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
    pairAvg (pairTensorPrefixMass PXY N) f g
      ≤
        stabThrMax₂ ρ
          ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
          ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  let EXsvd := pairSVDLeftChangedEnsembleSeq PXY EX EY
  let EYsvd := pairSVDRightChangedEnsembleSeq PXY EX EY
  let w := pairSVDWeightSeq PXY EX EY
  let θ : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ :=
    gaussianCoeffDiagonalTheta w N
  let joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)) :=
    diagonalGaussianProductJoint (gaussianCoeffTargetDim (N + 1) m) θ
  let C :
      EuclideanFin (gaussianCoeffTargetDim (N + 1) m) →ₗ[ℝ]
        EuclideanFin (gaussianCoeffTargetDim (N + 1) m) :=
    diagonalEuclideanLinearMap (n := gaussianCoeffTargetDim (N + 1) m) θ
  have Hdiag : PairCoordinateDiagonalBasis PXY EXsvd EYsvd w := by
    change PairCoordinateDiagonalBasis PXY
      (fun i : ℕ =>
        (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ =>
        (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i))
    exact pairCoordinateDiagonalBasis_finiteSVD PXY EX EY
  have hw_zero : ∀ i : ℕ, w i 0 = 1 := Hdiag.weight_zero
  have hθabs :
      ∀ r : Fin (gaussianCoeffTargetDim (N + 1) m), |θ r| ≤ ρ := by
    simpa [θ] using
      abs_gaussianCoeffDiagonalTheta_le w N hρ.1.le
        (Hdiag.abs_weight_nonzero_le_of_maxCorrelationAtMost hmax)
  have hθsq :
      ∀ r : Fin (gaussianCoeffTargetDim (N + 1) m),
        θ r ^ (2 : ℕ) ≤ 1 := by
    exact sq_le_one_of_abs_le_rho
      (n := gaussianCoeffTargetDim (N + 1) m)
      (θ := θ) ⟨hρ.1.le, hρ.2.le⟩ hθabs
  have hC :
      ∀ x : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
        ‖C x‖ ≤ ρ * ‖x‖ := by
    simpa [C] using
      diagonalEuclideanLinearMap_norm_le_of_abs_le
        (n := gaussianCoeffTargetDim (N + 1) m)
        (θ := θ) hρ.1.le hθabs
  let smoothedF : NonemptyTensorPowerType X N → ℝ :=
    pairBonamiSmoothedLeft (fun i : ℕ => marginalLeft (PXY i)) N γ f
  let smoothedG : NonemptyTensorPowerType Y N → ℝ :=
    pairBonamiSmoothedRight (fun i : ℕ => marginalRight (PXY i)) N γ g
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsmoothedF :
      ∀ x : NonemptyTensorPowerType X N,
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1 := by
    simpa [smoothedF, pairBonamiSmoothedLeft]
      using
        FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
          (η := 1 - γ) hη0 hη1 N
          (fun i : ℕ => marginalLeft (PXY i))
          (fun x : NonemptyTensorPowerType X N => f x) hfg.1
  have hsmoothedG :
      ∀ y : NonemptyTensorPowerType Y N,
        0 ≤ smoothedG y ∧ smoothedG y ≤ 1 := by
    simpa [smoothedG, pairBonamiSmoothedRight]
      using
        FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
          (η := 1 - γ) hη0 hη1 N
          (fun i : ℕ => marginalRight (PXY i))
          (fun y : NonemptyTensorPowerType Y N => g y) hfg.2
  have hmeanF :
      (marginalLeft (pairTensorPrefixMass PXY N)).avg smoothedF =
        (marginalLeft (pairTensorPrefixMass PXY N)).avg f := by
    simpa [smoothedF] using
      FiniteProbabilityMass.avg_pairBonamiSmoothedLeft_eq_marginalLeft_avg
        PXY N γ f
  have hmeanG :
      (marginalRight (pairTensorPrefixMass PXY N)).avg smoothedG =
        (marginalRight (pairTensorPrefixMass PXY N)).avg g := by
    simpa [smoothedG] using
      FiniteProbabilityMass.avg_pairBonamiSmoothedRight_eq_marginalRight_avg
        PXY N γ g
  have hsmoothProduct :
      |pairAvg (pairTensorPrefixMass PXY N) f g -
          pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG|
        ≤ ε / 2 := by
    simpa [smoothedF, smoothedG, PairBonamiProductSmoothingError,
      pairBonamiRawProductAvg, pairBonamiSmoothedProductAvg]
      using hsmooth
  have hGaussian : IsGaussian joint := by
    exact isGaussian_diagonalGaussianProductJoint
      (n := gaussianCoeffTargetDim (N + 1) m) θ
  have hprob : IsProbabilityMeasure joint := by infer_instance
  have : IsProbabilityMeasure joint := hprob
  have hfst :
      joint.map Prod.fst =
        gaussianPi (gaussianCoeffTargetDim (N + 1) m) := by
    simpa [joint] using
      diagonalGaussianProductJoint_map_fst
        (n := gaussianCoeffTargetDim (N + 1) m) θ
  have hsnd :
      joint.map Prod.snd =
        gaussianPi (gaussianCoeffTargetDim (N + 1) m) := by
    simpa [joint] using
      diagonalGaussianProductJoint_map_snd
        (n := gaussianCoeffTargetDim (N + 1) m) θ hθsq
  have hLR :
      ∀ u v : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
        covarianceBilinDual joint
            (leftProductDual
              (F := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
              (euclideanLinearFormDual u))
            (rightProductDual
              (E := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
              (euclideanLinearFormDual v)) =
          inner ℝ u (C v) := by
    intro u v
    simpa [joint, C] using
      covarianceBilinDual_diagonalGaussianProductJoint_left_right
        (n := gaussianCoeffTargetDim (N + 1) m) θ hθsq u v
  have hraw_eq :
      pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG =
        rectangularGaussianCoefficientTargetRawProduct PXY EXsvd EYsvd joint
          smoothedF smoothedG := by
    have h :=
      pairBonamiSmoothedProductAvg_eq_rectangularGaussianCoefficientTargetRawProduct_canonicalDiagonal
        PXY EXsvd EYsvd w hw_zero Hdiag N γ f g
    simpa [joint, θ, smoothedF, smoothedG, pairBonamiSmoothedProductAvg,
      pairBonamiRawProductAvg, FiniteProbabilityMass.pairAvg] using h
  have hupperRaw :
      |pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG -
          rectangularGaussianCoefficientTargetRawProduct PXY EXsvd EYsvd joint
            smoothedF smoothedG|
        ≤ 0 := by
    rw [hraw_eq]
    simp
  have hupperProduct :
      |pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG -
          rectangularGaussianClampedTargetProduct joint
            (gaussianCoefficientScalarTarget EXsvd N smoothedF)
            (gaussianCoefficientScalarTarget EYsvd N smoothedG)|
        ≤ ζ + 2 * Real.sqrt ζ := by
    simpa [EXsvd, EYsvd, smoothedF, smoothedG] using
      abs_sub_rectangularGaussianCoefficientClampedTarget_le_of_rawProduct_and_pairTruncMean
        PXY EXsvd EYsvd joint hfst hsnd smoothedF smoothedG hupperRaw
        (by simpa [EXsvd, EYsvd, smoothedF, smoothedG] using htrunc)
  have hlowerRaw :
      |(pairTensorPrefixMass PXY N).avg
          (fun z => smoothedF z.1 * (1 - smoothedG z.2)) -
          rectangularGaussianCoefficientTargetRawProduct PXY EXsvd EYsvd joint
            smoothedF
            (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)|
        ≤ 0 := by
    exact
      abs_lowerComplementRawProduct_sub_of_upperRawProduct
        PXY EXsvd EYsvd joint hfst hsnd smoothedF smoothedG hupperRaw
  have hlowerTrunc :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget EXsvd N smoothedF)
          (gaussianCoefficientScalarTarget
            EYsvd N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y))
        ≤ ζ := by
    rw [rectangularGaussianPairTargetTruncMean_coefficient_one_sub_right]
    simpa [EXsvd, EYsvd, smoothedF, smoothedG] using htrunc
  have hlowerProduct :
      |(pairTensorPrefixMass PXY N).avg
          (fun z => smoothedF z.1 * (1 - smoothedG z.2)) -
          rectangularGaussianClampedTargetProduct joint
            (gaussianCoefficientScalarTarget EXsvd N smoothedF)
            (gaussianCoefficientScalarTarget
              EYsvd N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y))|
        ≤ ζ + 2 * Real.sqrt ζ := by
    simpa [EXsvd, EYsvd, smoothedF, smoothedG] using
      abs_sub_rectangularGaussianCoefficientClampedTarget_le_of_rawProduct_and_pairTruncMean
        PXY EXsvd EYsvd joint hfst hsnd smoothedF
        (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)
        hlowerRaw hlowerTrunc
  have hbudget :
      truncReplacementTransferError (ζ + 2 * Real.sqrt ζ) 0 0 ζ ≤ ε / 2 :=
    truncReplacementTransferError_le_of_diagonalRawSmallZeta
      (ε := ε) (ζ := ζ) hε.le hζlin hζquad
  have : IsGaussian joint := hGaussian
  exact
    Invariance.Mossel.FiniteProbabilityMass.pairTwoFunctionTwoSided_of_smoothing_and_rectangularGaussianCoefficientTargetTruncBounds
      PXY EXsvd EYsvd hρ hC joint hfst hsnd hLR
      f smoothedF g smoothedG hsmoothedF hsmoothedG hmeanF hmeanG
      hsmoothProduct hbudget hbudget
      hupperProduct
      (by simpa [EXsvd, EYsvd, smoothedF, smoothedG] using htrunc)
      hlowerProduct
      hlowerTrunc

/--
The Gaussian target-side estimate of Mossel's Theorem 6.3 in small-`ζ` form, used as a hypothesis.

It asserts: for every Bonami parameter `0 < γ < 1` there is a threshold `0 < τ < 1/2` such that
every pair `f, g` with values in `[0, 1]` and low-degree influences below `τ` has
`rectangularGaussianPairTargetTruncMean ≤ ζ` for some `ζ ≤ ε/4` with `ζ ≤ (ε/16)^2`, where the
targets are the canonical diagonal Gaussian coefficient targets of the Bonami-smoothed functions
(as in `Invariance.Mossel.MIST.Diagonal.SmallTruncRoute`).
-/
def MistPaperDiagonalGaussianSmallTruncTransfer
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α ε : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
          ∃ ζ : ℝ,
            ζ ≤ ε / 4 ∧
            ζ ≤ (ε / 16) ^ (2 : ℕ) ∧
            rectangularGaussianPairTargetTruncMean
                (gaussianCoefficientScalarTarget
                  (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedLeft
                    (fun i : ℕ => marginalLeft (PXY i)) N γ f))
                (gaussianCoefficientScalarTarget
                  (pairSVDRightChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedRight
                    (fun i : ℕ => marginalRight (PXY i)) N γ g))
              ≤ ζ

/--
The threshold at which the power law `C τ^(cγ/log(1/α))` fits both budgets of the diagonal
Gaussian `ζ` transfer: the minimum of `1/4` and the thresholds for the linear budget `ε/4` and the
quadratic budget `(ε/16)^2` needed by the final truncation-to-product transfer.
-/
def mistPaperDiagonalGaussianZetaTauThreshold
    (α ε γ c C : ℝ) : ℝ :=
  min (1 / 4)
    (min (((ε / 4) / C) ^ (Real.log (1 / α) / (c * γ)))
      ((((ε / 16) ^ (2 : ℕ)) / C) ^
        (Real.log (1 / α) / (c * γ))))

/--
Basic positivity and projection facts for
`mistPaperDiagonalGaussianZetaTauThreshold`.
-/
theorem mistPaperDiagonalGaussianZetaTauThreshold_spec
    {α ε γ c C : ℝ}
    (hε : 0 < ε) (hC : 0 < C) :
    0 < mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C ∧
      mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C < 1 / 2 ∧
      mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C
        ≤ (((ε / 4) / C) ^ (Real.log (1 / α) / (c * γ))) ∧
      mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C
        ≤ ((((ε / 16) ^ (2 : ℕ)) / C) ^
          (Real.log (1 / α) / (c * γ))) := by
  let tLin : ℝ := (((ε / 4) / C) ^ (Real.log (1 / α) / (c * γ)))
  let tQuad : ℝ :=
    ((((ε / 16) ^ (2 : ℕ)) / C) ^
      (Real.log (1 / α) / (c * γ)))
  have htLin_pos : 0 < tLin := by
    dsimp [tLin]
    positivity
  have htQuad_pos : 0 < tQuad := by
    dsimp [tQuad]
    positivity
  have hthreshold_eq :
      mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C =
        min (1 / 4) (min tLin tQuad) := by
    rfl
  have hpos :
      0 < mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C := by
    rw [hthreshold_eq]
    exact lt_min (by norm_num) (lt_min htLin_pos htQuad_pos)
  have hhalf :
      mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C < 1 / 2 := by
    have hle_quarter :
        mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C ≤ 1 / 4 := by
      rw [hthreshold_eq]
      exact min_le_left _ _
    linarith
  have hlin :
      mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C ≤
        (((ε / 4) / C) ^ (Real.log (1 / α) / (c * γ))) := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hquad :
      mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C ≤
        ((((ε / 16) ^ (2 : ℕ)) / C) ^
          (Real.log (1 / α) / (c * γ))) := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨hpos, hhalf, hlin, hquad⟩

/--
The Gaussian target-side estimate of Mossel's Theorem 6.3 in power-law form, used as a hypothesis.

It asserts: for every Bonami parameter `0 < γ < 1` there are `c, C > 0` such that for every
`0 < τ < 1/2` and every pair `f, g` with values in `[0, 1]` and low-degree influences below `τ`,
the Gaussian coefficient truncation mean of the Bonami-smoothed targets is at most
`C * τ^(cγ/K)`, with `K = log(1/α)`.
-/
def MistPaperDiagonalGaussianZetaPowerTransfer
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
            rectangularGaussianPairTargetTruncMean
                (gaussianCoefficientScalarTarget
                  (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedLeft
                    (fun i : ℕ => marginalLeft (PXY i)) N γ f))
                (gaussianCoefficientScalarTarget
                  (pairSVDRightChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedRight
                    (fun i : ℕ => marginalRight (PXY i)) N γ g))
              ≤ C * τ ^ (c * γ / Real.log (1 / α))

/--
The power-law truncation estimate `MistPaperDiagonalGaussianZetaPowerTransfer` implies the
small-`ζ` form `MistPaperDiagonalGaussianSmallTruncTransfer`, for `0 < α ≤ 1/2` and `ε > 0`.
-/
theorem mistPaperDiagonalGaussianSmallTruncTransfer_of_zetaPowerTransfer
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ε : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hε : 0 < ε)
    (hpower :
      MistPaperDiagonalGaussianZetaPowerTransfer PXY EX EY N α) :
    MistPaperDiagonalGaussianSmallTruncTransfer PXY EX EY N α ε := by
  intro γ hγ0 hγ1
  rcases hpower γ hγ0 hγ1 with ⟨c, C, hc, hC, htruncPower⟩
  let τ : ℝ := mistPaperDiagonalGaussianZetaTauThreshold α ε γ c C
  have hτspec :
      0 < τ ∧ τ < 1 / 2 ∧
        τ ≤ (((ε / 4) / C) ^ (Real.log (1 / α) / (c * γ))) ∧
        τ ≤ ((((ε / 16) ^ (2 : ℕ)) / C) ^
          (Real.log (1 / α) / (c * γ))) := by
    simpa [τ] using
      mistPaperDiagonalGaussianZetaTauThreshold_spec
        (α := α) (ε := ε) (γ := γ) (c := c) (C := C) hε hC
  have hK : 0 < Real.log (1 / α) := by
    have htwo_le_inv : (2 : ℝ) ≤ 1 / α := by
      rw [le_div_iff₀ hα0]
      nlinarith
    have hone_lt_inv : (1 : ℝ) < 1 / α := by
      nlinarith
    exact Real.log_pos hone_lt_inv
  refine ⟨τ, hτspec.1, hτspec.2.1, ?_⟩
  intro f g hfg hInf
  let ζ : ℝ := C * τ ^ (c * γ / Real.log (1 / α))
  have hζlin : ζ ≤ ε / 4 := by
    dsimp [ζ]
    exact
      smoothedPowerLaw_error_le hc hC hγ0 hK
        (by positivity : 0 < ε / 4) hτspec.1.le hτspec.2.2.1
  have hζquad : ζ ≤ (ε / 16) ^ (2 : ℕ) := by
    dsimp [ζ]
    exact
      smoothedPowerLaw_error_le hc hC hγ0 hK
        (by positivity : 0 < (ε / 16) ^ (2 : ℕ))
        hτspec.1.le hτspec.2.2.2
  have htrunc :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget
            (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
            (pairBonamiSmoothedLeft
              (fun i : ℕ => marginalLeft (PXY i)) N γ f))
          (gaussianCoefficientScalarTarget
            (pairSVDRightChangedEnsembleSeq PXY EX EY) N
            (pairBonamiSmoothedRight
              (fun i : ℕ => marginalRight (PXY i)) N γ g))
        ≤ ζ := by
    dsimp [ζ]
    exact htruncPower τ hτspec.1 hτspec.2.1 f g hfg hInf
  exact ⟨ζ, hζlin, hζquad, htrunc⟩

/--
Mossel's Theorem 6.3, by the paper's argument, for `0 < ρ < 1` and `ε > 0`.

If every coordinate of `PXY` has maximal correlation at most `ρ` and the small-`ζ` Gaussian
estimate `MistPaperDiagonalGaussianSmallTruncTransfer` holds, there is `0 < τ < 1/2` such that every
pair `f, g` with values in `[0, 1]` and low-degree influences below `τ` satisfies the two-sided
conclusion `MistPaperTwoFunctionConclusion`. Unlike `mossel_thm_MIST_paper`, the proof uses the
diagonal Gaussian coefficient argument rather than finite-prefix variance collapse.
-/
theorem mossel_thm_MIST_paper_from_diagonalGaussianSmallTrunc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hsmall :
      MistPaperDiagonalGaussianSmallTruncTransfer PXY EX EY N α ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  rcases exists_gamma_forall_pairBonamiProductSmoothingError_of_finiteSVD
      PXY EX EY hρ.1.le hρ.2 hmax hε with
    ⟨γ, hγ0, hγ1, hsmoothAll⟩
  rcases hsmall γ hγ0 hγ1 with
    ⟨τ, hτ0, hτhalf, hτsmall⟩
  refine ⟨τ, hτ0, hτhalf, ?_⟩
  intro f g hfg hInf
  rcases hτsmall f g hfg hInf with
    ⟨ζ, hζlin, hζquad, hζ⟩
  have hsmooth := hsmoothAll f g hfg
  exact
    pairTwoFunctionTwoSided_of_finiteSVD_fixedGamma_and_diagonalGaussianCoefficientSmallTrunc
      PXY EX EY hρ hmax hε hγ0 hγ1 f g hfg hsmooth hζlin hζquad hζ

/--
Mossel's Theorem 6.3 from the power-law Gaussian estimate
`MistPaperDiagonalGaussianZetaPowerTransfer`, for `0 < α ≤ 1/2`, `0 < ρ < 1` and `ε > 0`.

The argument is that of `mossel_thm_MIST_paper_from_diagonalGaussianSmallTrunc`, with the analytic
hypothesis in the `τ^{Ω(γ / log(1/α))}` form used in the paper.
-/
theorem mossel_thm_MIST_paper_from_diagonalGaussianZetaPowerTransfer
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ρ ε : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hpower :
      MistPaperDiagonalGaussianZetaPowerTransfer PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_diagonalGaussianSmallTrunc
      PXY EX EY hρ hε hmax
      (mistPaperDiagonalGaussianSmallTruncTransfer_of_zetaPowerTransfer
        PXY EX EY hα0 hαhalf hε hpower)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
