import Invariance.Mossel.MIST.FaithfulRoute
import Invariance.Mossel.MIST.VectorInputs
import Invariance.Mossel.MIST.Cutoff
import Invariance.Mossel.MIST.Zeta.Approximation
import Invariance.Mossel.MIST.Zeta.Power
import Invariance.Mossel.MIST.Target.LowHighTail
import Invariance.Mossel.MIST.VectorTail
import Invariance.Mossel.Multilinear.HighInfluenceSet

/-!
# Vector form of the Gaussian `ζ` estimate for Mossel's MIST theorem

The proof of Theorem 6.3 (Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for noise
correlation of functions*, in `Invariance.Mossel.MIST.FaithfulRoute` reduces the last analytic
step to a rectangular Gaussian clamp-error estimate for the two SVD-changed scalar coefficient
targets. The invariance principle (the paper's Theorem 4.1, called CJ in Lean names) and the
smoothed theorem, however, are stated for one vector-valued coefficient model.

This file defines the SVD-changed two-coordinate vector model, proves that its Gaussian
`ζ = trunc` mean equals the rectangular scalar-pair quantity used in
`Invariance.Mossel.MIST.FaithfulRoute`, and derives Theorem 6.3 from each of the full,
low-degree and smooth low-degree forms of the vector estimate. Each later form implies the
earlier ones and is closer to what the invariance principle gives.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
The Bonami-smoothed two-coordinate coefficient model after the coordinatewise finite SVD basis
change in the proof of Mossel's Theorem 6.3: its first coordinate is the left source model of the
smoothed `f`, its second the right source model of the smoothed `g`.
-/
def mistPaperSVDChangedSmoothedTwoCoordModel
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    VectorMultilinearCoefficientModel (N + 1) m 2 :=
  VectorMultilinearCoefficientModel.twoCoord
    (pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f))
    (pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g))

/--
The Gaussian `ζ` mean `E[trunc(Q(Z))]` of the SVD-changed Bonami-smoothed two-coordinate model
`Q = mistPaperSVDChangedSmoothedTwoCoordModel`, for a standard Gaussian vector `Z`.
-/
def mistPaperSVDChangedGaussianZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim (N + 1) m)
    (fun z : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ =>
      trunc
        ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).gaussianTargetEval z))

/--
The Gaussian `ζ` mean of the degree-`≤ d` part of the SVD-changed Bonami-smoothed two-coordinate
model.
-/
def mistPaperSVDChangedLowDegreeGaussianZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (d : ℕ) : ℝ :=
  VectorMultilinearCoefficientModel.gaussianZetaMean
    ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)

/--
The coefficient variance above degree `d` of the SVD-changed Bonami-smoothed two-coordinate model.
-/
def mistPaperSVDChangedHighDegreeVariance
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (d : ℕ) : ℝ :=
  (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).highDegreeVariance d

/--
The vector Gaussian `ζ` mean equals the rectangular scalar-pair truncation mean used in
`Invariance.Mossel.MIST.FaithfulRoute`.
-/
theorem mistPaperSVDChangedGaussianZetaMean_eq_rectangularTruncMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g =
      rectangularGaussianPairTargetTruncMean
        (gaussianCoefficientScalarTarget
          (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedLeft
            (fun i : ℕ => marginalLeft (PXY i)) N γ f))
        (gaussianCoefficientScalarTarget
          (pairSVDRightChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedRight
            (fun i : ℕ => marginalRight (PXY i)) N γ g)) := by
  unfold mistPaperSVDChangedGaussianZetaMean
    mistPaperSVDChangedSmoothedTwoCoordModel
  rw [show paperLeftMarginalSeq PXY =
      (fun i : ℕ => marginalLeft (PXY i)) by rfl]
  rw [show paperRightMarginalSeq PXY =
      (fun i : ℕ => marginalRight (PXY i)) by rfl]
  simp only [pairLeftSourceModel, pairRightSourceModel]
  exact
    gaussianMean_trunc_twoCoord_pairCoefficientModels_eq_rectangularTruncMean
      (PXY := PXY)
      (EX := pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (EY := pairSVDRightChangedEnsembleSeq PXY EX EY)
      (f := pairBonamiSmoothedLeft
        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
      (g := pairBonamiSmoothedRight
        (fun i : ℕ => marginalRight (PXY i)) N γ g)

/--
For the SVD-changed two-coordinate target of Mossel's Theorem 6.3, replacing the nonsmooth
Gaussian `ζ` target by the smoothed `ζ_λ` target changes it by at most `12 λ^2`.
-/
theorem abs_mistPaperSVDChangedGaussianZetaMean_sub_gaussianSmoothZetaMean_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    |mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g -
      (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).gaussianSmoothZetaMean
        lam|
      ≤ 12 * lam ^ (2 : ℕ) := by
  have h :=
    VectorMultilinearCoefficientModel.abs_gaussianZetaMean_sub_gaussianSmoothZetaMean_le
      (Q := mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g)
      (lam := lam) hlam
  have hconst :
      6 * ((2 : ℕ) : ℝ) * lam ^ (2 : ℕ) = 12 * lam ^ (2 : ℕ) := by
    ring
  rw [hconst] at h
  simpa [mistPaperSVDChangedGaussianZetaMean,
    VectorMultilinearCoefficientModel.gaussianZetaMean] using h

/--
The full SVD-changed Gaussian `ζ` target is controlled by the low-degree
Gaussian `ζ` target plus the high-degree coefficient variance.  Unlike the
finite-source tail estimate, this Gaussian target estimate does not assume
that the full Gaussian value is `[0,1]`-valued.
-/
theorem mistPaperSVDChangedGaussianZetaMean_le_two_lowDegree_add_two_highDegreeVariance
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (d : ℕ) :
    mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g
      ≤
    2 * mistPaperSVDChangedLowDegreeGaussianZetaMean PXY EX EY γ f g d +
      2 * mistPaperSVDChangedHighDegreeVariance PXY EX EY γ f g d := by
  have h :=
    VectorMultilinearCoefficientModel.gaussianZetaMean_le_two_lowDegree_gaussianZetaMean_add_two_highDegreeVariance
      (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g) d
  simpa [mistPaperSVDChangedGaussianZetaMean,
    mistPaperSVDChangedLowDegreeGaussianZetaMean,
    mistPaperSVDChangedHighDegreeVariance,
    VectorMultilinearCoefficientModel.gaussianZetaMean] using h

/--
The high-degree variance term in the SVD-changed Bonami-smoothed pair has the
paper's exponential tail scale.
-/
theorem mistPaperSVDChangedHighDegreeVariance_le_exp_of_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (d : ℕ) :
    mistPaperSVDChangedHighDegreeVariance PXY EX EY γ f g d
      ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  change
    (mistPaperSmoothedTwoCoordModel PXY
      (pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (pairSVDRightChangedEnsembleSeq PXY EX EY) γ f g).highDegreeVariance d
      ≤ (Real.exp (-γ * d)) ^ (2 : ℕ)
  exact
    twoCoord_smoothedPairSourceModels_highDegreeVariance_le_exp_of_mem_Icc
      (PXY := PXY)
      (EX := pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (EY := pairSVDRightChangedEnsembleSeq PXY EX EY)
      (γ := γ) hγ0 hγ1 f g hfg d

/--
The full Gaussian `ζ` mean of the SVD-changed Bonami-smoothed pair is at most twice its
low-degree `ζ` mean plus twice the high-degree tail, with the tail bounded by `exp(-γ d)^2`.
-/
theorem mistPaperSVDChangedGaussianZetaMean_le_two_lowDegree_add_two_expTail
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (d : ℕ) :
    mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g
      ≤
    2 * mistPaperSVDChangedLowDegreeGaussianZetaMean PXY EX EY γ f g d +
      2 * (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  have hbase :=
    mistPaperSVDChangedGaussianZetaMean_le_two_lowDegree_add_two_highDegreeVariance
      PXY EX EY γ f g d
  have htail :=
    mistPaperSVDChangedHighDegreeVariance_le_exp_of_mem_Icc
      PXY EX EY hγ0 hγ1 f g hfg d
  nlinarith

/--
If the paper low-influence hypothesis is stated in the SVD-changed bases, then
the SVD-changed smoothed two-coordinate model has the corresponding vector
low-influence bound.
-/
theorem mistPaperSVDChangedSmoothedTwoCoordModel_lowDegreeInfluence_le_two_mul
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α τ γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (H : MistPaperLowDegreeInfluence PXY
      (pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (pairSVDRightChangedEnsembleSeq PXY EX EY) N α τ f g)
    (i : Fin (N + 1)) :
    (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence
        (mistPaperLowDegreeCutoff α τ) i
      ≤ 2 * τ := by
  change
    (mistPaperSmoothedTwoCoordModel PXY
      (pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (pairSVDRightChangedEnsembleSeq PXY EX EY) γ f g).lowDegreeInfluence
        (mistPaperLowDegreeCutoff α τ) i
      ≤ 2 * τ
  exact
    twoCoord_smoothedPairSourceModels_lowDegreeInfluence_le_two_mul_of_mistPaper
      (PXY := PXY)
      (EX := pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (EY := pairSVDRightChangedEnsembleSeq PXY EX EY)
      (α := α) (τ := τ) (γ := γ)
      hγ0 hγ1 f g H i

/--
The same SVD-changed vector low-influence bound at the smoothed-theorem degree
`⌊c log(1/τ)/log(1/α)⌋`, obtained from the displayed paper cutoff.
-/
theorem mistPaperSVDChangedSmoothedTwoCoordModel_smoothedDegree_lowDegreeInfluence_le_two_mul
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α τ γ c : ℝ}
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2)
    (hc : c ≤ (Real.log (1 / α)) ^ (2 : ℕ))
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (H : MistPaperLowDegreeInfluence PXY
      (pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (pairSVDRightChangedEnsembleSeq PXY EX EY) N α τ f g)
    (i : Fin (N + 1)) :
    (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence
        (smoothedTruncationPowerDegree c (Real.log (1 / α)) τ) i
      ≤ 2 * τ := by
  have hcut :
      smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
        ≤ mistPaperLowDegreeCutoff α τ :=
    smoothedTruncationPowerDegree_le_mistPaperLowDegreeCutoff
      hα0 hαhalf hτ0 hτhalf hc
  have hpaper :=
    mistPaperSVDChangedSmoothedTwoCoordModel_lowDegreeInfluence_le_two_mul
      PXY EX EY hγ0 hγ1 f g H i
  exact
    ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence_mono
      hcut i).trans hpaper

/--
For `[0,1]`-valued paper functions, the SVD-changed smoothed two-coordinate
model has low-degree variance at most `1`.
-/
theorem mistPaperSVDChangedSmoothedTwoCoordModel_lowDegreeVariance_le_one_of_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (d : ℕ) :
    (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeVariance d
      ≤ 1 := by
  change
    (mistPaperSmoothedTwoCoordModel PXY
      (pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (pairSVDRightChangedEnsembleSeq PXY EX EY) γ f g).lowDegreeVariance d
      ≤ 1
  exact
    twoCoord_smoothedPairSourceModels_lowDegreeVariance_le_one_of_mem_Icc
      (PXY := PXY)
      (EX := pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (EY := pairSVDRightChangedEnsembleSeq PXY EX EY)
      (γ := γ) hγ0 hγ1 f g hfg d

/--
The vector form of the Gaussian `ζ` power estimate of Mossel's Theorem 6.3, used as a hypothesis.

It asserts: for every `0 < γ < 1` there are `c, C > 0` such that for every `0 < τ < 1/2` and every
pair `f, g` with values in `[0, 1]` and low-degree influences below `τ`,
`mistPaperSVDChangedGaussianZetaMean ≤ C τ^(cγ / log(1/α))`. This is the estimate
`MistPaperDiagonalGaussianZetaPowerTransfer` stated for the single SVD-changed two-coordinate
vector target.
-/
def MistPaperDiagonalGaussianVectorZetaPowerTransfer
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
            mistPaperSVDChangedGaussianZetaMean PXY EX EY γ f g
              ≤ C * τ ^ (c * γ / Real.log (1 / α))

/--
The low-degree form of `MistPaperDiagonalGaussianVectorZetaPowerTransfer`, used as a hypothesis:
the same power bound for the `ζ` mean of the degree-`≤ d` part, where
`d = ⌊c log(1/τ) / log(1/α)⌋`. This is closer to what the invariance principle gives; the
high-degree Gaussian tail is handled separately by the coefficient high-degree estimate.
-/
def MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer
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
        let d := smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
            mistPaperSVDChangedLowDegreeGaussianZetaMean PXY EX EY γ f g d
              ≤ C * τ ^ (c * γ / Real.log (1 / α))

/--
The smooth low-degree form of the Gaussian `ζ` estimate, used as a hypothesis.

It asserts: for every `0 < γ < 1` there are `A > 1` with `log A + 1 ≤ log(1/α)` and `C₁ ≥ 0` such
that for every degree constant `c > 0`, every `0 < τ < 1/2`, every pair `f, g` with values in
`[0, 1]` and low-degree influences below `τ`, and every `λ > 0`, the smooth `ζ_λ` mean of the
degree-`d` part is at most `C₁ A^d λ^{-1} sqrt τ`, where `d = ⌊c log(1/τ) / log(1/α)⌋`. This is the
shape of a bounded-degree Gaussian-block replacement bound in the invariance principle.
-/
def MistPaperDiagonalGaussianLowDegreeSmoothZetaTransfer
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ A C₁ : ℝ, 1 < A ∧ Real.log A + 1 ≤ Real.log (1 / α) ∧
      0 ≤ C₁ ∧
      ∀ c τ : ℝ, 0 < c → 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
          ∀ lam : ℝ, 0 < lam →
            VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
              ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
              lam
              ≤ C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)

/--
The smooth low-degree Gaussian `ζ` estimate with a finite-source smoothing term, used as a
hypothesis.

It is `MistPaperDiagonalGaussianLowDegreeSmoothZetaTransfer` with the bound weakened to
`C₀ λ^2 + C₁ A^d λ^{-1} sqrt τ`. The `O(λ^2)` term comes from the finite source side: the
smooth `ζ_λ` is only uniformly close to `ζ = trunc` on `[0,1]`. The one-coordinate replacement
contributes the paper's `A^d λ^{-1} sqrt τ` term. This is the form the ordered finite-to-Gaussian
hybrid gives.
-/
def MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransfer
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ A C₀ C₁ : ℝ, 1 < A ∧ Real.log A + 1 ≤ Real.log (1 / α) ∧
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ c τ : ℝ, 0 < c → 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
          ∀ lam : ℝ, 0 < lam →
            VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
              ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
              lam
              ≤ C₀ * lam ^ (2 : ℕ) +
                C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)

/--
The smooth low-degree Gaussian `ζ` transfer implies the nonsmooth low-degree
power-law transfer.  This is the paper's `ζ_λ` optimization step specialized
to the SVD-changed two-coordinate target.
-/
theorem mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smooth
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hsmooth :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaTransfer PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hsmooth γ hγ0 hγ1 with
    ⟨A, C₁, hA, hK, hC₁, hsmooth_bound⟩
  rcases
      VectorMultilinearCoefficientModel.exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound
        (n := N + 1) (m := m) (k := 2) hA hK hC₁ with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf
  let d := smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
  let Q := mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g
  have hsmoothQ :
      ∀ lam : ℝ, 0 < lam →
        (Q.lowDegreePart d).gaussianSmoothZetaMean lam
          ≤ C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) := by
    intro lam hlam
    simpa [Q, d] using
      hsmooth_bound c τ hc hτ0 hτhalf f g hfg hInf lam hlam
  have h := hpower Q γ τ hγ0 hγ1 hτ0 hτhalf hsmoothQ
  simpa [mistPaperSVDChangedLowDegreeGaussianZetaMean, Q, d,
    VectorMultilinearCoefficientModel.gaussianZetaMean] using h

/--
The smooth low-degree Gaussian `ζ` estimate with the finite-source `λ^2` term still implies the
nonsmooth low-degree power-law transfer, after optimizing `λ`.
-/
theorem mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smoothApprox
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hsmooth :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransfer PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hsmooth γ hγ0 hγ1 with
    ⟨A, C₀, C₁, hA, hK, hC₀, hC₁, hsmooth_bound⟩
  rcases
      VectorMultilinearCoefficientModel.exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq
        (n := N + 1) (m := m) (k := 2) hA hK hC₀ hC₁ with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf
  let d := smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
  let Q := mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g
  have hsmoothQ :
      ∀ lam : ℝ, 0 < lam →
        (Q.lowDegreePart d).gaussianSmoothZetaMean lam
          ≤ C₀ * lam ^ (2 : ℕ) +
            C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) := by
    intro lam hlam
    simpa [Q, d] using
      hsmooth_bound c τ hc hτ0 hτhalf f g hfg hInf lam hlam
  have h := hpower Q γ τ hγ0 hγ1 hτ0 hτhalf hsmoothQ
  simpa [mistPaperSVDChangedLowDegreeGaussianZetaMean, Q, d,
    VectorMultilinearCoefficientModel.gaussianZetaMean] using h

/--
The low-degree vector Gaussian `ζ` transfer implies the full vector Gaussian
`ζ` transfer.  The only extra work is the paper high-degree tail
`exp(-γ d)^2`, absorbed by the same degree choice.
-/
theorem mistPaperDiagonalGaussianVectorZetaPowerTransfer_of_lowDegree
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hlow :
      MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer PXY EX EY N α) :
    MistPaperDiagonalGaussianVectorZetaPowerTransfer PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hlow γ hγ0 hγ1 with ⟨c, C, hc, hC, hlow_bound⟩
  have hαlt1 : α < 1 := by
    linarith
  have hKpos : 0 < Real.log (1 / α) := by
    exact Real.log_pos (one_lt_one_div hα0 hαlt1)
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := Real.log (1 / α)) (c := c) hKpos hc with
    ⟨Ctail, hCtail, htail_bound⟩
  refine ⟨c, 2 * C + 2 * Ctail, hc, ?_, ?_⟩
  · nlinarith
  intro τ hτ0 hτhalf f g hfg hInf
  let d := smoothedTruncationPowerDegree c (Real.log (1 / α)) τ
  have hlowτ :
      mistPaperSVDChangedLowDegreeGaussianZetaMean PXY EX EY γ f g d
        ≤ C * τ ^ (c * γ / Real.log (1 / α)) := by
    simpa [d] using hlow_bound τ hτ0 hτhalf f g hfg hInf
  have hfull :=
    mistPaperSVDChangedGaussianZetaMean_le_two_lowDegree_add_two_expTail
      PXY EX EY hγ0.le (le_of_lt hγ1) f g hfg d
  have htail_exp :
      Real.exp (-γ * d) ≤
        Ctail * τ ^ (c * γ / Real.log (1 / α)) := by
    simpa [d] using htail_bound γ τ hγ0 hγ1 hτ0 hτhalf
  have htail_sq :
      (Real.exp (-γ * d)) ^ (2 : ℕ) ≤
        Ctail * τ ^ (c * γ / Real.log (1 / α)) := by
    have hexp_nonneg : 0 ≤ Real.exp (-γ * d) := (Real.exp_pos _).le
    have hexp_le_one : Real.exp (-γ * d) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith)
    have hsquare_le : (Real.exp (-γ * d)) ^ (2 : ℕ) ≤ Real.exp (-γ * d) := by
      nlinarith
    exact hsquare_le.trans htail_exp
  nlinarith

/--
The vector form of the Gaussian `ζ` power estimate implies the rectangular form
`MistPaperDiagonalGaussianZetaPowerTransfer`.
-/
theorem mistPaperDiagonalGaussianZetaPowerTransfer_of_vector
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hvec :
      MistPaperDiagonalGaussianVectorZetaPowerTransfer PXY EX EY N α) :
    MistPaperDiagonalGaussianZetaPowerTransfer PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hvec γ hγ0 hγ1 with ⟨c, C, hc, hC, hbound⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro τ hτ0 hτhalf f g hfg hInf
  have h :=
    hbound τ hτ0 hτhalf f g hfg hInf
  rw [← mistPaperSVDChangedGaussianZetaMean_eq_rectangularTruncMean
    PXY EX EY γ f g]
  exact h

/--
Mossel's Theorem 6.3 for `0 < α ≤ 1/2`, `0 < ρ < 1` and `ε > 0`, from the vector Gaussian `ζ`
estimate `MistPaperDiagonalGaussianVectorZetaPowerTransfer`.
-/
theorem mossel_thm_MIST_paper_from_vectorGaussianZetaPowerTransfer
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
    (hvec :
      MistPaperDiagonalGaussianVectorZetaPowerTransfer PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_diagonalGaussianZetaPowerTransfer
      PXY EX EY hα0 hαhalf hρ hε hmax
      (mistPaperDiagonalGaussianZetaPowerTransfer_of_vector
        PXY EX EY hvec)

/--
Mossel's Theorem 6.3 from the low-degree vector Gaussian `ζ` estimate
`MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer`. The coefficient high-degree tail comes
from the Bonami smoothing and Parseval estimate, so the hypothesis is the paper's form of the
invariance-principle input.
-/
theorem mossel_thm_MIST_paper_from_lowDegreeVectorGaussianZetaPowerTransfer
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
    (hlow :
      MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_vectorGaussianZetaPowerTransfer
      PXY EX EY hα0 hαhalf hρ hε hmax
      (mistPaperDiagonalGaussianVectorZetaPowerTransfer_of_lowDegree
        PXY EX EY hα0 hαhalf hlow)

/--
Mossel's Theorem 6.3 from the smooth low-degree vector Gaussian `ζ_λ` estimate
`MistPaperDiagonalGaussianLowDegreeSmoothZetaTransfer`. The smoothing optimization, high-degree
tails, Borell's theorem and the final parameter choice are carried out in the proof.
-/
theorem mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaTransfer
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
    (hsmooth :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaTransfer PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_lowDegreeVectorGaussianZetaPowerTransfer
      PXY EX EY hα0 hαhalf hρ hε hmax
      (mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smooth
        PXY EX EY hsmooth)

/--
Mossel's Theorem 6.3 from the smooth low-degree vector Gaussian `ζ_λ` estimate with a finite-source
smoothing term, `MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransfer`: the finite
`[0,1]`-valued source contributes the `λ^2` smoothing error and the replacement hybrid contributes
`A^d λ^{-1} sqrt τ`.
-/
theorem mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaApproxTransfer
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
    (hsmooth :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransfer PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_lowDegreeVectorGaussianZetaPowerTransfer
      PXY EX EY hα0 hαhalf hρ hε hmax
      (mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smoothApprox
        PXY EX EY hsmooth)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
