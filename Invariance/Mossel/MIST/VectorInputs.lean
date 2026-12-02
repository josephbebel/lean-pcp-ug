import Invariance.Mossel.MIST.Target.PairVector
import Invariance.Mossel.MIST.Zeta.Variance
import Invariance.Mossel.MIST.Theorem

/-!
# The hypotheses of Theorem 6.3 as two-coordinate vector bounds

Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions" (a Majority Is
Stablest type bound, abbreviated MIST in Lean names), assumes low-degree influence bounds for
the left function `f` and the right function `g` separately. The invariance principle
(Theorem 4.1, called CJ in Lean names) and the Gaussian replacement lemmas are stated for
vector-valued coefficient models. This file forms the two-coordinate model of the pair `(f, g)`,
and of its smoothed version `(T_{1-γ} f, T_{1-γ} g)`, and shows that each has low-degree
influences at most `2τ` and low-degree variance at most `1`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The two-coordinate coefficient model whose coordinates are the coefficient models of the
left function `f` (in the ensembles `EX`) and the right function `g` (in the ensembles `EY`). -/
def mistPaperTwoCoordModel
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    VectorMultilinearCoefficientModel (N + 1) m 2 :=
  VectorMultilinearCoefficientModel.twoCoord
    (pairLeftSourceModel EX N f)
    (pairRightSourceModel EY N g)

/-- The two-coordinate coefficient model of the smoothed pair: the coefficient models of
`T_{1-γ} f` and `T_{1-γ} g`, where `T_{1-γ}` is the Bonami–Beckner noise operator. -/
def mistPaperSmoothedTwoCoordModel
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
    (pairLeftSourceModel EX N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f))
    (pairRightSourceModel EY N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g))

/--
Under the influence hypothesis of Theorem 6.3 (`MistPaperLowDegreeInfluence`, each of `f` and `g`
has low-degree influence at most `τ` in every coordinate), every low-degree influence of
`mistPaperTwoCoordModel` is at most `2τ`.
-/
theorem twoCoord_pairSourceModels_lowDegreeInfluence_le_two_mul_of_mistPaper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α τ : ℝ}
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g)
    (i : Fin (N + 1)) :
    (mistPaperTwoCoordModel PXY EX EY f g).lowDegreeInfluence
        (mistPaperLowDegreeCutoff α τ) i
      ≤ 2 * τ := by
  have hleft :
      (pairLeftSourceModel EX N f).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i ≤ τ :=
    (le_max_left _ _).trans (H i)
  have hright :
      (pairRightSourceModel EY N g).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i ≤ τ :=
    (le_max_right _ _).trans (H i)
  exact
    (by
      simpa [mistPaperTwoCoordModel] using
        VectorMultilinearCoefficientModel.twoCoord_lowDegreeInfluence_le_two_mul
          (pairLeftSourceModel EX N f)
          (pairRightSourceModel EY N g)
          (mistPaperLowDegreeCutoff α τ) i hleft hright)

/--
For `[0,1]`-valued `f` and `g`, the low-degree variance of `mistPaperTwoCoordModel` is at most
`1`: each coordinate has variance at most `1/4`.
-/
theorem twoCoord_pairSourceModels_lowDegreeVariance_le_one_of_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (d : ℕ) :
    (mistPaperTwoCoordModel PXY EX EY f g).lowDegreeVariance d ≤ 1 := by
  have hleft :
      (pairLeftSourceModel EX N f).variance ≤ 1 / 4 := by
    simpa [pairLeftSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EX N f hfg.1
  have hright :
      (pairRightSourceModel EY N g).variance ≤ 1 / 4 := by
    simpa [pairRightSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EY N g hfg.2
  exact
    (by
      simpa [mistPaperTwoCoordModel] using
        VectorMultilinearCoefficientModel.twoCoord_lowDegreeVariance_le_one_of_scalar_variance_le_quarter
          (pairLeftSourceModel EX N f)
          (pairRightSourceModel EY N g) d hleft hright)

/--
For `0 ≤ γ ≤ 1`, the influence hypothesis of Theorem 6.3 bounds every low-degree influence of
the smoothed model `mistPaperSmoothedTwoCoordModel` by `2τ`, since the noise operator does not
increase low-degree influences. This is the vector input used after the smoothing step in the
proof of Theorem 6.3.
-/
theorem twoCoord_smoothedPairSourceModels_lowDegreeInfluence_le_two_mul_of_mistPaper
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
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g)
    (i : Fin (N + 1)) :
    (mistPaperSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence
        (mistPaperLowDegreeCutoff α τ) i
      ≤ 2 * τ := by
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hleft_model :
      pairLeftSourceModel EX N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
        =
      (pairLeftSourceModel EX N f).noise (1 - γ) := by
    simpa [pairLeftSourceModel] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        EX N γ f
  have hright_model :
      pairRightSourceModel EY N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
        =
      (pairRightSourceModel EY N g).noise (1 - γ) := by
    simpa [pairRightSourceModel, pairBonamiSmoothedRight, pairBonamiSmoothedLeft] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        EY N γ g
  have hleft_orig :
      (pairLeftSourceModel EX N f).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i ≤ τ :=
    (le_max_left _ _).trans (H i)
  have hright_orig :
      (pairRightSourceModel EY N g).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i ≤ τ :=
    (le_max_right _ _).trans (H i)
  have hleft :
      (pairLeftSourceModel EX N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i ≤ τ := by
    rw [hleft_model]
    exact
      ((pairLeftSourceModel EX N f).lowDegreeInfluence_noise_le
        hη0 hη1 (mistPaperLowDegreeCutoff α τ) i).trans hleft_orig
  have hright :
      (pairRightSourceModel EY N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i ≤ τ := by
    rw [hright_model]
    exact
      ((pairRightSourceModel EY N g).lowDegreeInfluence_noise_le
        hη0 hη1 (mistPaperLowDegreeCutoff α τ) i).trans hright_orig
  exact
    (by
      simpa [mistPaperSmoothedTwoCoordModel] using
        VectorMultilinearCoefficientModel.twoCoord_lowDegreeInfluence_le_two_mul
          (pairLeftSourceModel EX N
            (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f))
          (pairRightSourceModel EY N
            (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g))
          (mistPaperLowDegreeCutoff α τ) i hleft hright)

/--
For `0 ≤ γ ≤ 1` and `[0,1]`-valued `f` and `g`, the smoothed model
`mistPaperSmoothedTwoCoordModel` has low-degree variance at most `1`.
-/
theorem twoCoord_smoothedPairSourceModels_lowDegreeVariance_le_one_of_mem_Icc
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
    (mistPaperSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeVariance d
      ≤ 1 := by
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hleft_model :
      pairLeftSourceModel EX N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
        =
      (pairLeftSourceModel EX N f).noise (1 - γ) := by
    simpa [pairLeftSourceModel] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        EX N γ f
  have hright_model :
      pairRightSourceModel EY N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
        =
      (pairRightSourceModel EY N g).noise (1 - γ) := by
    simpa [pairRightSourceModel, pairBonamiSmoothedRight, pairBonamiSmoothedLeft] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        EY N γ g
  have hleft_orig :
      (pairLeftSourceModel EX N f).variance ≤ 1 / 4 := by
    simpa [pairLeftSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EX N f hfg.1
  have hright_orig :
      (pairRightSourceModel EY N g).variance ≤ 1 / 4 := by
    simpa [pairRightSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EY N g hfg.2
  have hleft :
      (pairLeftSourceModel EX N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).variance
        ≤ 1 / 4 := by
    rw [hleft_model]
    exact ((pairLeftSourceModel EX N f).variance_noise_le hη0 hη1).trans hleft_orig
  have hright :
      (pairRightSourceModel EY N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).variance
        ≤ 1 / 4 := by
    rw [hright_model]
    exact ((pairRightSourceModel EY N g).variance_noise_le hη0 hη1).trans hright_orig
  exact
    (by
      simpa [mistPaperSmoothedTwoCoordModel] using
        VectorMultilinearCoefficientModel.twoCoord_lowDegreeVariance_le_one_of_scalar_variance_le_quarter
          (pairLeftSourceModel EX N
            (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f))
          (pairRightSourceModel EY N
            (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g))
          d hleft hright)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
