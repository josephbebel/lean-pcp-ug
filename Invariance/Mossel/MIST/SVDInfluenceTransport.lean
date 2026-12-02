import Invariance.Mossel.MIST.GaussianVectorZeta
import Invariance.Mossel.Ensemble.ChangeOfBasisPrefix

/-!
# Low-degree influences are unchanged by the SVD basis change

In Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*, the low-degree
influence hypothesis is stated in the original orthonormal bases, while the Gaussian replacement
argument works in the bases given by the singular value decomposition (SVD) of the correlation
operator in each coordinate. The SVD basis change is an orthogonal change in each coordinate that
fixes the constant function, so by `Invariance.Mossel.Ensemble.ChangeOfBasisTensor` it preserves
every low-degree influence. This file proves this for the coefficient models of `f` and `g`
(using the coefficient transport of `Invariance.Mossel.Ensemble.ChangeOfBasisPrefix`) and derives
the influence bounds `≤ 2τ` for the Bonami-smoothed two-coordinate model in the changed bases from
the hypothesis `MistPaperLowDegreeInfluence` in the original bases.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The left finite-SVD basis-change matrix in each coordinate, an orthogonal matrix fixing the
constant basis vector. -/
def pairSVDLeftChangeMatrixSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m) :
    ℕ → ConstantPreservingOrthogonalMatrix m :=
  fun i : ℕ => centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)

/-- The right finite-SVD basis-change matrix in each coordinate, an orthogonal matrix fixing the
constant basis vector. -/
def pairSVDRightChangeMatrixSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m) :
    ℕ → ConstantPreservingOrthogonalMatrix m :=
  fun i : ℕ => centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)

theorem pairSVDLeftChangedEnsembleSeq_eq_changeBasisSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m) :
    pairSVDLeftChangedEnsembleSeq PXY EX EY =
      changeBasisSeq EX (pairSVDLeftChangeMatrixSeq PXY EX EY) := by
  funext i
  rfl

theorem pairSVDRightChangedEnsembleSeq_eq_changeBasisSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m) :
    pairSVDRightChangedEnsembleSeq PXY EX EY =
      changeBasisSeq EY (pairSVDRightChangeMatrixSeq PXY EX EY) := by
  funext i
  rfl

/--
The left finite-prefix coefficient model after the SVD basis change is the
tensor-product orthogonal change of the original left coefficient model.
-/
theorem pairSVDLeftChangedSourceModel_eq_orthogonalChange
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X N → ℝ) :
    pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f =
      (pairLeftSourceModel EX N f).orthogonalChange
        (prefixChangeMatrix (pairSVDLeftChangeMatrixSeq PXY EX EY) N) := by
  unfold pairLeftSourceModel
  rw [pairSVDLeftChangedEnsembleSeq_eq_changeBasisSeq]
  exact
    prefixCoefficientModel_changeBasisSeq
      (Pseq := paperLeftMarginalSeq PXY)
      EX (pairSVDLeftChangeMatrixSeq PXY EX EY) N f

/--
The right finite-prefix coefficient model after the SVD basis change is the
tensor-product orthogonal change of the original right coefficient model.
-/
theorem pairSVDRightChangedSourceModel_eq_orthogonalChange
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N g =
      (pairRightSourceModel EY N g).orthogonalChange
        (prefixChangeMatrix (pairSVDRightChangeMatrixSeq PXY EX EY) N) := by
  unfold pairRightSourceModel
  rw [pairSVDRightChangedEnsembleSeq_eq_changeBasisSeq]
  exact
    prefixCoefficientModel_changeBasisSeq
      (Pseq := paperRightMarginalSeq PXY)
      EY (pairSVDRightChangeMatrixSeq PXY EX EY) N g

theorem pairSVDLeftChanged_lowDegreeInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X N → ℝ)
    (d : ℕ) (i : Fin (N + 1)) :
    (pairLeftSourceModel
        (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f).lowDegreeInfluence d i =
      (pairLeftSourceModel EX N f).lowDegreeInfluence d i := by
  rw [pairSVDLeftChangedSourceModel_eq_orthogonalChange PXY EX EY f]
  exact (pairLeftSourceModel EX N f).lowDegreeInfluence_orthogonalChange
    (prefixChangeMatrix (pairSVDLeftChangeMatrixSeq PXY EX EY) N) d i

theorem pairSVDRightChanged_lowDegreeInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (d : ℕ) (i : Fin (N + 1)) :
    (pairRightSourceModel
        (pairSVDRightChangedEnsembleSeq PXY EX EY) N g).lowDegreeInfluence d i =
      (pairRightSourceModel EY N g).lowDegreeInfluence d i := by
  rw [pairSVDRightChangedSourceModel_eq_orthogonalChange PXY EX EY g]
  exact (pairRightSourceModel EY N g).lowDegreeInfluence_orthogonalChange
    (prefixChangeMatrix (pairSVDRightChangeMatrixSeq PXY EX EY) N) d i

/--
The low-influence hypothesis `MistPaperLowDegreeInfluence` of Theorem 6.3 in the original bases
implies the same hypothesis in the SVD-changed bases.
-/
theorem MistPaperLowDegreeInfluence.svdChanged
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
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g) :
    MistPaperLowDegreeInfluence PXY
      (pairSVDLeftChangedEnsembleSeq PXY EX EY)
      (pairSVDRightChangedEnsembleSeq PXY EX EY) N α τ f g := by
  intro i
  have hleft :=
    pairSVDLeftChanged_lowDegreeInfluence PXY EX EY f
      (mistPaperLowDegreeCutoff α τ) i
  have hright :=
    pairSVDRightChanged_lowDegreeInfluence PXY EX EY g
      (mistPaperLowDegreeCutoff α τ) i
  change
    max
        ((pairLeftSourceModel
          (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i)
        ((pairRightSourceModel
          (pairSVDRightChangedEnsembleSeq PXY EX EY) N g).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i)
      ≤ τ
  rw [hleft, hright]
  exact H i

/--
From the low-influence hypothesis `MistPaperLowDegreeInfluence` in the original bases and
`0 ≤ γ ≤ 1`, every low-degree influence (at `mistPaperLowDegreeCutoff α τ`) of the
Bonami-smoothed two-coordinate model in the SVD-changed bases is at most `2τ`.
-/
theorem mistPaperSVDChangedSmoothedTwoCoordModel_lowDegreeInfluence_le_two_mul_of_mistPaper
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
    (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence
        (mistPaperLowDegreeCutoff α τ) i
      ≤ 2 * τ := by
  exact
    mistPaperSVDChangedSmoothedTwoCoordModel_lowDegreeInfluence_le_two_mul
      PXY EX EY hγ0 hγ1 f g
      (MistPaperLowDegreeInfluence.svdChanged PXY EX EY f g H) i

/--
The same bound `≤ 2τ` at the degree `smoothedTruncationPowerDegree c (log (1/α)) τ` of the
smoothed invariance theorem, for `0 < α ≤ 1/2`, `0 < τ < 1/2` and `c ≤ (log (1/α))²`.
-/
theorem mistPaperSVDChangedSmoothedTwoCoordModel_smoothedDegree_lowDegreeInfluence_le_two_mul_of_mistPaper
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
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g)
    (i : Fin (N + 1)) :
    (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence
        (smoothedTruncationPowerDegree c (Real.log (1 / α)) τ) i
      ≤ 2 * τ := by
  exact
    mistPaperSVDChangedSmoothedTwoCoordModel_smoothedDegree_lowDegreeInfluence_le_two_mul
      PXY EX EY hα0 hαhalf hτ0 hτhalf hc hγ0 hγ1 f g
      (MistPaperLowDegreeInfluence.svdChanged PXY EX EY f g H) i

/--
The case `c = 1/6` of
`mistPaperSVDChangedSmoothedTwoCoordModel_smoothedDegree_lowDegreeInfluence_le_two_mul_of_mistPaper`;
this is the degree used in the choice of parameters in the proof of Theorem 6.3.
-/
theorem mistPaperSVDChangedSmoothedTwoCoordModel_oneSix_lowDegreeInfluence_le_two_mul_of_mistPaper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α τ γ : ℝ}
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g)
    (i : Fin (N + 1)) :
    (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence
        (smoothedTruncationPowerDegree (1 / 6) (Real.log (1 / α)) τ) i
      ≤ 2 * τ := by
  exact
    mistPaperSVDChangedSmoothedTwoCoordModel_smoothedDegree_lowDegreeInfluence_le_two_mul_of_mistPaper
      PXY EX EY hα0 hαhalf hτ0 hτhalf
      (one_six_le_log_inv_sq_of_le_half hα0 hαhalf)
      hγ0 hγ1 f g H i

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
