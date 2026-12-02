import Invariance.Mossel.MIST.SVDInfluenceTransport
import Invariance.Mossel.MIST.SmoothZeta.Scaled

/-!
# Influence and variance bounds at the scaled truncation degree

In the version of the proof of Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of
functions* that uses the scale `K = B log(1/α)` with `B ≥ 1`, the truncation degree
`smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ` is at most the paper's cutoff
`mistPaperLowDegreeCutoff α τ`. Hence the low-influence hypothesis `MistPaperLowDegreeInfluence`
also bounds the influences at the scaled degree. This file records these influence bounds for the
Bonami-smoothed models of `f` and `g` in the SVD-changed bases (SVD: singular value
decomposition of the correlation operator in each coordinate), together with the bound `1/4` on
their low-degree variances for `[0,1]`-valued inputs.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
For `B ≥ 1`, `0 < α ≤ 1/2`, `0 < τ < 1/2` and `0 ≤ γ ≤ 1`, the low-influence hypothesis
`MistPaperLowDegreeInfluence` at `τ` implies that every influence of the Bonami-smoothed
two-coordinate model in the SVD-changed bases at the degree
`smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ` is at most `2τ`.
-/
theorem mistPaperSVDChangedSmoothedTwoCoordModel_scaledOneSix_lowDegreeInfluence_le_two_mul_of_mistPaper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {B α τ γ : ℝ}
    (hB1 : 1 ≤ B)
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g)
    (i : Fin (N + 1)) :
    (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence
        (smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ) i
      ≤ 2 * τ := by
  have hcut :
      smoothedTruncationPowerDegree (1 / 6) (B * Real.log (1 / α)) τ
        ≤ mistPaperLowDegreeCutoff α τ :=
    smoothedTruncationPowerDegree_oneSix_scaled_le_mistPaperLowDegreeCutoff
      hB1 hα0 hαhalf hτ0 hτhalf
  have hpaper :=
    mistPaperSVDChangedSmoothedTwoCoordModel_lowDegreeInfluence_le_two_mul_of_mistPaper
      PXY EX EY hγ0 hγ1 f g H i
  exact
    ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreeInfluence_mono
      hcut i).trans hpaper

/--
Under the same hypotheses, every influence of the `γ`-Bonami-smoothed `f` in the SVD-changed left
bases at the degree `smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ` is at most `τ`.
-/
theorem mistPaperLeftSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {B α τ γ : ℝ}
    (hB1 : 1 ≤ B)
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g)
    (i : Fin (N + 1)) :
    (pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).lowDegreeInfluence
        (smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ) i
      ≤ τ := by
  let d := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let cutoff := mistPaperLowDegreeCutoff α τ
  have hcut : d ≤ cutoff := by
    dsimp [d, cutoff]
    exact smoothedTruncationPowerDegree_oneSix_scaled_le_mistPaperLowDegreeCutoff
      hB1 hα0 hαhalf hτ0 hτhalf
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  let Q := pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f
  have hmodel :
      pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
        =
      Q.noise (1 - γ) := by
    rw [show paperLeftMarginalSeq PXY =
      (fun i : ℕ => marginalLeft (PXY i)) by rfl]
    simpa [Q, pairLeftSourceModel] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        (pairSVDLeftChangedEnsembleSeq PXY EX EY) N γ f
  have Hchanged :=
    MistPaperLowDegreeInfluence.svdChanged PXY EX EY f g H
  have hleft_cutoff : Q.lowDegreeInfluence cutoff i ≤ τ := by
    dsimp [Q, cutoff]
    exact (le_max_left _ _).trans (Hchanged i)
  rw [hmodel]
  calc
    (Q.noise (1 - γ)).lowDegreeInfluence d i
        ≤ (Q.noise (1 - γ)).lowDegreeInfluence cutoff i :=
        (Q.noise (1 - γ)).lowDegreeInfluence_mono hcut i
    _ ≤ Q.lowDegreeInfluence cutoff i :=
        Q.lowDegreeInfluence_noise_le hη0 hη1 cutoff i
    _ ≤ τ := hleft_cutoff

/--
Under the same hypotheses, every influence of the `γ`-Bonami-smoothed `g` in the SVD-changed right
bases at the degree `smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ` is at most `τ`.
-/
theorem mistPaperRightSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {B α τ γ : ℝ}
    (hB1 : 1 ≤ B)
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (H : MistPaperLowDegreeInfluence PXY EX EY N α τ f g)
    (i : Fin (N + 1)) :
    (pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).lowDegreeInfluence
        (smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ) i
      ≤ τ := by
  let d := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let cutoff := mistPaperLowDegreeCutoff α τ
  have hcut : d ≤ cutoff := by
    dsimp [d, cutoff]
    exact smoothedTruncationPowerDegree_oneSix_scaled_le_mistPaperLowDegreeCutoff
      hB1 hα0 hαhalf hτ0 hτhalf
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  let Q := pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N g
  have hmodel :
      pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
        =
      Q.noise (1 - γ) := by
    rw [show paperRightMarginalSeq PXY =
      (fun i : ℕ => marginalRight (PXY i)) by rfl]
    simpa [Q, pairRightSourceModel, pairBonamiSmoothedRight,
      pairBonamiSmoothedLeft] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        (pairSVDRightChangedEnsembleSeq PXY EX EY) N γ g
  have Hchanged :=
    MistPaperLowDegreeInfluence.svdChanged PXY EX EY f g H
  have hright_cutoff : Q.lowDegreeInfluence cutoff i ≤ τ := by
    dsimp [Q, cutoff]
    exact (le_max_right _ _).trans (Hchanged i)
  rw [hmodel]
  calc
    (Q.noise (1 - γ)).lowDegreeInfluence d i
        ≤ (Q.noise (1 - γ)).lowDegreeInfluence cutoff i :=
        (Q.noise (1 - γ)).lowDegreeInfluence_mono hcut i
    _ ≤ Q.lowDegreeInfluence cutoff i :=
        Q.lowDegreeInfluence_noise_le hη0 hη1 cutoff i
    _ ≤ τ := hright_cutoff

/--
For `[0,1]`-valued `f` and `0 ≤ γ ≤ 1`, the `γ`-Bonami-smoothed `f` in the SVD-changed left bases
has low-degree variance at most `1/4` at every degree `d`.
-/
theorem mistPaperLeftSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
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
    (pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).lowDegreeVariance d
      ≤ 1 / 4 := by
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  let Q := pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f
  have hmodel :
      pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
        =
      Q.noise (1 - γ) := by
    rw [show paperLeftMarginalSeq PXY =
      (fun i : ℕ => marginalLeft (PXY i)) by rfl]
    simpa [Q, pairLeftSourceModel] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        (pairSVDLeftChangedEnsembleSeq PXY EX EY) N γ f
  have hvar_orig : Q.variance ≤ 1 / 4 := by
    dsimp [Q]
    simpa [pairLeftSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f hfg.1
  have hvar_smooth :
      (Q.noise (1 - γ)).variance ≤ 1 / 4 :=
    ((Q.variance_noise_le hη0 hη1).trans hvar_orig)
  have hsplit :=
    (Q.noise (1 - γ)).variance_eq_lowDegreeVariance_add_highDegreeVariance d
  have htail :=
    (Q.noise (1 - γ)).highDegreeVariance_nonneg d
  rw [hmodel]
  linarith

/--
For `[0,1]`-valued `g` and `0 ≤ γ ≤ 1`, the `γ`-Bonami-smoothed `g` in the SVD-changed right bases
has low-degree variance at most `1/4` at every degree `d`.
-/
theorem mistPaperRightSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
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
    (pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).lowDegreeVariance d
      ≤ 1 / 4 := by
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  let Q := pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N g
  have hmodel :
      pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
        =
      Q.noise (1 - γ) := by
    rw [show paperRightMarginalSeq PXY =
      (fun i : ℕ => marginalRight (PXY i)) by rfl]
    simpa [Q, pairRightSourceModel, pairBonamiSmoothedRight,
      pairBonamiSmoothedLeft] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        (pairSVDRightChangedEnsembleSeq PXY EX EY) N γ g
  have hvar_orig : Q.variance ≤ 1 / 4 := by
    dsimp [Q]
    simpa [pairRightSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        (pairSVDRightChangedEnsembleSeq PXY EX EY) N g hfg.2
  have hvar_smooth :
      (Q.noise (1 - γ)).variance ≤ 1 / 4 :=
    ((Q.variance_noise_le hη0 hη1).trans hvar_orig)
  have hsplit :=
    (Q.noise (1 - γ)).variance_eq_lowDegreeVariance_add_highDegreeVariance d
  have htail :=
    (Q.noise (1 - γ)).highDegreeVariance_nonneg d
  rw [hmodel]
  linarith

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
