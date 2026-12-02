import Invariance.Mossel.MIST.Uniform
import Invariance.Mossel.Smoothing.ChoiceQuantitative

/-!
# Quantitative smoothing step for the paper MIST theorem

This file upgrades the uniform-prefix Bonami smoothing step in the proof of Theorem 6.3
(Majority is Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*,
from an existential smoothing parameter to the explicit parameter from
`Invariance.Mossel.Smoothing.ChoiceQuantitative`.

The explicit parameter is needed to prove the displayed explicit choice of `τ` in Theorem 6.3
(a power of `ε`).
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m : ℕ}

/--
Uniform-prefix product smoothing with the explicit quantitative Bonami
parameter.

This is the finite-SVD version of Lemma 6.1 of Mossel's paper:
for `0 < ρ < 1`, smoothing both functions by
`1 - quantitativeSmoothingGamma ρ (ε / 4)` changes the correlated product by
at most `ε / 2`, uniformly over all prefix lengths.
-/
theorem forall_prefix_pairBonamiProductSmoothingError_of_finiteSVD_quantitative
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    let γ : ℝ :=
      MultilinearCoefficientModel.quantitativeSmoothingGamma ρ (ε / 4)
    0 < γ ∧ γ < 1 ∧
      ∀ (N : ℕ) (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
          PairBonamiProductSmoothingError PXY
            (fun i : ℕ => marginalLeft (PXY i))
            (fun i : ℕ => marginalRight (PXY i))
            N γ ε f g := by
  let β : ℝ := ε / 4
  let D : ℕ :=
    MultilinearCoefficientModel.quantitativeSmoothingCutoffDegree ρ β
  let γ : ℝ := MultilinearCoefficientModel.quantitativeSmoothingGamma ρ β
  let θ : ℝ := 1 - γ
  have hβ0 : 0 < β := by
    dsimp [β]
    positivity
  have hβnonneg : 0 ≤ β := hβ0.le
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    linarith
  have hβlt1 : β < 1 := by
    dsimp [β]
    linarith
  have htwoβ_le : 2 * β ≤ ε / 2 := by
    dsimp [β]
    ring_nf
    exact le_rfl
  have hspec :=
    MultilinearCoefficientModel.quantitativeSmoothingTheta_spec
      (ρ := ρ) (β := β) hρ0 hρ1 hβ0 hβ1
  have hDpos : 0 < D := by
    simpa [D, θ, γ] using hspec.1
  have hθ0 : 0 ≤ θ := by
    simpa [D, θ, γ] using hspec.2.1
  have hθlt : θ < 1 := by
    simpa [D, θ, γ] using hspec.2.2.1
  have hθle : θ ≤ 1 := by
    simpa [D, θ, γ] using hspec.2.2.2.1
  have hρD : ρ ^ D ≤ β := by
    simpa [D, θ, γ] using hspec.2.2.2.2.1
  have hθD : 1 - θ ^ D ≤ β := by
    simpa [D, θ, γ] using hspec.2.2.2.2.2
  have hγ0 : 0 < γ := by
    dsimp [γ, β]
    exact
      MultilinearCoefficientModel.quantitativeSmoothingGamma_pos
        (ρ := ρ) (β := ε / 4) (by positivity)
  have hγ1 : γ < 1 := by
    dsimp [γ]
    exact
      MultilinearCoefficientModel.quantitativeSmoothingGamma_lt_one
        (ρ := ρ) (β := β) hβnonneg hβlt1
  refine ⟨hγ0, hγ1, ?_⟩
  intro N f g hfg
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
        N ρ W f g := by
    simpa [EXsvd, EYsvd, W] using
      pairBonamiWeightedDiagonalProductLaw_of_finiteSVD
        PXY EX EY hρ0.le hmax f g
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
      dsimp [θ]
    rw [hγθ]
    exact
      MultilinearCoefficientModel.abs_diagonalCenteredBilinear_sub_noise_noise_le_of_weightBound_cutoff
        Pmodel Qmodel W hβnonneg hρ0.le hρ1.le hθ0 hθle hρD hθD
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
  simpa [PairBonamiProductSmoothingError, β, γ] using hmain

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
