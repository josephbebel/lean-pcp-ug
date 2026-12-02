import Invariance.Mossel.MIST.GaussianVectorZeta

/-!
# Fixed-cutoff smooth Gaussian `ζ` estimate for Mossel's Theorem 6.3

The scalar smoothing optimization in the proof of Theorem 6.3 (Majority Is Stablest) of Mossel,
*Gaussian bounds for noise correlation of functions*, uses the degree constant `c = 1/6`. The
smooth-transfer predicate `MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransfer` quantifies
over every positive `c`, which is more than the paper's argument needs and is awkward to
instantiate from the paper's displayed low-degree cutoff.

This file states the version with the cutoff fixed at `c = 1/6`, the form the finite-to-Gaussian
replacement argument proves, and derives Theorem 6.3 from it.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
The smooth low-degree Gaussian `ζ` estimate at the cutoff constant `c = 1/6` of Mossel's
Theorem 6.3, used as a hypothesis.

It asserts: for every `0 < γ < 1` there are `A > 1` with `log A + 1 ≤ log(1/α)` and `C₀, C₁ ≥ 0`
such that for every `0 < τ < 1/2`, every pair `f, g` with values in `[0, 1]` and low-degree
influences below `τ`, and every `λ > 0`, the smoothed `ζ_λ` mean of the degree-`d` part of the
SVD-changed Bonami-smoothed two-coordinate model is at most `C₀ λ^2 + C₁ A^d λ^{-1} sqrt τ`, where
`d = ⌊(1/6) log(1/τ) / log(1/α)⌋`. This is what the ordered finite-to-Gaussian hybrid gives: the
finite source contributes the `λ^2` smoothing error and the replacement argument contributes
`A^d λ^{-1} sqrt τ`.
-/
def MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix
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
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree (1 / 6) (Real.log (1 / α)) τ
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
The fixed-`1/6` smooth Gaussian `ζ` estimate implies the low-degree power-law Gaussian `ζ`
transfer `MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer`.
-/
theorem mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smoothApproxOneSix
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hsmooth :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix
        PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hsmooth γ hγ0 hγ1 with
    ⟨A, C₀, C₁, hA, hK, hC₀, hC₁, hsmooth_bound⟩
  rcases
      VectorMultilinearCoefficientModel.exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_oneSix
        (n := N + 1) (m := m) (k := 2) hA hK hC₀ hC₁ with
    ⟨C, hC, hpower⟩
  refine ⟨1 / 6, C, by norm_num, hC, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf
  let d := smoothedTruncationPowerDegree (1 / 6) (Real.log (1 / α)) τ
  let Q := mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g
  have hsmoothQ :
      ∀ lam : ℝ, 0 < lam →
        (Q.lowDegreePart d).gaussianSmoothZetaMean lam
          ≤ C₀ * lam ^ (2 : ℕ) +
            C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) := by
    intro lam hlam
    simpa [Q, d] using
      hsmooth_bound τ hτ0 hτhalf f g hfg hInf lam hlam
  have h := hpower Q γ τ hγ0 hγ1 hτ0 hτhalf hsmoothQ
  simpa [mistPaperSVDChangedLowDegreeGaussianZetaMean, Q, d,
    VectorMultilinearCoefficientModel.gaussianZetaMean] using h

/--
Mossel's Theorem 6.3 for `0 < α ≤ 1/2`, `0 < ρ < 1` and `ε > 0`, from the fixed-cutoff smooth
low-degree Gaussian `ζ_λ` estimate
`MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix`.

The remaining steps of the paper's argument (postprocessing, high-degree tails, the Borell
comparison and the scalar smoothing optimization) are carried out in the proof.
-/
theorem mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaApproxTransferOneSix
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
      MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix
        PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_lowDegreeVectorGaussianZetaPowerTransfer
      PXY EX EY hα0 hαhalf hρ hε hmax
      (mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smoothApproxOneSix
        PXY EX EY hsmooth)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
