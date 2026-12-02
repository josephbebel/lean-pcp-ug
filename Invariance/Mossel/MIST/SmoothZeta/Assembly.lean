import Invariance.Mossel.MIST.Pair.SourceZetaSmoothing
import Invariance.Mossel.MIST.FixedCutoffZeta

/-!
# Theorem 6.3 from the smooth-`ζ` replacement estimate

In the proof of Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions* with
the fixed low-degree cutoff `smoothedTruncationPowerDegree (1/6) (log (1/α)) τ`, the Gaussian
expectation of the smoothed truncation `ζ_λ` is bounded in two parts: the finite source
expectation of `ζ_λ` for the Bonami-smoothed pair, which is at most `12 λ²` because the pair
takes values in `[0,1]²`, and the difference between the Gaussian and finite expectations (the
replacement estimate). This file adds the two and deduces Theorem 6.3 from the replacement
estimate `MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementOneSix`, which is taken as a
hypothesis.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
The expectation of `ζ_λ = truncSmoothApprox lam` of the pair (`γ`-Bonami-smoothed `f`,
`γ`-Bonami-smoothed `g`) under the correlated product measure on the first `N + 1` coordinates.
-/
def mistPaperPairSourceSmoothZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (lam : ℝ) : ℝ :=
  (pairTensorPrefixMass PXY N).avg
    (fun z =>
      truncSmoothApprox lam
        (pairLiftVector
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
          z))

/--
The replacement estimate for the `ζ` part of Theorem 6.3, as a proposition: for every
`γ ∈ (0,1)` there are `A > 1` with `log A + 1 ≤ log (1/α)` and `C₁ ≥ 0` such that, for all
`τ ∈ (0, 1/2)`, all `[0,1]`-valued `f, g` satisfying `MistPaperLowDegreeInfluence` at `τ` and
all `λ > 0`, the Gaussian expectation of `ζ_λ` of the degree-`≤ d` part of the smoothed
two-coordinate model in the SVD-changed bases differs from `mistPaperPairSourceSmoothZetaMean` by
at most `C₁ A^d λ⁻¹ √τ`, where `d = smoothedTruncationPowerDegree (1/6) (log (1/α)) τ`.
-/
def MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementOneSix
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
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree (1 / 6) (Real.log (1 / α)) τ
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
          ∀ lam : ℝ, 0 < lam →
            |VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
                ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
                lam -
              mistPaperPairSourceSmoothZetaMean PXY N γ f g lam|
              ≤ C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)

/--
The replacement estimate together with the source bound `≤ 12 λ²` gives the smooth Gaussian `ζ`
bound `MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix` (with constant `12`).
-/
theorem MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix.of_replacement
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hrepl :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementOneSix
        PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix
      PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hrepl γ hγ0 hγ1 with
    ⟨A, C₁, hA, hK, hC₁, hrepl_bound⟩
  refine ⟨A, 12, C₁, hA, hK, by norm_num, hC₁, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf lam hlam
  let d := smoothedTruncationPowerDegree (1 / 6) (Real.log (1 / α)) τ
  let target : ℝ :=
    VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
      ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
      lam
  let source : ℝ := mistPaperPairSourceSmoothZetaMean PXY N γ f g lam
  have hsource :
      source ≤ 12 * lam ^ (2 : ℕ) := by
    simpa [source, mistPaperPairSourceSmoothZetaMean] using
      FiniteProbabilityMass.avg_truncSmoothApprox_pairBonamiSmoothedLiftVector_le
        PXY (paperLeftMarginalSeq PXY) (paperRightMarginalSeq PXY) N
        hγ0.le (le_of_lt hγ1) hlam f g hfg
  have hgap :
      |target - source| ≤ C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) := by
    simpa [target, source, d] using
      hrepl_bound τ hτ0 hτhalf f g hfg hInf lam hlam
  have htarget_le :
      target ≤ source + C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) := by
    have hdiff : target - source ≤ |target - source| := le_abs_self _
    linarith
  calc
    target
        ≤ source + C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) := htarget_le
    _ ≤ 12 * lam ^ (2 : ℕ) +
          C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) := by
          linarith

/--
Theorem 6.3 of Mossel's paper, assuming the replacement estimate
`MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementOneSix`: for `0 < α ≤ 1/2`,
`ρ ∈ (0,1)` bounding the maximal correlation of every coordinate and `ε > 0`, there is
`τ ∈ (0, 1/2)` such that every pair of `[0,1]`-valued `f, g` satisfying
`MistPaperLowDegreeInfluence` at `τ` satisfies the two-sided conclusion
`MistPaperTwoFunctionConclusion`.
-/
theorem mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaReplacementOneSix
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
    (hrepl :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementOneSix
        PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaApproxTransferOneSix
      PXY EX EY hα0 hαhalf hρ hε hmax
      (MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferOneSix.of_replacement
        PXY EX EY hrepl)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
