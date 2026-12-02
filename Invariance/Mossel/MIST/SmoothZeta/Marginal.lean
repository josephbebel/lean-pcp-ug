import Invariance.Mossel.MIST.SmoothZeta.Inputs
import Invariance.Mossel.MIST.SmoothZeta.Split

/-!
# Splitting the smooth-`ζ` replacement estimate into the two marginals

The smoothed truncation `ζ_λ` of a pair is the sum of the scalar `ζ_λ` of its two coordinates, so
the two-coordinate replacement estimate in the proof of Theorem 6.3 of Mossel, *Gaussian bounds
for noise correlation of functions* splits into a left and a right scalar estimate. This file
defines the scalar finite and Gaussian expectations, proves the finite bounds `≤ 6 λ²`, and shows
that the two scalar replacement estimates (`MistPaperMarginalLowDegreeSmoothZetaReplacementScaled`)
imply the two-coordinate one and hence Theorem 6.3.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The finite expectation of the scalar `ζ_λ = mooExplicitZeta lam` of the `γ`-Bonami-smoothed
`f` under the left marginal product measure. -/
def mistPaperLeftSourceScalarSmoothZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (lam : ℝ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass (paperLeftMarginalSeq PXY) N).avg
    (fun x =>
      UniqueGames.mooExplicitZeta lam
        (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f x))

/-- The finite expectation of the scalar `ζ_λ = mooExplicitZeta lam` of the `γ`-Bonami-smoothed
`g` under the right marginal product measure. -/
def mistPaperRightSourceScalarSmoothZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (γ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (lam : ℝ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass (paperRightMarginalSeq PXY) N).avg
    (fun y =>
      UniqueGames.mooExplicitZeta lam
        (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g y))

/--
For `[0,1]`-valued `f`, `0 ≤ γ ≤ 1` and `λ > 0`, the left finite expectation of the scalar
`ζ_λ` is at most `6 λ²`.
-/
theorem mistPaperLeftSourceScalarSmoothZetaMean_le_six_lam_sq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlam : 0 < lam)
    (f : NonemptyTensorPowerType X N → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType X N, 0 ≤ f x ∧ f x ≤ 1) :
    mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam
      ≤ 6 * lam ^ (2 : ℕ) := by
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsmooth :
      ∀ x : NonemptyTensorPowerType X N,
        0 ≤ pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f x ∧
          pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f x ≤ 1 := by
    intro x
    simpa [pairBonamiSmoothedLeft] using
      FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        hη0 hη1 N (paperLeftMarginalSeq PXY) f hf x
  simpa [mistPaperLeftSourceScalarSmoothZetaMean] using
    FiniteProbabilityMass.avg_mooExplicitZeta_le_of_mem_Icc
      (FiniteProbabilityMass.tensorPrefixMass (paperLeftMarginalSeq PXY) N)
      hlam
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
      hsmooth

/--
For `[0,1]`-valued `g`, `0 ≤ γ ≤ 1` and `λ > 0`, the right finite expectation of the scalar
`ζ_λ` is at most `6 λ²`.
-/
theorem mistPaperRightSourceScalarSmoothZetaMean_le_six_lam_sq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlam : 0 < lam)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hg : ∀ y : NonemptyTensorPowerType Y N, 0 ≤ g y ∧ g y ≤ 1) :
    mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam
      ≤ 6 * lam ^ (2 : ℕ) := by
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsmooth :
      ∀ y : NonemptyTensorPowerType Y N,
        0 ≤ pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g y ∧
          pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g y ≤ 1 := by
    intro y
    simpa [pairBonamiSmoothedRight] using
      FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        hη0 hη1 N (paperRightMarginalSeq PXY) g hg y
  simpa [mistPaperRightSourceScalarSmoothZetaMean] using
    FiniteProbabilityMass.avg_mooExplicitZeta_le_of_mem_Icc
      (FiniteProbabilityMass.tensorPrefixMass (paperRightMarginalSeq PXY) N)
      hlam
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
      hsmooth

/-- The Gaussian expectation of the scalar `ζ_λ` of the degree-`≤ d` part of the
`γ`-Bonami-smoothed `f`, expanded in the SVD-changed left bases. -/
def mistPaperLeftLowDegreeGaussianSmoothZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (d : ℕ) (lam : ℝ) : ℝ :=
  MultilinearCoefficientModel.gaussianSmoothZetaMean
    ((pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).lowDegreePart d)
    lam

/-- The Gaussian expectation of the scalar `ζ_λ` of the degree-`≤ d` part of the
`γ`-Bonami-smoothed `g`, expanded in the SVD-changed right bases. -/
def mistPaperRightLowDegreeGaussianSmoothZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (γ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (d : ℕ) (lam : ℝ) : ℝ :=
  MultilinearCoefficientModel.gaussianSmoothZetaMean
    ((pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).lowDegreePart d)
    lam

theorem mistPaperPairSourceSmoothZetaMean_eq_scalar_sum
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (γ lam : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    mistPaperPairSourceSmoothZetaMean PXY N γ f g lam
      =
    mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam +
      mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam := by
  simpa [mistPaperLeftSourceScalarSmoothZetaMean,
    mistPaperRightSourceScalarSmoothZetaMean] using
    mistPaperPairSourceSmoothZetaMean_eq_marginal_sum PXY N γ lam f g

theorem mistPaperSVDChangedLowDegreeGaussianSmoothZetaMean_eq_scalar_sum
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
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
        ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
        lam
      =
    mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam +
      mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam := by
  simpa [mistPaperLeftLowDegreeGaussianSmoothZetaMean,
    mistPaperRightLowDegreeGaussianSmoothZetaMean] using
    mistPaperSVDChangedLowDegreeGaussianSmoothZetaMean_eq_marginal_sum
      PXY EX EY γ f g d hlam

/--
The scalar replacement estimates for the two marginals, as a proposition: for every `γ ∈ (0,1)`
there are `B ≥ 1`, `A > 1` with `log A + 1 ≤ B log(1/α)` and `C ≥ 0` such that, for all
`τ ∈ (0, 1/2)`, all `[0,1]`-valued `f, g` satisfying `MistPaperLowDegreeInfluence` at `τ` and all
`λ > 0`, the left and the right Gaussian expectations of `ζ_λ` each differ from the corresponding
finite expectations by at most `C A^d λ⁻¹ √τ`, where
`d = smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ`. It is established from scalar hybrid
certificates in `MistPaperMarginalLowDegreeSmoothZetaReplacementScaled.of_scalarHybridAvailability`.
-/
def MistPaperMarginalLowDegreeSmoothZetaReplacementScaled
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ B A C : ℝ,
      1 ≤ B ∧ 1 < A ∧
      Real.log A + 1 ≤ B * Real.log (1 / α) ∧
      0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
          ∀ lam : ℝ, 0 < lam →
            |mistPaperLeftLowDegreeGaussianSmoothZetaMean
                PXY EX EY N γ f d lam -
              mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam|
              ≤ C * A ^ d * ((1 / lam) * Real.sqrt τ) ∧
            |mistPaperRightLowDegreeGaussianSmoothZetaMean
                PXY EX EY N γ g d lam -
              mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam|
              ≤ C * A ^ d * ((1 / lam) * Real.sqrt τ)

/--
The scalar replacement estimates for the two marginals imply the two-coordinate replacement
estimate `MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled`, with constant `2C`.
-/
theorem MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled.of_marginal
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hmarg :
      MistPaperMarginalLowDegreeSmoothZetaReplacementScaled
        PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled
      PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hmarg γ hγ0 hγ1 with
    ⟨B, A, C, hB1, hA, hK, hC, hbound⟩
  refine ⟨B, A, 2 * C, by linarith, hA, hK, mul_nonneg (by norm_num) hC, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf lam hlam
  let d := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let gLeft := mistPaperLeftLowDegreeGaussianSmoothZetaMean
    PXY EX EY N γ f d lam
  let gRight := mistPaperRightLowDegreeGaussianSmoothZetaMean
    PXY EX EY N γ g d lam
  let sLeft := mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam
  let sRight := mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam
  let err := C * A ^ d * ((1 / lam) * Real.sqrt τ)
  have htarget :
      VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
          ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
          lam =
        gLeft + gRight := by
    simpa [gLeft, gRight, d] using
      mistPaperSVDChangedLowDegreeGaussianSmoothZetaMean_eq_scalar_sum
        PXY EX EY γ f g d hlam
  have hsource :
      mistPaperPairSourceSmoothZetaMean PXY N γ f g lam = sLeft + sRight := by
    simpa [sLeft, sRight] using
      mistPaperPairSourceSmoothZetaMean_eq_scalar_sum PXY N γ lam f g
  rcases hbound τ hτ0 hτhalf f g hfg hInf lam hlam with ⟨hleft, hright⟩
  have hleft' : |gLeft - sLeft| ≤ err := by
    simpa [gLeft, sLeft, err, d] using hleft
  have hright' : |gRight - sRight| ≤ err := by
    simpa [gRight, sRight, err, d] using hright
  calc
    |VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
          ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
          lam -
        mistPaperPairSourceSmoothZetaMean PXY N γ f g lam|
        =
      |(gLeft - sLeft) + (gRight - sRight)| := by
        rw [htarget, hsource]
        ring_nf
    _ ≤ |gLeft - sLeft| + |gRight - sRight| := abs_add_le _ _
    _ ≤ err + err := by
        exact add_le_add hleft' hright'
    _ =
      (2 * C) * A ^ d * ((1 / lam) * Real.sqrt τ) := by
        dsimp [err]
        ring

/--
Theorem 6.3 of Mossel's paper, assuming the scalar replacement estimates
`MistPaperMarginalLowDegreeSmoothZetaReplacementScaled`: for `0 < α ≤ 1/2`, `ρ ∈ (0,1)` bounding
the maximal correlation of every coordinate and `ε > 0`, there is `τ ∈ (0, 1/2)` such that every
pair of `[0,1]`-valued `f, g` satisfying `MistPaperLowDegreeInfluence` at `τ` satisfies
`MistPaperTwoFunctionConclusion`.
-/
theorem mossel_thm_MIST_paper_from_marginalLowDegreeSmoothZetaReplacementScaled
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
    (hmarg :
      MistPaperMarginalLowDegreeSmoothZetaReplacementScaled
        PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaReplacementScaled
      PXY EX EY hα0 hαhalf hρ hε hmax
      (MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled.of_marginal
        PXY EX EY hmarg)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
