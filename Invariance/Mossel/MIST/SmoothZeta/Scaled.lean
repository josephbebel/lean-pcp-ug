import Invariance.Mossel.MIST.SmoothZeta.Assembly

/-!
# Smooth-`ζ` estimates with a scaled degree denominator for Theorem 6.3

Part of the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (a Majority Is Stablest type bound, MIST in Lean names). The explicit constants of the
invariance principle (Theorem 4.1, called CJ in Lean names) give an exponential base `A` with
`log A + 1 ≤ B · log(1/α)` for some fixed `B ≥ 1`, not necessarily with `B = 1`. The paper's
conclusion is unchanged: the exponent constant in `τ^{Ω(γ / log(1/α))}` absorbs `B`.

This file states the smooth Gaussian `ζ` estimates with the low-degree cutoff chosen with
denominator `B · log(1/α)` and smoothing constant `1/6`, shows that they imply the low-degree
Gaussian `ζ` power bound (with exponent constant `(1/6)/B`), and derives Theorem 6.3 from the
scaled finite-to-Gaussian replacement estimate
(`mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaReplacementScaled`).
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

lemma smoothedTruncationPowerDegree_oneSix_mul_eq
    {B K τ : ℝ} (hB : 0 < B) :
    smoothedTruncationPowerDegree (1 / 6) (B * K) τ =
      smoothedTruncationPowerDegree ((1 / 6) / B) K τ := by
  unfold smoothedTruncationPowerDegree
  congr 1
  field_simp [ne_of_gt hB]

lemma oneSix_div_mul_exponent_eq
    {B K γ : ℝ} (hB : 0 < B) :
    (1 / 6 : ℝ) * γ / (B * K) =
      ((1 / 6 : ℝ) / B) * γ / K := by
  field_simp [ne_of_gt hB]

/--
For `B ≥ 1`, `0 < α ≤ 1/2` and `0 < τ < 1/2`, the degree
`smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ` is at most `mistPaperLowDegreeCutoff α τ`.
-/
theorem smoothedTruncationPowerDegree_oneSix_scaled_le_mistPaperLowDegreeCutoff
    {B α τ : ℝ}
    (hB1 : 1 ≤ B)
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hτ0 : 0 < τ)
    (hτhalf : τ < 1 / 2) :
    smoothedTruncationPowerDegree (1 / 6) (B * Real.log (1 / α)) τ
      ≤ mistPaperLowDegreeCutoff α τ := by
  have hBpos : 0 < B := by linarith
  have hc_le_oneSix : ((1 / 6 : ℝ) / B) ≤ 1 / 6 := by
    rw [div_le_iff₀ hBpos]
    nlinarith
  have hc :
      ((1 / 6 : ℝ) / B) ≤ (Real.log (1 / α)) ^ (2 : ℕ) :=
    hc_le_oneSix.trans
      (one_six_le_log_inv_sq_of_le_half hα0 hαhalf)
  rw [smoothedTruncationPowerDegree_oneSix_mul_eq hBpos]
  exact
    smoothedTruncationPowerDegree_le_mistPaperLowDegreeCutoff
      hα0 hαhalf hτ0 hτhalf hc

/--
The smooth Gaussian `ζ` estimate with scaled degree denominator, used as a hypothesis: for every
`0 < γ < 1` there are `B > 0`, `A > 1` with `log A + 1 ≤ B log(1/α)`, and `C₀, C₁ ≥ 0` such that
for every `0 < τ < 1/2`, every `[0, 1]`-valued pair `f, g` with low-degree influences at most `τ`,
and every `λ > 0`, the Gaussian smooth `ζ_λ` mean of the degree-`≤ d` part of the SVD-changed,
Bonami-smoothed two-coordinate model is at most `C₀ λ² + C₁ A^d λ⁻¹ √τ`, where
`d = smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ`.

The resulting power-law exponent is `((1/6)/B) γ / log(1/α)`, still of the paper's form
`Ω(γ / log(1/α))` when `B` depends only on the fixed parameters.
-/
def MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferScaled
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ B A C₀ C₁ : ℝ,
      0 < B ∧ 1 < A ∧
      Real.log A + 1 ≤ B * Real.log (1 / α) ∧
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ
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
The scaled smooth estimate `MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferScaled`
implies the low-degree Gaussian `ζ` power bound
`MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer`, with exponent constant divided by
the scale `B`.
-/
theorem mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smoothApproxScaled
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hsmooth :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferScaled
        PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hsmooth γ hγ0 hγ1 with
    ⟨B, A, C₀, C₁, hB, hA, hK, hC₀, hC₁, hsmooth_bound⟩
  rcases
      VectorMultilinearCoefficientModel.exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_oneSix
        (n := N + 1) (m := m) (k := 2) hA hK hC₀ hC₁ with
    ⟨C, hC, hpower⟩
  refine ⟨(1 / 6) / B, C, by positivity, hC, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf
  let dScaled := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let dPaper := smoothedTruncationPowerDegree
    ((1 / 6) / B) (Real.log (1 / α)) τ
  have hd : dScaled = dPaper := by
    exact smoothedTruncationPowerDegree_oneSix_mul_eq
      (B := B) (K := Real.log (1 / α)) (τ := τ) hB
  let Q := mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g
  have hsmoothQ :
      ∀ lam : ℝ, 0 < lam →
        (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam
          ≤ C₀ * lam ^ (2 : ℕ) +
            C₁ * A ^ dScaled * ((1 / lam) * Real.sqrt τ) := by
    intro lam hlam
    simpa [Q, dScaled] using
      hsmooth_bound τ hτ0 hτhalf f g hfg hInf lam hlam
  have h :=
    hpower Q γ τ hγ0 hγ1 hτ0 hτhalf hsmoothQ
  have hexp :
      (1 / 6 : ℝ) * γ / (B * Real.log (1 / α)) =
        ((1 / 6 : ℝ) / B) * γ / Real.log (1 / α) :=
    oneSix_div_mul_exponent_eq (B := B) (K := Real.log (1 / α)) (γ := γ) hB
  change
    (Q.lowDegreePart dPaper).gaussianZetaMean
      ≤ C * τ ^ (((1 / 6 : ℝ) / B) * γ / Real.log (1 / α))
  rw [← hd, ← hexp]
  simpa [Q, dScaled, VectorMultilinearCoefficientModel.gaussianZetaMean] using h

/--
The scaled finite-to-Gaussian replacement estimate for the smooth `ζ_λ` mean, used as a
hypothesis: with `B, A, C₁` and `d` as in
`MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferScaled`, the Gaussian low-degree
smooth `ζ_λ` mean differs from the finite source mean `mistPaperPairSourceSmoothZetaMean` by at
most `C₁ A^d λ⁻¹ √τ`.
-/
def MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ B A C₁ : ℝ,
      0 < B ∧ 1 < A ∧
      Real.log A + 1 ≤ B * Real.log (1 / α) ∧
      0 ≤ C₁ ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ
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
The scaled replacement estimate implies the scaled smooth Gaussian `ζ` estimate with `C₀ = 12`,
since the finite source smooth `ζ_λ` mean is at most `12 λ²`.
-/
theorem MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferScaled.of_replacement
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hrepl :
      MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled
        PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferScaled
      PXY EX EY N α := by
  intro γ hγ0 hγ1
  rcases hrepl γ hγ0 hγ1 with
    ⟨B, A, C₁, hB, hA, hK, hC₁, hrepl_bound⟩
  refine ⟨B, A, 12, C₁, hB, hA, hK, by norm_num, hC₁, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf lam hlam
  let d := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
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
Theorem 6.3 of Mossel, conditional on the scaled finite-to-Gaussian replacement estimate
`MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled`: for `0 < α ≤ 1/2`, `0 < ρ < 1`,
`ε > 0` and maximal correlations at most `ρ`, there is `0 < τ < 1/2` such that every
`[0, 1]`-valued pair `f, g` with low-degree influences at most `τ` satisfies
`MistPaperTwoFunctionConclusion PXY N ρ ε f g`.
-/
theorem mossel_thm_MIST_paper_from_lowDegreeSmoothGaussianZetaReplacementScaled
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
      MistPaperDiagonalGaussianLowDegreeSmoothZetaReplacementScaled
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
      (mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_smoothApproxScaled
        PXY EX EY
        (MistPaperDiagonalGaussianLowDegreeSmoothZetaApproxTransferScaled.of_replacement
          PXY EX EY hrepl))

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
