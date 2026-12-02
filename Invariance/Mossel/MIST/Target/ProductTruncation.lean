import Invariance.Mossel.MIST.Target.ProductCloseness
import Invariance.Mossel.MIST.Target.Assembly

/-!
# Raw versus clamped correlated products of Gaussian coefficient targets

Part of the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (MIST, Majority Is Stablest, in Lean names). This file applies the Gaussian
product-clamping estimate of `Invariance.Mossel.MIST.Target.ProductCloseness` to the Gaussian
coefficient targets of a complete source. For these targets the raw product is integrable under the
correlated coupling because the targets have finite Gaussian second moments, so that hypothesis
disappears. As a consequence, the two-sided two-function conclusion follows from product
estimates stated against the raw (unclamped) correlated Gaussian products
(`twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets` and its power-law forms),
at the cost of an extra `ζ + 2 √ζ` in the error.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The raw, unclamped `ρ`-correlated Gaussian product `E[F_j(X) F_l(Y)]` of coordinates `j` and `l`
of the coefficient target.
-/
def gaussianCoefficientTargetRawProduct
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    (ρ : ℝ) (j l : Fin k) : ℝ :=
  gaussianProductStability (gaussianCoeffTargetDim (n + 1) m) ρ
    (gaussianCoefficientTargetCoord Eseq n F j)
    (gaussianCoefficientTargetCoord Eseq n F l)

/--
The product of two complete-source Gaussian coefficient-target coordinates is
integrable under the correlated Gaussian coupling.
-/
theorem integrable_gaussianTargetVectorPrefixEval_coord_mul_coord_bivariate
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (j l : Fin k) :
    Integrable
      (fun xy : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ × ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F
            (Gaussian.projFstPi (n := gaussianCoeffTargetDim (n + 1) m) xy) j *
          gaussianTargetVectorPrefixEval Eseq n F
            (Gaussian.projSndPi (n := gaussianCoeffTargetDim (n + 1) m) xy) l)
      (Gaussian.bivariateGaussianPi (gaussianCoeffTargetDim (n + 1) m) ρ) := by
  let Q := vectorPrefixCoefficientModel Eseq n F
  have hF_meas :
      Measurable fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F x j :=
    measurable_gaussianTargetVectorPrefixEval_coord Eseq n F j
  have hG_meas :
      Measurable fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F x l :=
    measurable_gaussianTargetVectorPrefixEval_coord Eseq n F l
  have hF_sq :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (gaussianTargetVectorPrefixEval Eseq n F x j) ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
    simpa [gaussianTargetVectorPrefixEval, VectorMultilinearCoefficientModel.gaussianTargetEval, Q] using
      (Q.coord j).integrable_gaussianTargetEval_sq
  have hG_sq :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (gaussianTargetVectorPrefixEval Eseq n F x l) ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
    simpa [gaussianTargetVectorPrefixEval, VectorMultilinearCoefficientModel.gaussianTargetEval, Q] using
      (Q.coord l).integrable_gaussianTargetEval_sq
  exact
    integrable_mul_comp_bivariateGaussianPi_of_integrable_sq
      hρ
      (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F x j)
      (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F x l)
      hF_meas hG_meas hF_sq hG_sq

/--
The product of two coefficient-target coordinates is integrable under the
correlated Gaussian coupling.
-/
theorem integrable_gaussianCoefficientTargetCoord_mul_coord_bivariate
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (j l : Fin k) :
    Integrable
      (fun xy : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ × ℝ =>
        gaussianCoefficientTargetCoord Eseq n F j
            (Gaussian.projFstPi (n := gaussianCoeffTargetDim (n + 1) m) xy) *
          gaussianCoefficientTargetCoord Eseq n F l
            (Gaussian.projSndPi (n := gaussianCoeffTargetDim (n + 1) m) xy))
      (Gaussian.bivariateGaussianPi (gaussianCoeffTargetDim (n + 1) m) ρ) := by
  simpa [gaussianCoefficientTargetCoord] using
    integrable_gaussianTargetVectorPrefixEval_coord_mul_coord_bivariate
      Eseq n F hρ j l

/--
If the Gaussian clamp error of coordinates `j, l` of the coefficient target is at most `ζ`, the raw
and clamped correlated Gaussian products differ by at most `ζ + 2 √ζ`.
-/
theorem abs_gaussianCoefficientTargetRawProduct_sub_clamped_le_of_pairTruncMean
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    {ρ ζ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (j l : Fin k)
    (hζ : gaussianCoefficientTargetPairTruncMean Eseq n F j l ≤ ζ) :
    |gaussianCoefficientTargetRawProduct Eseq n F ρ j l -
        gaussianCoefficientTargetProduct Eseq n F ρ j l|
      ≤ ζ + 2 * Real.sqrt ζ := by
  let targetF := gaussianCoefficientTargetCoord Eseq n F j
  let targetG := gaussianCoefficientTargetCoord Eseq n F l
  have H :
      GaussianTargetPairRegular (gaussianCoeffTargetDim (n + 1) m) targetF targetG := by
    simpa [targetF, targetG] using
      gaussianCoefficientTargetPairRegular_coord Eseq n F j l
  have hraw :
      Integrable
        (fun xy : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ × ℝ =>
          targetF (Gaussian.projFstPi (n := gaussianCoeffTargetDim (n + 1) m) xy) *
            targetG (Gaussian.projSndPi (n := gaussianCoeffTargetDim (n + 1) m) xy))
        (Gaussian.bivariateGaussianPi (gaussianCoeffTargetDim (n + 1) m) ρ) := by
    simpa [targetF, targetG] using
      integrable_gaussianCoefficientTargetCoord_mul_coord_bivariate
        Eseq n F hρ j l
  simpa [gaussianCoefficientTargetRawProduct, gaussianCoefficientTargetProduct,
    gaussianCoefficientTargetPairTruncMean, targetF, targetG] using
    FiniteProbabilityMass.abs_gaussianProductStability_sub_gaussianClampedTargetProduct_le_of_pairTargetTruncMean
      (N := gaussianCoeffTargetDim (n + 1) m) hρ targetF targetG H hraw hζ

/--
If `|A - rawProduct| ≤ η` and the Gaussian clamp error is at most `ζ`, then
`|A - clampedProduct| ≤ η + (ζ + 2 √ζ)`.
-/
theorem abs_sub_gaussianCoefficientTargetProduct_le_of_rawProduct_and_pairTruncMean
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    {ρ A η ζ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (j l : Fin k)
    (hraw :
      |A - gaussianCoefficientTargetRawProduct Eseq n F ρ j l| ≤ η)
    (hζ : gaussianCoefficientTargetPairTruncMean Eseq n F j l ≤ ζ) :
    |A - gaussianCoefficientTargetProduct Eseq n F ρ j l|
      ≤ η + (ζ + 2 * Real.sqrt ζ) := by
  have hclamp :=
    abs_gaussianCoefficientTargetRawProduct_sub_clamped_le_of_pairTruncMean
      Eseq n F hρ j l hζ
  calc
    |A - gaussianCoefficientTargetProduct Eseq n F ρ j l|
        =
      |(A - gaussianCoefficientTargetRawProduct Eseq n F ρ j l) +
        (gaussianCoefficientTargetRawProduct Eseq n F ρ j l -
          gaussianCoefficientTargetProduct Eseq n F ρ j l)| := by
          congr 1
          ring
    _ ≤
      |A - gaussianCoefficientTargetRawProduct Eseq n F ρ j l| +
        |gaussianCoefficientTargetRawProduct Eseq n F ρ j l -
          gaussianCoefficientTargetProduct Eseq n F ρ j l| :=
        abs_add_le _ _
    _ ≤ η + (ζ + 2 * Real.sqrt ζ) := by
      linarith

end CompleteFiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
A single threshold for `τ` in the raw-product form of the argument: the minimum of `1/4` and the
power-law thresholds below which the upper and lower product errors are at most `(ε/2)/2` and the
upper and lower clamp errors are at most both `((ε/2)/16)²` and `(ε/2)/8`. Both clamp-error
conditions are needed because the raw-to-clamped comparison costs an extra `ζ + 2 √ζ`.
-/
def completeSourceMistRawTauThreshold
    (ε γ K cχUpper CχUpper cζUpper CζUpper
      cχLower CχLower cζLower CζLower : ℝ) : ℝ :=
  min (1 / 4)
    (min ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
      (min (((((ε / 2) / 16) ^ (2 : ℕ)) / CζUpper) ^
          (K / (cζUpper * γ)))
        (min ((((ε / 2) / 8) / CζUpper) ^ (K / (cζUpper * γ)))
          (min ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
            (min (((((ε / 2) / 16) ^ (2 : ℕ)) / CζLower) ^
                (K / (cζLower * γ)))
              ((((ε / 2) / 8) / CζLower) ^ (K / (cζLower * γ))))))))

/--
Under positive `ε` and positive constants `C`, `completeSourceMistRawTauThreshold` is positive,
below `1/2`, and at most each of the six power-law thresholds of which it is (with `1/4`) the
minimum.
-/
theorem completeSourceMistRawTauThreshold_spec
    {ε γ K cχUpper CχUpper cζUpper CζUpper
      cχLower CχLower cζLower CζLower : ℝ}
    (hε : 0 < ε)
    (hCχUpper : 0 < CχUpper)
    (hCζUpper : 0 < CζUpper)
    (hCχLower : 0 < CχLower)
    (hCζLower : 0 < CζLower) :
    0 <
        completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower ∧
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower < 1 / 2 ∧
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower
        ≤ ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ))) ∧
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower
        ≤ (((((ε / 2) / 16) ^ (2 : ℕ)) / CζUpper) ^
          (K / (cζUpper * γ))) ∧
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower
        ≤ ((((ε / 2) / 8) / CζUpper) ^ (K / (cζUpper * γ))) ∧
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower
        ≤ ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ))) ∧
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower
        ≤ (((((ε / 2) / 16) ^ (2 : ℕ)) / CζLower) ^
          (K / (cζLower * γ))) ∧
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower
        ≤ ((((ε / 2) / 8) / CζLower) ^ (K / (cζLower * γ))) := by
  let tχUpper : ℝ := ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
  let tζUpperSqrt : ℝ := (((((ε / 2) / 16) ^ (2 : ℕ)) / CζUpper) ^
    (K / (cζUpper * γ)))
  let tζUpperLin : ℝ := ((((ε / 2) / 8) / CζUpper) ^
    (K / (cζUpper * γ)))
  let tχLower : ℝ := ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
  let tζLowerSqrt : ℝ := (((((ε / 2) / 16) ^ (2 : ℕ)) / CζLower) ^
    (K / (cζLower * γ)))
  let tζLowerLin : ℝ := ((((ε / 2) / 8) / CζLower) ^
    (K / (cζLower * γ)))
  have htχUpper_pos : 0 < tχUpper := by
    dsimp [tχUpper]
    positivity
  have htζUpperSqrt_pos : 0 < tζUpperSqrt := by
    dsimp [tζUpperSqrt]
    positivity
  have htζUpperLin_pos : 0 < tζUpperLin := by
    dsimp [tζUpperLin]
    positivity
  have htχLower_pos : 0 < tχLower := by
    dsimp [tχLower]
    positivity
  have htζLowerSqrt_pos : 0 < tζLowerSqrt := by
    dsimp [tζLowerSqrt]
    positivity
  have htζLowerLin_pos : 0 < tζLowerLin := by
    dsimp [tζLowerLin]
    positivity
  have hthreshold_eq :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower =
        min (1 / 4)
          (min tχUpper
            (min tζUpperSqrt
              (min tζUpperLin
                (min tχLower (min tζLowerSqrt tζLowerLin))))) := by
    rfl
  have hpos :
      0 <
        completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower := by
    rw [hthreshold_eq]
    exact lt_min (by norm_num)
      (lt_min htχUpper_pos
        (lt_min htζUpperSqrt_pos
          (lt_min htζUpperLin_pos
            (lt_min htχLower_pos
              (lt_min htζLowerSqrt_pos htζLowerLin_pos)))))
  have hlt_half :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower < 1 / 2 := by
    have hle_quarter :
        completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
            cζUpper CζUpper cχLower CχLower cζLower CζLower ≤ 1 / 4 := by
      rw [hthreshold_eq]
      exact min_le_left _ _
    linarith
  have hleχUpper :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower ≤ tχUpper := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hleζUpperSqrt :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower ≤
        tζUpperSqrt := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hleζUpperLin :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower ≤
        tζUpperLin := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
  have hleχLower :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower ≤ tχLower := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
  have hleζLowerSqrt :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower ≤
        tζLowerSqrt := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans
          ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))
  have hleζLowerLin :
      completeSourceMistRawTauThreshold ε γ K cχUpper CχUpper
          cζUpper CζUpper cχLower CχLower cζLower CζLower ≤
        tζLowerLin := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans
          ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))))
  exact
    ⟨hpos, hlt_half, hleχUpper, hleζUpperSqrt, hleζUpperLin,
      hleχLower, hleζLowerSqrt, hleζLowerLin⟩

/--
If `ηχ ≤ ε/2`, `ζ ≤ (ε/16)²` and `ζ ≤ ε/8`, then
`truncReplacementTransferError (ηχ + (ζ + 2 √ζ)) 0 0 ζ ≤ ε`: the raw-to-clamped product comparison
costs `ζ + 2 √ζ`, and the two-mass truncation transfer adds two further `√ζ` terms.
-/
theorem truncReplacementTransferError_le_of_rawProduct_zeta_budget
    {ηχ ζ ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hχ : ηχ ≤ ε / 2)
    (hζsqrt : ζ ≤ (ε / 16) ^ (2 : ℕ))
    (hζlin : ζ ≤ ε / 8) :
    truncReplacementTransferError (ηχ + (ζ + 2 * Real.sqrt ζ)) 0 0 ζ ≤ ε := by
  have hε16_nonneg : 0 ≤ ε / 16 := by positivity
  have hsqrt_le :
      Real.sqrt ζ ≤ ε / 16 := by
    have h := Real.sqrt_le_sqrt hζsqrt
    have hsqrt_sq : Real.sqrt ((ε / 16) ^ (2 : ℕ)) = ε / 16 := by
      rw [Real.sqrt_sq_eq_abs]
      exact abs_of_nonneg hε16_nonneg
    simpa [hsqrt_sq] using h
  unfold truncReplacementTransferError
  nlinarith

/--
Power-law version of `truncReplacementTransferError_le_of_rawProduct_zeta_budget`: if `τ` is below
the thresholds making `Cχ τ^{cχ γ / K} ≤ (ε/2)/2`, `Cζ τ^{cζ γ / K} ≤ ((ε/2)/16)²` and
`Cζ τ^{cζ γ / K} ≤ (ε/2)/8`, the transfer error with `ηχ = Cχ τ^{cχ γ / K}` and
`ζ = Cζ τ^{cζ γ / K}` is at most `ε/2`.
-/
theorem truncReplacementTransferError_le_of_rawProduct_powerLaw_budget
    {ε τ γ K cχ Cχ cζ Cζ : ℝ}
    (hε : 0 < ε)
    (hτ : 0 ≤ τ)
    (hγ : 0 < γ)
    (hK : 0 < K)
    (hcχ : 0 < cχ)
    (hCχ : 0 < Cχ)
    (hcζ : 0 < cζ)
    (hCζ : 0 < Cζ)
    (hτχ :
      τ ≤ ((((ε / 2) / 2) / Cχ) ^ (K / (cχ * γ))))
    (hτζsqrt :
      τ ≤ (((((ε / 2) / 16) ^ (2 : ℕ)) / Cζ) ^
        (K / (cζ * γ))))
    (hτζlin :
      τ ≤ ((((ε / 2) / 8) / Cζ) ^ (K / (cζ * γ)))) :
    truncReplacementTransferError
        (Cχ * τ ^ (cχ * γ / K) +
          (Cζ * τ ^ (cζ * γ / K) +
            2 * Real.sqrt (Cζ * τ ^ (cζ * γ / K))))
        0 0
        (Cζ * τ ^ (cζ * γ / K))
      ≤ ε / 2 := by
  have hχBudget :
      Cχ * τ ^ (cχ * γ / K) ≤ (ε / 2) / 2 := by
    exact
      smoothedPowerLaw_error_le hcχ hCχ hγ hK (by positivity)
        hτ hτχ
  have hζSqrtBudget :
      Cζ * τ ^ (cζ * γ / K) ≤ ((ε / 2) / 16) ^ (2 : ℕ) := by
    exact
      smoothedPowerLaw_error_le hcζ hCζ hγ hK (by positivity)
        hτ hτζsqrt
  have hζLinBudget :
      Cζ * τ ^ (cζ * γ / K) ≤ (ε / 2) / 8 := by
    exact
      smoothedPowerLaw_error_le hcζ hCζ hγ hK (by positivity)
        hτ hτζlin
  exact
    truncReplacementTransferError_le_of_rawProduct_zeta_budget
      (ε := ε / 2) (by positivity) hχBudget hζSqrtBudget hζLinBudget

/--
The two-sided two-function conclusion from product estimates stated against the raw coefficient
Gaussian products: each raw product error `ηχ` is converted into a clamped one
`ηχ + (ζ + 2 √ζ)` using the clamp error bound `ζ`, and then
`twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets` applies.
-/
theorem twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (f g smoothedF smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1)
    (hmeanF :
      (tensorPrefixMass PR (n + 1)).avg smoothedF =
        (tensorPrefixMass PR (n + 1)).avg f)
    (hmeanG :
      (tensorPrefixMass PR (n + 1)).avg smoothedG =
        (tensorPrefixMass PR (n + 1)).avg g)
    (hsmoothProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2)
    {ηχUpperRaw ζUpper ηχLowerRaw ζLower : ℝ}
    (hbudgetUpper :
      truncReplacementTransferError
          (ηχUpperRaw + (ζUpper + 2 * Real.sqrt ζUpper)) 0 0 ζUpper
        ≤ ε / 2)
    (hbudgetLower :
      truncReplacementTransferError
          (ηχLowerRaw + (ζLower + 2 * Real.sqrt ζLower)) 0 0 ζLower
        ≤ ε / 2)
    (hupperRawProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetRawProduct
            ER (n + 1) (pairVector smoothedF smoothedG) ρ 0 1|
        ≤ ηχUpperRaw)
    (hupperTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (pairVector smoothedF smoothedG) 0 1 ≤ ζUpper)
    (hlowerRawProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetRawProduct
            ER (n + 1) (complementPairVector smoothedF smoothedG) ρ 0 1|
        ≤ ηχLowerRaw)
    (hlowerTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (complementPairVector smoothedF smoothedG) 0 1 ≤ ζLower) :
    CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  have hupperProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (pairVector smoothedF smoothedG) ρ 0 1|
        ≤ ηχUpperRaw + (ζUpper + 2 * Real.sqrt ζUpper) := by
    exact
      CompleteFiniteOrthonormalEnsemble.abs_sub_gaussianCoefficientTargetProduct_le_of_rawProduct_and_pairTruncMean
        ER (n + 1) (pairVector smoothedF smoothedG) hρ 0 1
        hupperRawProduct hupperTrunc
  have hlowerProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (complementPairVector smoothedF smoothedG) ρ 0 1|
        ≤ ηχLowerRaw + (ζLower + 2 * Real.sqrt ζLower) := by
    exact
      CompleteFiniteOrthonormalEnsemble.abs_sub_gaussianCoefficientTargetProduct_le_of_rawProduct_and_pairTruncMean
        ER (n + 1) (complementPairVector smoothedF smoothedG) hρ 0 1
        hlowerRawProduct hlowerTrunc
  exact
    twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets
      PR ER hρ f g smoothedF smoothedG
      hsmoothedF hsmoothedG hmeanF hmeanG hsmoothProduct
      (ηχUpper := ηχUpperRaw + (ζUpper + 2 * Real.sqrt ζUpper))
      (ζUpper := ζUpper)
      (ηχLower := ηχLowerRaw + (ζLower + 2 * Real.sqrt ζLower))
      (ζLower := ζLower)
      hbudgetUpper hbudgetLower hupperProduct hupperTrunc
      hlowerProduct hlowerTrunc

/--
Power-law form of `twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets`, the
raw-product analogue of `twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets_powerLaw`.
Each clamp error must satisfy two `τ` conditions (a square-root and a linear one) to absorb the
raw-to-clamped product comparison.
-/
theorem twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets_powerLaw
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hτpos : 0 < τ)
    (hγ : 0 < γ)
    (hK : 0 < K)
    (hcχUpper : 0 < cχUpper)
    (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper)
    (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower)
    (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower)
    (hCζLower : 0 < CζLower)
    (hτχUpper :
      τ ≤ ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ))))
    (hτζUpperSqrt :
      τ ≤ (((((ε / 2) / 16) ^ (2 : ℕ)) / CζUpper) ^
        (K / (cζUpper * γ))))
    (hτζUpperLin :
      τ ≤ ((((ε / 2) / 8) / CζUpper) ^ (K / (cζUpper * γ))))
    (hτχLower :
      τ ≤ ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ))))
    (hτζLowerSqrt :
      τ ≤ (((((ε / 2) / 16) ^ (2 : ℕ)) / CζLower) ^
        (K / (cζLower * γ))))
    (hτζLowerLin :
      τ ≤ ((((ε / 2) / 8) / CζLower) ^ (K / (cζLower * γ))))
    (f g smoothedF smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1)
    (hmeanF :
      (tensorPrefixMass PR (n + 1)).avg smoothedF =
        (tensorPrefixMass PR (n + 1)).avg f)
    (hmeanG :
      (tensorPrefixMass PR (n + 1)).avg smoothedG =
        (tensorPrefixMass PR (n + 1)).avg g)
    (hsmoothProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2)
    (hupperRawProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetRawProduct
            ER (n + 1) (pairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hupperTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (pairVector smoothedF smoothedG) 0 1
          ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hlowerRawProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetRawProduct
            ER (n + 1) (complementPairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hlowerTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (complementPairVector smoothedF smoothedG) 0 1
          ≤ CζLower * τ ^ (cζLower * γ / K)) :
    CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  have hτnonneg : 0 ≤ τ := hτpos.le
  have hbudgetUpper :
      truncReplacementTransferError
          (CχUpper * τ ^ (cχUpper * γ / K) +
            (CζUpper * τ ^ (cζUpper * γ / K) +
              2 * Real.sqrt (CζUpper * τ ^ (cζUpper * γ / K))))
          0 0
          (CζUpper * τ ^ (cζUpper * γ / K))
        ≤ ε / 2 := by
    exact
      truncReplacementTransferError_le_of_rawProduct_powerLaw_budget
        hε hτnonneg hγ hK hcχUpper hCχUpper hcζUpper hCζUpper
        hτχUpper hτζUpperSqrt hτζUpperLin
  have hbudgetLower :
      truncReplacementTransferError
          (CχLower * τ ^ (cχLower * γ / K) +
            (CζLower * τ ^ (cζLower * γ / K) +
              2 * Real.sqrt (CζLower * τ ^ (cζLower * γ / K))))
          0 0
          (CζLower * τ ^ (cζLower * γ / K))
        ≤ ε / 2 := by
    exact
      truncReplacementTransferError_le_of_rawProduct_powerLaw_budget
        hε hτnonneg hγ hK hcχLower hCχLower hcζLower hCζLower
        hτχLower hτζLowerSqrt hτζLowerLin
  exact
    twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets
      PR ER hρ f g smoothedF smoothedG
      hsmoothedF hsmoothedG hmeanF hmeanG hsmoothProduct
      (ηχUpperRaw := CχUpper * τ ^ (cχUpper * γ / K))
      (ζUpper := CζUpper * τ ^ (cζUpper * γ / K))
      (ηχLowerRaw := CχLower * τ ^ (cχLower * γ / K))
      (ζLower := CζLower * τ ^ (cζLower * γ / K))
      hbudgetUpper hbudgetLower hupperRawProduct hupperTrunc
      hlowerRawProduct hlowerTrunc

/--
`twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets_powerLaw` with the six `τ`
conditions replaced by the single condition `τ ≤ completeSourceMistRawTauThreshold ...`.
-/
theorem twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets_powerLaw_threshold
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hτpos : 0 < τ)
    (hγ : 0 < γ)
    (hK : 0 < K)
    (hcχUpper : 0 < cχUpper)
    (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper)
    (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower)
    (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower)
    (hCζLower : 0 < CζLower)
    (hτle :
      τ ≤
        completeSourceMistRawTauThreshold ε γ K
          cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower)
    (f g smoothedF smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1)
    (hmeanF :
      (tensorPrefixMass PR (n + 1)).avg smoothedF =
        (tensorPrefixMass PR (n + 1)).avg f)
    (hmeanG :
      (tensorPrefixMass PR (n + 1)).avg smoothedG =
        (tensorPrefixMass PR (n + 1)).avg g)
    (hsmoothProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2)
    (hupperRawProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetRawProduct
            ER (n + 1) (pairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hupperTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (pairVector smoothedF smoothedG) 0 1
          ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hlowerRawProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetRawProduct
            ER (n + 1) (complementPairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hlowerTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (complementPairVector smoothedF smoothedG) 0 1
          ≤ CζLower * τ ^ (cζLower * γ / K)) :
    CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  have hthreshold :=
    completeSourceMistRawTauThreshold_spec
      (ε := ε) (γ := γ) (K := K)
      (cχUpper := cχUpper) (CχUpper := CχUpper)
      (cζUpper := cζUpper) (CζUpper := CζUpper)
      (cχLower := cχLower) (CχLower := CχLower)
      (cζLower := cζLower) (CζLower := CζLower)
      hε hCχUpper hCζUpper hCχLower hCζLower
  exact
    twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientRawTargets_powerLaw
      PR ER hρ hε hτpos hγ hK
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower
      (hτle.trans hthreshold.2.2.1)
      (hτle.trans hthreshold.2.2.2.1)
      (hτle.trans hthreshold.2.2.2.2.1)
      (hτle.trans hthreshold.2.2.2.2.2.1)
      (hτle.trans hthreshold.2.2.2.2.2.2.1)
      (hτle.trans hthreshold.2.2.2.2.2.2.2)
      f g smoothedF smoothedG hsmoothedF hsmoothedG
      hmeanF hmeanG hsmoothProduct hupperRawProduct hupperTrunc
      hlowerRawProduct hlowerTrunc

end FiniteProbabilityMass

end

end Invariance.Mossel
