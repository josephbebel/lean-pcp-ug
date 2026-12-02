import Invariance.Mossel.MIST.Target.Borell
import Invariance.Mossel.MIST.Transfer.TwoMassTrunc
import Gaussian.Measure.CauchySchwarz

/-!
# Gaussian target truncation transfer for MIST

This file is the Gaussian-target analogue of `Invariance.Mossel.MIST.Transfer.TwoMassTrunc`, in
the proof of Theorem 6.3 (Majority is Stablest, MIST) of Mossel, *Gaussian bounds for noise
correlation of functions*. The smoothed theorem's `χ = truncProd` estimate already compares the
finite source product with the clamped target product. The remaining target-side step is the
`ζ = trunc` estimate: it controls the shift from raw Gaussian target means to clamped Gaussian
target means by Cauchy-Schwarz.

The last theorem of the file combines these `χ`/`ζ` hypotheses with the Gaussian Borell target
step from `Invariance.Mossel.MIST.Target.Borell`.
-/

namespace Invariance.Mossel

open MeasureTheory
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Regularity needed to use a Gaussian target in the `ζ` step: `F` is measurable and
Gaussian-integrable, and `(F - clamp01 F)^2` is Gaussian-integrable.
-/
structure GaussianTargetRegular (N : ℕ) (F : (Fin N → ℝ) → ℝ) : Prop where
  measurable : Measurable F
  integrable : Integrable F (gaussianPi N)
  clampErrorSquareIntegrable :
    Integrable (fun x : Fin N → ℝ => (F x - clamp01 (F x)) ^ (2 : ℕ)) (gaussianPi N)

/-- Regularity for a two-coordinate Gaussian replacement target. -/
structure GaussianTargetPairRegular (N : ℕ)
    (F G : (Fin N → ℝ) → ℝ) : Prop where
  left : GaussianTargetRegular N F
  right : GaussianTargetRegular N G

/--
Gaussian `ζ` contribution of one target coordinate: the Gaussian mean of
`(F - clamp01 F)^2`, the squared distance of `F` to `[0,1]`.
-/
def gaussianClampSecondError (N : ℕ)
    (F : (Fin N → ℝ) → ℝ) : ℝ :=
  gaussianMean N (fun x : Fin N → ℝ => (F x - clamp01 (F x)) ^ (2 : ℕ))

/-- Gaussian two-coordinate `ζ = trunc` target budget. -/
def gaussianPairTargetTruncMean (N : ℕ)
    (F G : (Fin N → ℝ) → ℝ) : ℝ :=
  gaussianClampSecondError N F + gaussianClampSecondError N G

theorem gaussianClampSecondError_nonneg
    (N : ℕ) (F : (Fin N → ℝ) → ℝ) :
    0 ≤ gaussianClampSecondError N F := by
  unfold gaussianClampSecondError gaussianMean
  exact integral_nonneg_of_ae (by
    filter_upwards with x
    exact sq_nonneg (F x - clamp01 (F x)))

theorem gaussianClampSecondError_left_le_pairTargetTruncMean
    (N : ℕ) (F G : (Fin N → ℝ) → ℝ) :
    gaussianClampSecondError N F ≤ gaussianPairTargetTruncMean N F G := by
  have hG := gaussianClampSecondError_nonneg N G
  unfold gaussianPairTargetTruncMean
  linarith

theorem gaussianClampSecondError_right_le_pairTargetTruncMean
    (N : ℕ) (F G : (Fin N → ℝ) → ℝ) :
    gaussianClampSecondError N G ≤ gaussianPairTargetTruncMean N F G := by
  have hF := gaussianClampSecondError_nonneg N F
  unfold gaussianPairTargetTruncMean
  linarith

/--
Gaussian Cauchy-Schwarz postprocessing for one target coordinate:
the `ζ` second moment controls the mean shift caused by clamping to `[0,1]`.
-/
theorem abs_gaussianMean_sub_gaussianClampedTargetMean_le_sqrt_secondError
    {N : ℕ} (F : (Fin N → ℝ) → ℝ)
    (H : GaussianTargetRegular N F) :
    |gaussianMean N F - gaussianClampedTargetMean N F|
      ≤ Real.sqrt (gaussianClampSecondError N F) := by
  let γN := gaussianPi N
  let Fc : (Fin N → ℝ) → ℝ := fun x => clamp01 (F x)
  let diff : (Fin N → ℝ) → ℝ := fun x => F x - Fc x
  have hFc_meas : Measurable Fc := by
    simpa [Fc] using measurable_clamp01_comp H.measurable
  have hFc_int : Integrable Fc γN := by
    refine Integrable.of_bound hFc_meas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    have h := clamp01_mem_Icc (F x)
    have habs : |clamp01 (F x)| ≤ 1 := by
      rw [abs_of_nonneg h.1]
      exact h.2
    simpa [Fc, Real.norm_eq_abs] using habs
  have hdiff_aemeas : AEStronglyMeasurable diff γN := by
    exact (H.measurable.sub hFc_meas).aestronglyMeasurable
  have hmean_eq :
      gaussianMean N F - gaussianClampedTargetMean N F =
        ∫ x : Fin N → ℝ, diff x ∂γN := by
    unfold gaussianClampedTargetMean gaussianMean
    change (∫ x : Fin N → ℝ, F x ∂γN) -
        (∫ x : Fin N → ℝ, Fc x ∂γN) =
      ∫ x : Fin N → ℝ, diff x ∂γN
    rw [integral_sub H.integrable hFc_int]
  have h_abs_integral :
      |∫ x : Fin N → ℝ, diff x ∂γN|
        ≤ ∫ x : Fin N → ℝ, |diff x| ∂γN := by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := γN) (f := diff))
  have h_cs :
      (∫ x : Fin N → ℝ, |diff x| ∂γN)
        ≤ Real.sqrt (∫ x : Fin N → ℝ, (diff x) ^ (2 : ℕ) ∂γN) := by
    simpa [γN, diff, Fc] using
      Gaussian.integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure
        γN diff hdiff_aemeas H.clampErrorSquareIntegrable
  calc
    |gaussianMean N F - gaussianClampedTargetMean N F|
        = |∫ x : Fin N → ℝ, diff x ∂γN| := by
          rw [hmean_eq]
    _ ≤ ∫ x : Fin N → ℝ, |diff x| ∂γN := h_abs_integral
    _ ≤ Real.sqrt (∫ x : Fin N → ℝ, (diff x) ^ (2 : ℕ) ∂γN) := h_cs
    _ = Real.sqrt (gaussianClampSecondError N F) := by
          unfold gaussianClampSecondError gaussianMean
          change
            Real.sqrt (∫ x : Fin N → ℝ, (diff x) ^ (2 : ℕ) ∂γN) =
              Real.sqrt (∫ x : Fin N → ℝ,
                (F x - clamp01 (F x)) ^ (2 : ℕ) ∂γN)
          rfl

theorem abs_gaussianMean_sub_gaussianClampedTargetMean_le_sqrt_of_secondError_le
    {N : ℕ} (F : (Fin N → ℝ) → ℝ)
    (H : GaussianTargetRegular N F) {ζ : ℝ}
    (hζ : gaussianClampSecondError N F ≤ ζ) :
    |gaussianMean N F - gaussianClampedTargetMean N F|
      ≤ Real.sqrt ζ := by
  exact
    (abs_gaussianMean_sub_gaussianClampedTargetMean_le_sqrt_secondError F H).trans
      (Real.sqrt_le_sqrt hζ)

theorem abs_gaussianMean_left_sub_clamped_le_sqrt_of_pairTargetTruncMean_le
    {N : ℕ} (F G : (Fin N → ℝ) → ℝ)
    (H : GaussianTargetPairRegular N F G) {ζ : ℝ}
    (hζ : gaussianPairTargetTruncMean N F G ≤ ζ) :
    |gaussianMean N F - gaussianClampedTargetMean N F|
      ≤ Real.sqrt ζ := by
  exact
    abs_gaussianMean_sub_gaussianClampedTargetMean_le_sqrt_of_secondError_le
      F H.left ((gaussianClampSecondError_left_le_pairTargetTruncMean N F G).trans hζ)

theorem abs_gaussianMean_right_sub_clamped_le_sqrt_of_pairTargetTruncMean_le
    {N : ℕ} (F G : (Fin N → ℝ) → ℝ)
    (H : GaussianTargetPairRegular N F G) {ζ : ℝ}
    (hζ : gaussianPairTargetTruncMean N F G ≤ ζ) :
    |gaussianMean N G - gaussianClampedTargetMean N G|
      ≤ Real.sqrt ζ := by
  exact
    abs_gaussianMean_sub_gaussianClampedTargetMean_le_sqrt_of_secondError_le
      G H.right ((gaussianClampSecondError_right_le_pairTargetTruncMean N F G).trans hζ)

/--
Gaussian-target two-sided MIST transfer, with hypotheses in the `χ`/`ζ` form of the proof of
Theorem 6.3.

The `χ` hypotheses compare the smoothed finite products directly to clamped
Gaussian target products.  The `ζ` hypotheses are Gaussian second-moment
truncation bounds; they are used only to move raw target means to clamped target
means before applying the target Borell step.
-/
theorem twoFunctionTwoSided_of_smoothing_and_gaussianTargetTruncBounds
    (p : FiniteProbabilityMass Ω)
    {N : ℕ} {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (f g smoothedF smoothedG : Ω → ℝ)
    (targetFUpper targetGUpper targetFLower targetCompGLower :
      (Fin N → ℝ) → ℝ)
    (hsmoothedF : ∀ ω : Ω, 0 ≤ smoothedF ω ∧ smoothedF ω ≤ 1)
    (hsmoothedG : ∀ ω : Ω, 0 ≤ smoothedG ω ∧ smoothedG ω ≤ 1)
    (hmeanF : p.avg smoothedF = p.avg f)
    (hmeanG : p.avg smoothedG = p.avg g)
    (Hupper : GaussianTargetPairRegular N targetFUpper targetGUpper)
    (Hlower : GaussianTargetPairRegular N targetFLower targetCompGLower)
    (hsmoothProduct :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)| ≤ ε / 2)
    {ηχUpper ηFUpper ηGUpper ζUpper ηχLower ηFLower ηCompGLower ζLower : ℝ}
    (hbudgetUpper :
      truncReplacementTransferError ηχUpper ηFUpper ηGUpper ζUpper ≤ ε / 2)
    (hbudgetLower :
      truncReplacementTransferError ηχLower ηFLower ηCompGLower ζLower ≤ ε / 2)
    (hupperProduct :
      |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
          gaussianClampedTargetProduct N ρ targetFUpper targetGUpper|
        ≤ ηχUpper)
    (hupperTrunc :
      gaussianPairTargetTruncMean N targetFUpper targetGUpper ≤ ζUpper)
    (hupperMeanF :
      |p.avg smoothedF - gaussianMean N targetFUpper| ≤ ηFUpper)
    (hupperMeanG :
      |p.avg smoothedG - gaussianMean N targetGUpper| ≤ ηGUpper)
    (hlowerProduct :
      |p.avg (fun ω : Ω => smoothedF ω * (1 - smoothedG ω)) -
          gaussianClampedTargetProduct N ρ targetFLower targetCompGLower|
        ≤ ηχLower)
    (hlowerTrunc :
      gaussianPairTargetTruncMean N targetFLower targetCompGLower ≤ ζLower)
    (hlowerMeanF :
      |p.avg smoothedF - gaussianMean N targetFLower| ≤ ηFLower)
    (hlowerMeanCompG :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianMean N targetCompGLower| ≤ ηCompGLower) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  have hupperClampMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean N targetFUpper|
        ≤ ηFUpper + Real.sqrt ζUpper := by
    have hclamp :=
      abs_gaussianMean_left_sub_clamped_le_sqrt_of_pairTargetTruncMean_le
        targetFUpper targetGUpper Hupper hupperTrunc
    calc
      |p.avg smoothedF - gaussianClampedTargetMean N targetFUpper|
          =
        |(p.avg smoothedF - gaussianMean N targetFUpper) +
          (gaussianMean N targetFUpper -
            gaussianClampedTargetMean N targetFUpper)| := by
          congr 1
          ring
      _ ≤ |p.avg smoothedF - gaussianMean N targetFUpper| +
          |gaussianMean N targetFUpper -
            gaussianClampedTargetMean N targetFUpper| :=
        abs_add_le _ _
      _ ≤ ηFUpper + Real.sqrt ζUpper := by
        linarith
  have hupperClampMeanG :
      |p.avg smoothedG - gaussianClampedTargetMean N targetGUpper|
        ≤ ηGUpper + Real.sqrt ζUpper := by
    have hclamp :=
      abs_gaussianMean_right_sub_clamped_le_sqrt_of_pairTargetTruncMean_le
        targetFUpper targetGUpper Hupper hupperTrunc
    calc
      |p.avg smoothedG - gaussianClampedTargetMean N targetGUpper|
          =
        |(p.avg smoothedG - gaussianMean N targetGUpper) +
          (gaussianMean N targetGUpper -
            gaussianClampedTargetMean N targetGUpper)| := by
          congr 1
          ring
      _ ≤ |p.avg smoothedG - gaussianMean N targetGUpper| +
          |gaussianMean N targetGUpper -
            gaussianClampedTargetMean N targetGUpper| :=
        abs_add_le _ _
      _ ≤ ηGUpper + Real.sqrt ζUpper := by
        linarith
  have hlowerClampMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean N targetFLower|
        ≤ ηFLower + Real.sqrt ζLower := by
    have hclamp :=
      abs_gaussianMean_left_sub_clamped_le_sqrt_of_pairTargetTruncMean_le
        targetFLower targetCompGLower Hlower hlowerTrunc
    calc
      |p.avg smoothedF - gaussianClampedTargetMean N targetFLower|
          =
        |(p.avg smoothedF - gaussianMean N targetFLower) +
          (gaussianMean N targetFLower -
            gaussianClampedTargetMean N targetFLower)| := by
          congr 1
          ring
      _ ≤ |p.avg smoothedF - gaussianMean N targetFLower| +
          |gaussianMean N targetFLower -
            gaussianClampedTargetMean N targetFLower| :=
        abs_add_le _ _
      _ ≤ ηFLower + Real.sqrt ζLower := by
        linarith
  have hlowerClampMeanCompG :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianClampedTargetMean N targetCompGLower|
        ≤ ηCompGLower + Real.sqrt ζLower := by
    have hclamp :=
      abs_gaussianMean_right_sub_clamped_le_sqrt_of_pairTargetTruncMean_le
        targetFLower targetCompGLower Hlower hlowerTrunc
    calc
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianClampedTargetMean N targetCompGLower|
          =
        |(p.avg (fun ω : Ω => 1 - smoothedG ω) -
            gaussianMean N targetCompGLower) +
          (gaussianMean N targetCompGLower -
            gaussianClampedTargetMean N targetCompGLower)| := by
          congr 1
          ring
      _ ≤ |p.avg (fun ω : Ω => 1 - smoothedG ω) -
            gaussianMean N targetCompGLower| +
          |gaussianMean N targetCompGLower -
            gaussianClampedTargetMean N targetCompGLower| :=
        abs_add_le _ _
      _ ≤ ηCompGLower + Real.sqrt ζLower := by
        linarith
  exact
    twoFunctionTwoSided_of_smoothing_and_gaussianClampedTargets
      p hρ f g smoothedF smoothedG
      targetFUpper targetGUpper targetFLower targetCompGLower
      hsmoothedF hsmoothedG hmeanF hmeanG
      Hupper.left.measurable Hupper.right.measurable
      Hlower.left.measurable Hlower.right.measurable
      hsmoothProduct
      (ηprodUpper := ηχUpper)
      (ηFUpper := ηFUpper + Real.sqrt ζUpper)
      (ηGUpper := ηGUpper + Real.sqrt ζUpper)
      (ηprodLower := ηχLower)
      (ηFLower := ηFLower + Real.sqrt ζLower)
      (ηCompGLower := ηCompGLower + Real.sqrt ζLower)
      (by simpa [truncReplacementTransferError, add_assoc] using hbudgetUpper)
      (by simpa [truncReplacementTransferError, add_assoc] using hbudgetLower)
      hupperProduct hupperClampMeanF hupperClampMeanG
      hlowerProduct hlowerClampMeanF hlowerClampMeanCompG

end FiniteProbabilityMass

end

end Invariance.Mossel
