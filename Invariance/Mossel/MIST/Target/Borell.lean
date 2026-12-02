import Invariance.Mossel.Borell.Closed
import Invariance.Mossel.MIST.Transfer.Smoothed
import Invariance.Mossel.Regularization.ProductFiber

/-!
# Gaussian target/Borell instantiation for MIST

This file discharges the target-side Borell step in the proof of Theorem 6.3 (Majority is
Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*. The smoothed
invariance theorem produces Gaussian replacement functions; after clamping them to `[0,1]`,
Theorem 5.1 of the paper (Borell's theorem) supplies the threshold comparison.

The last theorem of the file is the deterministic form of that target step: product and mean
closeness to clamped Gaussian replacements, together with the original smoothing loss, imply the
two-sided MIST bound.
-/

namespace Invariance.Mossel

open MeasureTheory
open Probability

noncomputable section

/-- Measurability of Mossel's scalar clamp after composition. -/
theorem measurable_clamp01_comp {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x : α => clamp01 (f x) := by
  unfold clamp01
  exact (hf.max measurable_const).min measurable_const

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/-- Mean of a clamped Gaussian target observable. -/
def gaussianClampedTargetMean (N : ℕ)
    (F : (Fin N → ℝ) → ℝ) : ℝ :=
  gaussianMean N (fun x : Fin N → ℝ => clamp01 (F x))

/--
Product stability of two clamped Gaussian target observables under the
coordinatewise `ρ`-correlated Gaussian coupling.
-/
def gaussianClampedTargetProduct (N : ℕ) (ρ : ℝ)
    (F G : (Fin N → ℝ) → ℝ) : ℝ :=
  gaussianProductStability N ρ
    (fun x : Fin N → ℝ => clamp01 (F x))
    (fun x : Fin N → ℝ => clamp01 (G x))

/--
Target-side Borell comparison for clamped Gaussian replacements.

This is the use of Theorem 5.1 of Mossel's paper in the proof of Theorem 6.3.
-/
theorem gaussianClampedTargetProduct_le_stabThrMax
    {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : (Fin N → ℝ) → ℝ)
    (hF : Measurable F) (hG : Measurable G) :
    gaussianClampedTargetProduct N ρ F G
      ≤
    stabThrMax₂ ρ
      (gaussianClampedTargetMean N F)
      (gaussianClampedTargetMean N G) := by
  let Fc : (Fin N → ℝ) → ℝ := fun x => clamp01 (F x)
  let Gc : (Fin N → ℝ) → ℝ := fun x => clamp01 (G x)
  have hFc_meas : Measurable Fc := measurable_clamp01_comp hF
  have hGc_meas : Measurable Gc := measurable_clamp01_comp hG
  have hFc_range : ∀ x, 0 ≤ Fc x ∧ Fc x ≤ 1 := fun x =>
    clamp01_mem_Icc (F x)
  have hGc_range : ∀ x, 0 ≤ Gc x ∧ Gc x ≤ 1 := fun x =>
    clamp01_mem_Icc (G x)
  have hbor :=
    mossel_cor_bor_closed N Fc Gc ρ
      (gaussianMean N Fc) (gaussianMean N Gc)
      hFc_meas hGc_meas hFc_range hGc_range hρ rfl rfl
  exact hbor.2

/--
Upper MIST transfer after the Gaussian target has been clamped and Borell has
been applied internally.
-/
theorem twoFunctionUpper_of_gaussianClampedTarget
    (p : FiniteProbabilityMass Ω)
    {N : ℕ} {ρ ηprod η₀ η₁ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ)
    (targetF targetG : (Fin N → ℝ) → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hF_meas : Measurable targetF)
    (hG_meas : Measurable targetG)
    (hproduct :
      |p.avg (fun ω : Ω => f ω * g ω) -
          gaussianClampedTargetProduct N ρ targetF targetG| ≤ ηprod)
    (hmean₀ :
      |p.avg f - gaussianClampedTargetMean N targetF| ≤ η₀)
    (hmean₁ :
      |p.avg g - gaussianClampedTargetMean N targetG| ≤ η₁) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤
    stabThrMax₂ ρ (p.avg f) (p.avg g) + (ηprod + η₀ + η₁) := by
  let μF : ℝ := gaussianClampedTargetMean N targetF
  let μG : ℝ := gaussianClampedTargetMean N targetG
  let V : ℝ := gaussianClampedTargetProduct N ρ targetF targetG
  have hFclamp_meas :
      Measurable fun x : Fin N → ℝ => clamp01 (targetF x) :=
    measurable_clamp01_comp hF_meas
  have hGclamp_meas :
      Measurable fun x : Fin N → ℝ => clamp01 (targetG x) :=
    measurable_clamp01_comp hG_meas
  have hFclamp_range :
      ∀ x : Fin N → ℝ,
        0 ≤ clamp01 (targetF x) ∧ clamp01 (targetF x) ≤ 1 := fun x =>
    clamp01_mem_Icc (targetF x)
  have hGclamp_range :
      ∀ x : Fin N → ℝ,
        0 ≤ clamp01 (targetG x) ∧ clamp01 (targetG x) ≤ 1 := fun x =>
    clamp01_mem_Icc (targetG x)
  have hμF_range : 0 ≤ μF ∧ μF ≤ 1 := by
    simpa [μF, gaussianClampedTargetMean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01
        (n := N) (fun x : Fin N → ℝ => clamp01 (targetF x))
        hFclamp_meas hFclamp_range
  have hμG_range : 0 ≤ μG ∧ μG ≤ 1 := by
    simpa [μG, gaussianClampedTargetMean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01
        (n := N) (fun x : Fin N → ℝ => clamp01 (targetG x))
        hGclamp_meas hGclamp_range
  have hfavg : 0 ≤ p.avg f ∧ p.avg f ≤ 1 := avg_mem_Icc p f hf
  have hgavg : 0 ≤ p.avg g ∧ p.avg g ≤ 1 := avg_mem_Icc p g hg
  have hbor :
      V ≤ stabThrMax₂ ρ μF μG := by
    simpa [V, μF, μG] using
      gaussianClampedTargetProduct_le_stabThrMax
        (N := N) (ρ := ρ) ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩
        targetF targetG hF_meas hG_meas
  have hsource_le :
      p.avg (fun ω : Ω => f ω * g ω) ≤ V + ηprod := by
    have hle_abs :
        p.avg (fun ω : Ω => f ω * g ω) - V
          ≤ |p.avg (fun ω : Ω => f ω * g ω) - V| :=
      le_abs_self _
    linarith
  have hmean₀_symm : |μF - p.avg f| ≤ η₀ := by
    simpa [μF, abs_sub_comm] using hmean₀
  have hmean₁_symm : |μG - p.avg g| ≤ η₁ := by
    simpa [μG, abs_sub_comm] using hmean₁
  have hfirst_lip :=
    stabThrMax₂_lipschitz_first
      (ρ := ρ) (a := μF) (b := p.avg f) (ν := μG)
      hρ hμF_range hfavg hμG_range
  have hfirst :
      stabThrMax₂ ρ μF μG
        ≤ stabThrMax₂ ρ (p.avg f) μG + η₀ := by
    have hle_abs :
        stabThrMax₂ ρ μF μG - stabThrMax₂ ρ (p.avg f) μG
          ≤ |stabThrMax₂ ρ μF μG - stabThrMax₂ ρ (p.avg f) μG| :=
      le_abs_self _
    linarith
  have hsecond_lip :=
    stabThrMax₂_lipschitz_second
      (ρ := ρ) (μ := p.avg f) (a := μG) (b := p.avg g)
      hρ hfavg hμG_range hgavg
  have hsecond :
      stabThrMax₂ ρ (p.avg f) μG
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + η₁ := by
    have hle_abs :
        stabThrMax₂ ρ (p.avg f) μG - stabThrMax₂ ρ (p.avg f) (p.avg g)
          ≤
        |stabThrMax₂ ρ (p.avg f) μG -
          stabThrMax₂ ρ (p.avg f) (p.avg g)| :=
      le_abs_self _
    linarith
  linarith

/--
Lower MIST transfer obtained by applying the Gaussian-target upper bound
`twoFunctionUpper_of_gaussianClampedTarget` to the complemented pair `(f, 1 - g)`.
-/
theorem twoFunctionLower_of_gaussianClampedComplementTarget
    (p : FiniteProbabilityMass Ω)
    {N : ℕ} {ρ ηprod η₀ η₁ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ)
    (targetF targetCompG : (Fin N → ℝ) → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hF_meas : Measurable targetF)
    (hCompG_meas : Measurable targetCompG)
    (hproduct :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          gaussianClampedTargetProduct N ρ targetF targetCompG| ≤ ηprod)
    (hmean₀ :
      |p.avg f - gaussianClampedTargetMean N targetF| ≤ η₀)
    (hmean₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          gaussianClampedTargetMean N targetCompG| ≤ η₁) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - (ηprod + η₀ + η₁)
      ≤ p.avg (fun ω : Ω => f ω * g ω) := by
  have hcomp_range :
      ∀ ω : Ω, 0 ≤ (1 - g ω) ∧ (1 - g ω) ≤ 1 := by
    intro ω
    have h := hg ω
    constructor <;> linarith
  have hupper :=
    twoFunctionUpper_of_gaussianClampedTarget
      p hρ f (fun ω : Ω => 1 - g ω) targetF targetCompG
      hf hcomp_range hF_meas hCompG_meas hproduct hmean₀ hmean₁
  have hcompProduct :
      p.avg (fun ω : Ω => f ω * (1 - g ω))
        =
      p.avg f - p.avg (fun ω : Ω => f ω * g ω) := by
    have hpoint :
        (fun ω : Ω => f ω * (1 - g ω))
          =
        fun ω : Ω => f ω - f ω * g ω := by
      funext ω
      ring
    rw [hpoint]
    exact avg_sub p f (fun ω : Ω => f ω * g ω)
  have hcompMean :
      p.avg (fun ω : Ω => 1 - g ω) = 1 - p.avg g := by
    have hpoint :
        (fun ω : Ω => 1 - g ω)
          =
        fun ω : Ω => (fun _ : Ω => (1 : ℝ)) ω - g ω := by
      rfl
    rw [hpoint, avg_sub, p.avg_const]
  rw [hcompProduct, hcompMean] at hupper
  dsimp [stabThrMin₂, stabThrMax₂] at hupper ⊢
  linarith

/--
Target/Borell step of the proof of Theorem 6.3 of Mossel's paper.

After the smoothing step, it suffices to compare the smoothed finite pair to
clamped Gaussian targets in product and in both means.  Borell's theorem is applied
inside this theorem, so it takes no Borell-type hypothesis on the clamped targets.
-/
theorem twoFunctionTwoSided_of_smoothing_and_gaussianClampedTargets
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
    (hFUpper_meas : Measurable targetFUpper)
    (hGUpper_meas : Measurable targetGUpper)
    (hFLower_meas : Measurable targetFLower)
    (hCompGLower_meas : Measurable targetCompGLower)
    (hsmoothProduct :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)| ≤ ε / 2)
    {ηprodUpper ηFUpper ηGUpper ηprodLower ηFLower ηCompGLower : ℝ}
    (hbudgetUpper : ηprodUpper + ηFUpper + ηGUpper ≤ ε / 2)
    (hbudgetLower : ηprodLower + ηFLower + ηCompGLower ≤ ε / 2)
    (hupperProduct :
      |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
          gaussianClampedTargetProduct N ρ targetFUpper targetGUpper|
        ≤ ηprodUpper)
    (hupperMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean N targetFUpper|
        ≤ ηFUpper)
    (hupperMeanG :
      |p.avg smoothedG - gaussianClampedTargetMean N targetGUpper|
        ≤ ηGUpper)
    (hlowerProduct :
      |p.avg (fun ω : Ω => smoothedF ω * (1 - smoothedG ω)) -
          gaussianClampedTargetProduct N ρ targetFLower targetCompGLower|
        ≤ ηprodLower)
    (hlowerMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean N targetFLower|
        ≤ ηFLower)
    (hlowerMeanCompG :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianClampedTargetMean N targetCompGLower|
        ≤ ηCompGLower) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  have hupperSmoothed :=
    twoFunctionUpper_of_gaussianClampedTarget
      p hρ smoothedF smoothedG targetFUpper targetGUpper
      hsmoothedF hsmoothedG hFUpper_meas hGUpper_meas
      hupperProduct hupperMeanF hupperMeanG
  have hupperSmoothed_eps :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε / 2 := by
    rw [hmeanF, hmeanG] at hupperSmoothed
    linarith
  have hlowerSmoothed :=
    twoFunctionLower_of_gaussianClampedComplementTarget
      p hρ smoothedF smoothedG targetFLower targetCompGLower
      hsmoothedF hsmoothedG hFLower_meas hCompGLower_meas
      hlowerProduct hlowerMeanF hlowerMeanCompG
  have hlowerSmoothed_eps :
      stabThrMin₂ ρ (p.avg f) (p.avg g) - ε / 2
        ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) := by
    rw [hmeanF, hmeanG] at hlowerSmoothed
    linarith
  have hproductUpper :
      p.avg (fun ω : Ω => f ω * g ω)
        ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) + ε / 2 := by
    have hle_abs :
        p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)
          ≤
        |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)| :=
      le_abs_self _
    linarith
  have hproductLower :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) - ε / 2
        ≤ p.avg (fun ω : Ω => f ω * g ω) := by
    have habs :
        |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)| ≤ ε / 2 := by
      rwa [abs_sub_comm] at hsmoothProduct
    have hle_abs :
        p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)
          ≤
        |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
          p.avg (fun ω : Ω => f ω * g ω)| :=
      le_abs_self _
    linarith
  constructor
  · linarith
  · linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
