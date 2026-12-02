import Invariance.Mossel.MIST.Target.TruncTransfer
import Invariance.Mossel.Borell.SVD.RectangularEndpoint

/-!
# Rectangular Gaussian target/Borell transfer for MIST

The coordinatewise Gaussian target transfer in `Invariance.Mossel.MIST.Target.Borell` handles a
common Gaussian source. The proof of Theorem 6.3 (Majority is Stablest, MIST) of Mossel,
*Gaussian bounds for noise correlation of functions*, instead passes through a Gaussian coupling
obtained from a singular value decomposition, whose left and right Gaussian dimensions may differ
and whose cross-covariance operator is only bounded in norm by `ρ`.

This file proves the corresponding deterministic MIST target transfer. It uses the rectangular
extended Borell theorem (Corollary 5.2 of the paper) to discharge the clamped Gaussian target
comparison internally.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory
open Probability

noncomputable section

namespace FiniteProbabilityMass
open ForMathlib

variable {Ω : Type*} [Fintype Ω]

/-- Product of clamped rectangular Gaussian target observables under a joint law. -/
def rectangularGaussianClampedTargetProduct
    {n m : ℕ} (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
    clamp01 (F xy.1) * clamp01 (G xy.2) ∂joint

/--
Rectangular extended Borell comparison for clamped Gaussian targets.

This is the version of the Gaussian target step in the proof of Theorem 6.3 for a Gaussian
coupling obtained from a singular value decomposition.
-/
theorem rectangularGaussianClampedTargetProduct_le_stabThrMax
    {n m N : ℕ}
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hn : n ≤ N) (hm : m ≤ N)
    {C : EuclideanFin m →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin m, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsGaussian joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ)
    (hF : Measurable F) (hG : Measurable G) :
    rectangularGaussianClampedTargetProduct joint F G
      ≤
    stabThrMax₂ ρ
      (gaussianClampedTargetMean n F)
      (gaussianClampedTargetMean m G) := by
  let Fc : (Fin n → ℝ) → ℝ := fun x => clamp01 (F x)
  let Gc : (Fin m → ℝ) → ℝ := fun y => clamp01 (G y)
  have hFc_meas : Measurable Fc := measurable_clamp01_comp hF
  have hGc_meas : Measurable Gc := measurable_clamp01_comp hG
  have hFc_range : ∀ x, 0 ≤ Fc x ∧ Fc x ≤ 1 := fun x =>
    clamp01_mem_Icc (F x)
  have hGc_range : ∀ y, 0 ≤ Gc y ∧ Gc y ≤ 1 := fun y =>
    clamp01_mem_Icc (G y)
  have hbor :=
    mossel_cor_bor_extended_rectangular_closed_from_coordinate_covariance_values_of_norm_bound
      (n := n) (m := m) (N := N) ρ hρ hn hm hC joint hfst hsnd hLR
      Fc Gc
      (gaussianClampedTargetMean n F)
      (gaussianClampedTargetMean m G)
      hFc_meas hGc_meas hFc_range hGc_range
      (by rfl) (by rfl)
  simpa [rectangularGaussianClampedTargetProduct, Fc, Gc,
    gaussianClampedTargetMean] using hbor.2

/--
Upper MIST transfer after applying rectangular extended Borell to the clamped
Gaussian targets.
-/
theorem twoFunctionUpper_of_rectangularGaussianClampedTarget
    (p : FiniteProbabilityMass Ω)
    {n m N : ℕ} {ρ ηprod η₀ η₁ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hn : n ≤ N) (hm : m ≤ N)
    {C : EuclideanFin m →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin m, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsGaussian joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (f g : Ω → ℝ)
    (targetF : (Fin n → ℝ) → ℝ)
    (targetG : (Fin m → ℝ) → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hF_meas : Measurable targetF)
    (hG_meas : Measurable targetG)
    (hproduct :
      |p.avg (fun ω : Ω => f ω * g ω) -
          rectangularGaussianClampedTargetProduct joint targetF targetG|
        ≤ ηprod)
    (hmean₀ :
      |p.avg f - gaussianClampedTargetMean n targetF| ≤ η₀)
    (hmean₁ :
      |p.avg g - gaussianClampedTargetMean m targetG| ≤ η₁) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤
    stabThrMax₂ ρ (p.avg f) (p.avg g) + (ηprod + η₀ + η₁) := by
  let μF : ℝ := gaussianClampedTargetMean n targetF
  let μG : ℝ := gaussianClampedTargetMean m targetG
  let V : ℝ := rectangularGaussianClampedTargetProduct joint targetF targetG
  have hFclamp_meas :
      Measurable fun x : Fin n → ℝ => clamp01 (targetF x) :=
    measurable_clamp01_comp hF_meas
  have hGclamp_meas :
      Measurable fun x : Fin m → ℝ => clamp01 (targetG x) :=
    measurable_clamp01_comp hG_meas
  have hFclamp_range :
      ∀ x : Fin n → ℝ,
        0 ≤ clamp01 (targetF x) ∧ clamp01 (targetF x) ≤ 1 := fun x =>
    clamp01_mem_Icc (targetF x)
  have hGclamp_range :
      ∀ x : Fin m → ℝ,
        0 ≤ clamp01 (targetG x) ∧ clamp01 (targetG x) ≤ 1 := fun x =>
    clamp01_mem_Icc (targetG x)
  have hμF_range : 0 ≤ μF ∧ μF ≤ 1 := by
    simpa [μF, gaussianClampedTargetMean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01
        (n := n) (fun x : Fin n → ℝ => clamp01 (targetF x))
        hFclamp_meas hFclamp_range
  have hμG_range : 0 ≤ μG ∧ μG ≤ 1 := by
    simpa [μG, gaussianClampedTargetMean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01
        (n := m) (fun x : Fin m → ℝ => clamp01 (targetG x))
        hGclamp_meas hGclamp_range
  have hfavg : 0 ≤ p.avg f ∧ p.avg f ≤ 1 := avg_mem_Icc p f hf
  have hgavg : 0 ≤ p.avg g ∧ p.avg g ≤ 1 := avg_mem_Icc p g hg
  have hbor :
      V ≤ stabThrMax₂ ρ μF μG := by
    simpa [V, μF, μG] using
      rectangularGaussianClampedTargetProduct_le_stabThrMax
        (n := n) (m := m) (N := N) ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩
        hn hm hC joint hfst hsnd hLR targetF targetG hF_meas hG_meas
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
Lower transfer from rectangular Gaussian targets, obtained by complementing
the second function.
-/
theorem twoFunctionLower_of_rectangularGaussianClampedComplementTarget
    (p : FiniteProbabilityMass Ω)
    {n m N : ℕ} {ρ ηprod η₀ η₁ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hn : n ≤ N) (hm : m ≤ N)
    {C : EuclideanFin m →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin m, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsGaussian joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (f g : Ω → ℝ)
    (targetF : (Fin n → ℝ) → ℝ)
    (targetCompG : (Fin m → ℝ) → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hF_meas : Measurable targetF)
    (hCompG_meas : Measurable targetCompG)
    (hproduct :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          rectangularGaussianClampedTargetProduct joint targetF targetCompG|
        ≤ ηprod)
    (hmean₀ :
      |p.avg f - gaussianClampedTargetMean n targetF| ≤ η₀)
    (hmean₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          gaussianClampedTargetMean m targetCompG| ≤ η₁) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - (ηprod + η₀ + η₁)
      ≤ p.avg (fun ω : Ω => f ω * g ω) := by
  have hcomp_range :
      ∀ ω : Ω, 0 ≤ (1 - g ω) ∧ (1 - g ω) ≤ 1 := by
    intro ω
    have h := hg ω
    constructor <;> linarith
  have hupper :=
    twoFunctionUpper_of_rectangularGaussianClampedTarget
      p hρ hn hm hC joint hfst hsnd hLR
      f (fun ω : Ω => 1 - g ω) targetF targetCompG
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
Two-sided MIST target assembly for rectangular Gaussian targets.

The target Borell hypotheses are discharged internally from the rectangular
Gaussian covariance data; the caller only supplies product and mean closeness
to the clamped targets plus the smoothing loss.
-/
theorem twoFunctionTwoSided_of_smoothing_and_rectangularGaussianClampedTargets
    (p : FiniteProbabilityMass Ω)
    {n m N : ℕ} {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hn : n ≤ N) (hm : m ≤ N)
    {C : EuclideanFin m →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin m, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsGaussian joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (f g smoothedF smoothedG : Ω → ℝ)
    (targetFUpper targetFLower : (Fin n → ℝ) → ℝ)
    (targetGUpper targetCompGLower : (Fin m → ℝ) → ℝ)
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
    (hupperProduct :
      |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
          rectangularGaussianClampedTargetProduct joint targetFUpper targetGUpper|
        ≤ ηprodUpper)
    (hupperMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean n targetFUpper| ≤ ηFUpper)
    (hupperMeanG :
      |p.avg smoothedG - gaussianClampedTargetMean m targetGUpper| ≤ ηGUpper)
    (hlowerProduct :
      |p.avg (fun ω : Ω => smoothedF ω * (1 - smoothedG ω)) -
          rectangularGaussianClampedTargetProduct joint targetFLower targetCompGLower|
        ≤ ηprodLower)
    (hlowerMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean n targetFLower| ≤ ηFLower)
    (hlowerMeanCompG :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianClampedTargetMean m targetCompGLower| ≤ ηCompGLower)
    (hbudgetUpper : ηprodUpper + ηFUpper + ηGUpper ≤ ε / 2)
    (hbudgetLower : ηprodLower + ηFLower + ηCompGLower ≤ ε / 2) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  have hupper :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)
        ≤
      stabThrMax₂ ρ (p.avg smoothedF) (p.avg smoothedG) +
        (ηprodUpper + ηFUpper + ηGUpper) := by
    exact
      twoFunctionUpper_of_rectangularGaussianClampedTarget
        p hρ hn hm hC joint hfst hsnd hLR
        smoothedF smoothedG targetFUpper targetGUpper
        hsmoothedF hsmoothedG hFUpper_meas hGUpper_meas
        hupperProduct hupperMeanF hupperMeanG
  have hlower :
      stabThrMin₂ ρ (p.avg smoothedF) (p.avg smoothedG) -
          (ηprodLower + ηFLower + ηCompGLower)
        ≤
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) := by
    exact
      twoFunctionLower_of_rectangularGaussianClampedComplementTarget
        p hρ hn hm hC joint hfst hsnd hLR
        smoothedF smoothedG targetFLower targetCompGLower
        hsmoothedF hsmoothedG hFLower_meas hCompGLower_meas
        hlowerProduct hlowerMeanF hlowerMeanCompG
  have hsource_upper :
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
  have hsource_lower :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) - ε / 2
        ≤ p.avg (fun ω : Ω => f ω * g ω) := by
    have h := (abs_le.mp hsmoothProduct).1
    linarith
  rw [hmeanF, hmeanG] at hupper hlower
  constructor
  · linarith
  · linarith

/--
Regularity for rectangular Gaussian replacement targets: both `F` and `G` satisfy
`GaussianTargetRegular` in their own dimensions.
-/
structure RectangularGaussianTargetPairRegular (n m : ℕ)
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) : Prop where
  left : GaussianTargetRegular n F
  right : GaussianTargetRegular m G

/--
Rectangular two-coordinate `ζ = trunc` target budget: the sum of the Gaussian mean squared
distances of `F` and of `G` to their clamps in `[0,1]`.
-/
def rectangularGaussianPairTargetTruncMean {n m : ℕ}
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) : ℝ :=
  gaussianClampSecondError n F + gaussianClampSecondError m G

theorem gaussianClampSecondError_left_le_rectangularPairTargetTruncMean
    {n m : ℕ} (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) :
    gaussianClampSecondError n F
      ≤ rectangularGaussianPairTargetTruncMean F G := by
  have hG := gaussianClampSecondError_nonneg m G
  unfold rectangularGaussianPairTargetTruncMean
  linarith

theorem gaussianClampSecondError_right_le_rectangularPairTargetTruncMean
    {n m : ℕ} (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) :
    gaussianClampSecondError m G
      ≤ rectangularGaussianPairTargetTruncMean F G := by
  have hF := gaussianClampSecondError_nonneg n F
  unfold rectangularGaussianPairTargetTruncMean
  linarith

theorem abs_gaussianMean_left_sub_clamped_le_sqrt_of_rectangularPairTargetTruncMean_le
    {n m : ℕ} (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ)
    (H : RectangularGaussianTargetPairRegular n m F G) {ζ : ℝ}
    (hζ : rectangularGaussianPairTargetTruncMean F G ≤ ζ) :
    |gaussianMean n F - gaussianClampedTargetMean n F|
      ≤ Real.sqrt ζ := by
  exact
    abs_gaussianMean_sub_gaussianClampedTargetMean_le_sqrt_of_secondError_le
      F H.left
      ((gaussianClampSecondError_left_le_rectangularPairTargetTruncMean F G).trans hζ)

theorem abs_gaussianMean_right_sub_clamped_le_sqrt_of_rectangularPairTargetTruncMean_le
    {n m : ℕ} (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ)
    (H : RectangularGaussianTargetPairRegular n m F G) {ζ : ℝ}
    (hζ : rectangularGaussianPairTargetTruncMean F G ≤ ζ) :
    |gaussianMean m G - gaussianClampedTargetMean m G|
      ≤ Real.sqrt ζ := by
  exact
    abs_gaussianMean_sub_gaussianClampedTargetMean_le_sqrt_of_secondError_le
      G H.right
      ((gaussianClampSecondError_right_le_rectangularPairTargetTruncMean F G).trans hζ)

/--
Rectangular Gaussian-target two-sided MIST transfer, with hypotheses in the `χ`/`ζ` form of the
proof of Theorem 6.3.

The product estimates compare to clamped rectangular Gaussian products, while
the mean estimates compare to raw Gaussian means.  The rectangular `ζ` budget
controls the raw-to-clamped mean shifts before applying the rectangular Borell
target theorem.
-/
theorem twoFunctionTwoSided_of_smoothing_and_rectangularGaussianTargetTruncBounds
    (p : FiniteProbabilityMass Ω)
    {n m N : ℕ} {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hn : n ≤ N) (hm : m ≤ N)
    {C : EuclideanFin m →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin m, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsGaussian joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (f g smoothedF smoothedG : Ω → ℝ)
    (targetFUpper targetFLower : (Fin n → ℝ) → ℝ)
    (targetGUpper targetCompGLower : (Fin m → ℝ) → ℝ)
    (hsmoothedF : ∀ ω : Ω, 0 ≤ smoothedF ω ∧ smoothedF ω ≤ 1)
    (hsmoothedG : ∀ ω : Ω, 0 ≤ smoothedG ω ∧ smoothedG ω ≤ 1)
    (hmeanF : p.avg smoothedF = p.avg f)
    (hmeanG : p.avg smoothedG = p.avg g)
    (Hupper :
      RectangularGaussianTargetPairRegular n m targetFUpper targetGUpper)
    (Hlower :
      RectangularGaussianTargetPairRegular n m targetFLower targetCompGLower)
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
          rectangularGaussianClampedTargetProduct joint targetFUpper targetGUpper|
        ≤ ηχUpper)
    (hupperTrunc :
      rectangularGaussianPairTargetTruncMean targetFUpper targetGUpper ≤ ζUpper)
    (hupperMeanF :
      |p.avg smoothedF - gaussianMean n targetFUpper| ≤ ηFUpper)
    (hupperMeanG :
      |p.avg smoothedG - gaussianMean m targetGUpper| ≤ ηGUpper)
    (hlowerProduct :
      |p.avg (fun ω : Ω => smoothedF ω * (1 - smoothedG ω)) -
          rectangularGaussianClampedTargetProduct joint targetFLower targetCompGLower|
        ≤ ηχLower)
    (hlowerTrunc :
      rectangularGaussianPairTargetTruncMean targetFLower targetCompGLower ≤ ζLower)
    (hlowerMeanF :
      |p.avg smoothedF - gaussianMean n targetFLower| ≤ ηFLower)
    (hlowerMeanCompG :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianMean m targetCompGLower| ≤ ηCompGLower) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  have hupperClampMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean n targetFUpper|
        ≤ ηFUpper + Real.sqrt ζUpper := by
    have hclamp :=
      abs_gaussianMean_left_sub_clamped_le_sqrt_of_rectangularPairTargetTruncMean_le
        targetFUpper targetGUpper Hupper hupperTrunc
    calc
      |p.avg smoothedF - gaussianClampedTargetMean n targetFUpper|
          =
        |(p.avg smoothedF - gaussianMean n targetFUpper) +
          (gaussianMean n targetFUpper -
            gaussianClampedTargetMean n targetFUpper)| := by
          congr 1
          ring
      _ ≤ |p.avg smoothedF - gaussianMean n targetFUpper| +
          |gaussianMean n targetFUpper -
            gaussianClampedTargetMean n targetFUpper| :=
        abs_add_le _ _
      _ ≤ ηFUpper + Real.sqrt ζUpper := by
        linarith
  have hupperClampMeanG :
      |p.avg smoothedG - gaussianClampedTargetMean m targetGUpper|
        ≤ ηGUpper + Real.sqrt ζUpper := by
    have hclamp :=
      abs_gaussianMean_right_sub_clamped_le_sqrt_of_rectangularPairTargetTruncMean_le
        targetFUpper targetGUpper Hupper hupperTrunc
    calc
      |p.avg smoothedG - gaussianClampedTargetMean m targetGUpper|
          =
        |(p.avg smoothedG - gaussianMean m targetGUpper) +
          (gaussianMean m targetGUpper -
            gaussianClampedTargetMean m targetGUpper)| := by
          congr 1
          ring
      _ ≤ |p.avg smoothedG - gaussianMean m targetGUpper| +
          |gaussianMean m targetGUpper -
            gaussianClampedTargetMean m targetGUpper| :=
        abs_add_le _ _
      _ ≤ ηGUpper + Real.sqrt ζUpper := by
        linarith
  have hlowerClampMeanF :
      |p.avg smoothedF - gaussianClampedTargetMean n targetFLower|
        ≤ ηFLower + Real.sqrt ζLower := by
    have hclamp :=
      abs_gaussianMean_left_sub_clamped_le_sqrt_of_rectangularPairTargetTruncMean_le
        targetFLower targetCompGLower Hlower hlowerTrunc
    calc
      |p.avg smoothedF - gaussianClampedTargetMean n targetFLower|
          =
        |(p.avg smoothedF - gaussianMean n targetFLower) +
          (gaussianMean n targetFLower -
            gaussianClampedTargetMean n targetFLower)| := by
          congr 1
          ring
      _ ≤ |p.avg smoothedF - gaussianMean n targetFLower| +
          |gaussianMean n targetFLower -
            gaussianClampedTargetMean n targetFLower| :=
        abs_add_le _ _
      _ ≤ ηFLower + Real.sqrt ζLower := by
        linarith
  have hlowerClampMeanCompG :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianClampedTargetMean m targetCompGLower|
        ≤ ηCompGLower + Real.sqrt ζLower := by
    have hclamp :=
      abs_gaussianMean_right_sub_clamped_le_sqrt_of_rectangularPairTargetTruncMean_le
        targetFLower targetCompGLower Hlower hlowerTrunc
    calc
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          gaussianClampedTargetMean m targetCompGLower|
          =
        |(p.avg (fun ω : Ω => 1 - smoothedG ω) -
            gaussianMean m targetCompGLower) +
          (gaussianMean m targetCompGLower -
            gaussianClampedTargetMean m targetCompGLower)| := by
          congr 1
          ring
      _ ≤ |p.avg (fun ω : Ω => 1 - smoothedG ω) -
            gaussianMean m targetCompGLower| +
          |gaussianMean m targetCompGLower -
            gaussianClampedTargetMean m targetCompGLower| :=
        abs_add_le _ _
      _ ≤ ηCompGLower + Real.sqrt ζLower := by
        linarith
  exact
    twoFunctionTwoSided_of_smoothing_and_rectangularGaussianClampedTargets
      p hρ hn hm hC joint hfst hsnd hLR
      f g smoothedF smoothedG targetFUpper targetFLower
      targetGUpper targetCompGLower hsmoothedF hsmoothedG
      hmeanF hmeanG Hupper.left.measurable Hupper.right.measurable
      Hlower.left.measurable Hlower.right.measurable hsmoothProduct
      hupperProduct hupperClampMeanF hupperClampMeanG
      hlowerProduct hlowerClampMeanF hlowerClampMeanCompG
      (by simpa [truncReplacementTransferError, add_assoc] using hbudgetUpper)
      (by simpa [truncReplacementTransferError, add_assoc] using hbudgetLower)

end FiniteProbabilityMass

end

end Invariance.Mossel
