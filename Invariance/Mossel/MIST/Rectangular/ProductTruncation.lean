import Invariance.Mossel.MIST.Target.ProductCloseness
import Invariance.Mossel.MIST.Rectangular.TargetBorell

/-!
# Rectangular Gaussian product truncation

This file proves the rectangular analogue of the raw-to-clamped Gaussian product estimate for a
common source, as needed by the singular-value-decomposition proof of Theorem 6.3 (Majority is
Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*: for an arbitrary
joint law with standard Gaussian left and right marginals, the rectangular `ζ` second-moment
budget controls the change from the raw Gaussian product to the clamped Gaussian product.
-/

namespace Invariance.Mossel

open scoped ENNReal
open MeasureTheory ProbabilityTheory


noncomputable section

namespace FiniteProbabilityMass

/-- Raw rectangular Gaussian target product under an arbitrary joint law. -/
def rectangularGaussianRawTargetProduct {n m : ℕ}
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ xy : (Fin n → ℝ) × (Fin m → ℝ), F xy.1 * G xy.2 ∂joint

theorem integrable_rectangularTargetProduct_of_marginal_integrable_sq
    {n m : ℕ}
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsProbabilityMeasure joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_sq : Integrable (fun x : Fin n → ℝ => F x ^ (2 : ℕ)) (gaussianPi n))
    (hG_sq : Integrable (fun y : Fin m → ℝ => G y ^ (2 : ℕ)) (gaussianPi m)) :
    Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => F xy.1 * G xy.2)
      joint := by
  let XF : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => F xy.1
  let YG : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => G xy.2
  have hXF_meas : AEStronglyMeasurable XF joint := by
    exact (hF_meas.comp measurable_fst).aestronglyMeasurable
  have hYG_meas : AEStronglyMeasurable YG joint := by
    exact (hG_meas.comp measurable_snd).aestronglyMeasurable
  have hF_sq_map :
      Integrable (fun x : Fin n → ℝ => F x ^ (2 : ℕ)) (joint.map Prod.fst) := by
    simpa [hfst] using hF_sq
  have hG_sq_map :
      Integrable (fun y : Fin m → ℝ => G y ^ (2 : ℕ)) (joint.map Prod.snd) := by
    simpa [hsnd] using hG_sq
  have hXF_sq :
      Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => XF xy ^ (2 : ℕ))
        joint := by
    have hmeas :
        AEStronglyMeasurable (fun x : Fin n → ℝ => F x ^ (2 : ℕ))
          (joint.map Prod.fst) :=
      (hF_meas.pow_const (2 : ℕ)).aestronglyMeasurable
    have h := hF_sq_map
    rw [integrable_map_measure hmeas measurable_fst.aemeasurable] at h
    simpa [XF, Function.comp_def] using h
  have hYG_sq :
      Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => YG xy ^ (2 : ℕ))
        joint := by
    have hmeas :
        AEStronglyMeasurable (fun y : Fin m → ℝ => G y ^ (2 : ℕ))
          (joint.map Prod.snd) :=
      (hG_meas.pow_const (2 : ℕ)).aestronglyMeasurable
    have h := hG_sq_map
    rw [integrable_map_measure hmeas measurable_snd.aemeasurable] at h
    simpa [YG, Function.comp_def] using h
  have hXF_memLp : MemLp XF (2 : ENNReal) joint :=
    (memLp_two_iff_integrable_sq hXF_meas).2 (by simpa [pow_two] using hXF_sq)
  have hYG_memLp : MemLp YG (2 : ENNReal) joint :=
    (memLp_two_iff_integrable_sq hYG_meas).2 (by simpa [pow_two] using hYG_sq)
  have : ENNReal.HolderTriple (2 : ENNReal) (2 : ENNReal) (1 : ENNReal) := by
    infer_instance
  change Integrable (XF * YG) joint
  exact MeasureTheory.MemLp.integrable_mul (μ := joint) hXF_memLp hYG_memLp

theorem rectangularJoint_left_clampSecondIntegral_eq
    {n m : ℕ}
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
    (hfst : joint.map Prod.fst = gaussianPi n)
    (F : (Fin n → ℝ) → ℝ)
    (H : GaussianTargetRegular n F) :
    (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        (F xy.1 - clamp01 (F xy.1)) ^ (2 : ℕ) ∂joint)
      =
    gaussianClampSecondError n F := by
  let dF : (Fin n → ℝ) → ℝ :=
    fun x => (F x - clamp01 (F x)) ^ (2 : ℕ)
  have hdF_aesm : AEStronglyMeasurable dF (joint.map Prod.fst) := by
    exact ((H.measurable.sub (measurable_clamp01_comp H.measurable)).pow_const
      (2 : ℕ)).aestronglyMeasurable
  have hmap :=
    (integral_map measurable_fst.aemeasurable hdF_aesm).symm
  calc
    (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        (F xy.1 - clamp01 (F xy.1)) ^ (2 : ℕ) ∂joint)
        =
      ∫ x : Fin n → ℝ, dF x ∂(joint.map Prod.fst) := by
        simpa [dF, Function.comp_def] using hmap
    _ =
      gaussianClampSecondError n F := by
        rw [hfst]
        rfl

theorem rectangularJoint_right_clampSecondIntegral_eq
    {n m : ℕ}
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (G : (Fin m → ℝ) → ℝ)
    (H : GaussianTargetRegular m G) :
    (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        (G xy.2 - clamp01 (G xy.2)) ^ (2 : ℕ) ∂joint)
      =
    gaussianClampSecondError m G := by
  let dG : (Fin m → ℝ) → ℝ :=
    fun y => (G y - clamp01 (G y)) ^ (2 : ℕ)
  have hdG_aesm : AEStronglyMeasurable dG (joint.map Prod.snd) := by
    exact ((H.measurable.sub (measurable_clamp01_comp H.measurable)).pow_const
      (2 : ℕ)).aestronglyMeasurable
  have hmap :=
    (integral_map measurable_snd.aemeasurable hdG_aesm).symm
  calc
    (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        (G xy.2 - clamp01 (G xy.2)) ^ (2 : ℕ) ∂joint)
        =
      ∫ y : Fin m → ℝ, dG y ∂(joint.map Prod.snd) := by
        simpa [dG, Function.comp_def] using hmap
    _ =
      gaussianClampSecondError m G := by
        rw [hsnd]
        rfl

/--
Under a joint law with standard Gaussian marginals, the raw rectangular Gaussian product changes
by at most `ζ + 2 sqrt ζ` when both targets are clamped to `[0,1]`, where `ζ` bounds the
rectangular pair truncation mean.
-/
theorem abs_rectangularGaussianRawTargetProduct_sub_clamped_le_of_pairTargetTruncMean
    {n m : ℕ}
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsProbabilityMeasure joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m)
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ)
    (H : RectangularGaussianTargetPairRegular n m F G)
    (hraw_int :
      Integrable
        (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => F xy.1 * G xy.2)
        joint)
    {ζ : ℝ}
    (hζ : rectangularGaussianPairTargetTruncMean F G ≤ ζ) :
    |rectangularGaussianRawTargetProduct joint F G -
        rectangularGaussianClampedTargetProduct joint F G|
      ≤ ζ + 2 * Real.sqrt ζ := by
  let X : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => F xy.1
  let Y : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => G xy.2
  let Xc : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => clamp01 (X xy)
  let Yc : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => clamp01 (Y xy)
  let dX : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => X xy - Xc xy
  let dY : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun xy => Y xy - Yc xy
  have hraw_int' :
      Integrable
        (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => X xy * Y xy) joint := by
    simpa [X, Y] using hraw_int
  have hXc_meas : Measurable Xc := by
    exact measurable_clamp01_comp (H.left.measurable.comp measurable_fst)
  have hYc_meas : Measurable Yc := by
    exact measurable_clamp01_comp (H.right.measurable.comp measurable_snd)
  have hclamp_int :
      Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => Xc xy * Yc xy)
        joint := by
    refine Integrable.of_bound (hXc_meas.mul hYc_meas).aestronglyMeasurable 1 ?_
    filter_upwards with xy
    have hXc_range := clamp01_mem_Icc (X xy)
    have hYc_range := clamp01_mem_Icc (Y xy)
    have hprod_nonneg : 0 ≤ Xc xy * Yc xy :=
      mul_nonneg hXc_range.1 hYc_range.1
    have hprod_le_one : Xc xy * Yc xy ≤ (1 : ℝ) :=
      calc
        Xc xy * Yc xy ≤ 1 * Yc xy :=
          mul_le_mul_of_nonneg_right hXc_range.2 hYc_range.1
        _ ≤ 1 := by simpa using hYc_range.2
    rw [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
    exact hprod_le_one
  have hdX_meas : AEStronglyMeasurable dX joint := by
    exact ((H.left.measurable.comp measurable_fst).sub hXc_meas).aestronglyMeasurable
  have hdY_meas : AEStronglyMeasurable dY joint := by
    exact ((H.right.measurable.comp measurable_snd).sub hYc_meas).aestronglyMeasurable
  have hdX_sq_int :
      Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => dX xy ^ (2 : ℕ))
        joint := by
    have hmap :
        Integrable
          (fun xy : (Fin n → ℝ) × (Fin m → ℝ) =>
            (F xy.1 - clamp01 (F xy.1)) ^ (2 : ℕ)) joint := by
      have h := H.left.clampErrorSquareIntegrable
      have h' :
          Integrable
            (fun x : Fin n → ℝ => (F x - clamp01 (F x)) ^ (2 : ℕ))
            (joint.map Prod.fst) := by
        simpa [hfst] using h
      have hmeas :
          AEStronglyMeasurable
            (fun x : Fin n → ℝ => (F x - clamp01 (F x)) ^ (2 : ℕ))
            (joint.map Prod.fst) :=
        ((H.left.measurable.sub (measurable_clamp01_comp H.left.measurable)).pow_const
          (2 : ℕ)).aestronglyMeasurable
      rw [integrable_map_measure hmeas measurable_fst.aemeasurable] at h'
      simpa [Function.comp_def] using h'
    simpa [dX, X, Xc] using hmap
  have hdY_sq_int :
      Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => dY xy ^ (2 : ℕ))
        joint := by
    have hmap :
        Integrable
          (fun xy : (Fin n → ℝ) × (Fin m → ℝ) =>
            (G xy.2 - clamp01 (G xy.2)) ^ (2 : ℕ)) joint := by
      have h := H.right.clampErrorSquareIntegrable
      have h' :
          Integrable
            (fun y : Fin m → ℝ => (G y - clamp01 (G y)) ^ (2 : ℕ))
            (joint.map Prod.snd) := by
        simpa [hsnd] using h
      have hmeas :
          AEStronglyMeasurable
            (fun y : Fin m → ℝ => (G y - clamp01 (G y)) ^ (2 : ℕ))
            (joint.map Prod.snd) :=
        ((H.right.measurable.sub (measurable_clamp01_comp H.right.measurable)).pow_const
          (2 : ℕ)).aestronglyMeasurable
      rw [integrable_map_measure hmeas measurable_snd.aemeasurable] at h'
      simpa [Function.comp_def] using h'
    simpa [dY, Y, Yc] using hmap
  have hdX_abs_int :
      Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => |dX xy|) joint := by
    have hmem : MemLp dX (2 : ENNReal) joint :=
      (memLp_two_iff_integrable_sq hdX_meas).2 (by simpa [pow_two] using hdX_sq_int)
    exact hmem.integrable (μ := joint) (q := (2 : ENNReal)) (by norm_num) |>.abs
  have hdY_abs_int :
      Integrable (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => |dY xy|) joint := by
    have hmem : MemLp dY (2 : ENNReal) joint :=
      (memLp_two_iff_integrable_sq hdY_meas).2 (by simpa [pow_two] using hdY_sq_int)
    exact hmem.integrable (μ := joint) (q := (2 : ENNReal)) (by norm_num) |>.abs
  have hdX_abs_mul_dY_abs_int :
      Integrable
        (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => |dX xy| * |dY xy|)
        joint := by
    have hmemX :
        MemLp (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => |dX xy|)
          (2 : ENNReal) joint := by
      have hmem : MemLp dX (2 : ENNReal) joint :=
        (memLp_two_iff_integrable_sq hdX_meas).2 (by simpa [pow_two] using hdX_sq_int)
      change MemLp |dX| (2 : ENNReal) joint
      exact MeasureTheory.MemLp.abs (μ := joint) (p := (2 : ENNReal)) (f := dX) hmem
    have hmemY :
        MemLp (fun xy : (Fin n → ℝ) × (Fin m → ℝ) => |dY xy|)
          (2 : ENNReal) joint := by
      have hmem : MemLp dY (2 : ENNReal) joint :=
        (memLp_two_iff_integrable_sq hdY_meas).2 (by simpa [pow_two] using hdY_sq_int)
      change MemLp |dY| (2 : ENNReal) joint
      exact MeasureTheory.MemLp.abs (μ := joint) (p := (2 : ENNReal)) (f := dY) hmem
    have : ENNReal.HolderTriple (2 : ENNReal) (2 : ENNReal) (1 : ENNReal) := by
      infer_instance
    exact MeasureTheory.MemLp.integrable_mul (μ := joint) hmemX hmemY
  have hright_int :
      Integrable
        (fun xy : (Fin n → ℝ) × (Fin m → ℝ) =>
          |dX xy| * |dY xy| + |dX xy| + |dY xy|)
        joint :=
    (hdX_abs_mul_dY_abs_int.add hdX_abs_int).add hdY_abs_int
  have hdiff_int :
      Integrable
        (fun xy : (Fin n → ℝ) × (Fin m → ℝ) =>
          X xy * Y xy - Xc xy * Yc xy)
        joint :=
    hraw_int'.sub hclamp_int
  have hdiff_eq :
      rectangularGaussianRawTargetProduct joint F G -
          rectangularGaussianClampedTargetProduct joint F G =
        ∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
          X xy * Y xy - Xc xy * Yc xy ∂joint := by
    change
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), X xy * Y xy ∂joint) -
          (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), Xc xy * Yc xy ∂joint)
        =
      ∫ xy : (Fin n → ℝ) × (Fin m → ℝ), X xy * Y xy - Xc xy * Yc xy ∂joint
    rw [integral_sub hraw_int' hclamp_int]
  have hpoint :
      ∀ xy : (Fin n → ℝ) × (Fin m → ℝ),
        |X xy * Y xy - Xc xy * Yc xy|
          ≤ |dX xy| * |dY xy| + |dX xy| + |dY xy| := by
    intro xy
    simpa [Xc, Yc, dX, dY] using
      abs_mul_sub_clamp01_mul_clamp01_le (X xy) (Y xy)
  have hmono :
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        |X xy * Y xy - Xc xy * Yc xy| ∂joint)
        ≤
      ∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂joint := by
    exact integral_mono hdiff_int.abs hright_int hpoint
  have hsplit :
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂joint)
        =
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| * |dY xy| ∂joint) +
        (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| ∂joint) +
        (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dY xy| ∂joint) := by
    calc
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂joint)
          =
        (∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
          |dX xy| * |dY xy| + |dX xy| ∂joint) +
          (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dY xy| ∂joint) := by
          exact integral_add (hdX_abs_mul_dY_abs_int.add hdX_abs_int) hdY_abs_int
      _ =
        (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| * |dY xy| ∂joint) +
          (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| ∂joint) +
          (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dY xy| ∂joint) := by
          rw [integral_add hdX_abs_mul_dY_abs_int hdX_abs_int]
  have hXsq :
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), dX xy ^ (2 : ℕ) ∂joint)
        =
      gaussianClampSecondError n F := by
    simpa [dX, X, Xc] using
      rectangularJoint_left_clampSecondIntegral_eq joint hfst F H.left
  have hYsq :
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), dY xy ^ (2 : ℕ) ∂joint)
        =
      gaussianClampSecondError m G := by
    simpa [dY, Y, Yc] using
      rectangularJoint_right_clampSecondIntegral_eq joint hsnd G H.right
  have hprod_bound :
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| * |dY xy| ∂joint)
        ≤
      Real.sqrt (gaussianClampSecondError n F) *
        Real.sqrt (gaussianClampSecondError m G) := by
    have hbase :=
      integral_abs_mul_abs_le_sqrt_integral_sq_mul_sqrt_integral_sq
        joint dX dY hdX_meas hdY_meas hdX_sq_int hdY_sq_int
    simpa [hXsq, hYsq] using hbase
  have hX_abs_bound :
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| ∂joint)
        ≤ Real.sqrt (gaussianClampSecondError n F) := by
    have hbase :=
      Gaussian.integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure
        joint dX hdX_meas hdX_sq_int
    simpa [hXsq] using hbase
  have hY_abs_bound :
      (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dY xy| ∂joint)
        ≤ Real.sqrt (gaussianClampSecondError m G) := by
    have hbase :=
      Gaussian.integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure
        joint dY hdY_meas hdY_sq_int
    simpa [hYsq] using hbase
  have habs_int :
      |∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
          X xy * Y xy - Xc xy * Yc xy ∂joint|
        ≤
      ∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
        |X xy * Y xy - Xc xy * Yc xy| ∂joint := by
    simpa using
      (MeasureTheory.abs_integral_le_integral_abs
        (μ := joint)
        (f := fun xy : (Fin n → ℝ) × (Fin m → ℝ) =>
          X xy * Y xy - Xc xy * Yc xy))
  have hF :
      gaussianClampSecondError n F ≤ ζ :=
    (gaussianClampSecondError_left_le_rectangularPairTargetTruncMean F G).trans hζ
  have hG :
      gaussianClampSecondError m G ≤ ζ :=
    (gaussianClampSecondError_right_le_rectangularPairTargetTruncMean F G).trans hζ
  have hζ_nonneg : 0 ≤ ζ :=
    (gaussianClampSecondError_nonneg n F).trans hF
  have hsqrtF : Real.sqrt (gaussianClampSecondError n F) ≤ Real.sqrt ζ :=
    Real.sqrt_le_sqrt hF
  have hsqrtG : Real.sqrt (gaussianClampSecondError m G) ≤ Real.sqrt ζ :=
    Real.sqrt_le_sqrt hG
  have hprod_zeta :
      Real.sqrt (gaussianClampSecondError n F) *
          Real.sqrt (gaussianClampSecondError m G)
        ≤ ζ := by
    have hprod :
        Real.sqrt (gaussianClampSecondError n F) *
            Real.sqrt (gaussianClampSecondError m G)
          ≤ Real.sqrt ζ * Real.sqrt ζ :=
      mul_le_mul hsqrtF hsqrtG (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt_mul : Real.sqrt ζ * Real.sqrt ζ = ζ := by
      simpa [pow_two] using Real.sq_sqrt hζ_nonneg
    linarith
  calc
    |rectangularGaussianRawTargetProduct joint F G -
        rectangularGaussianClampedTargetProduct joint F G|
        =
      |∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
          X xy * Y xy - Xc xy * Yc xy ∂joint| := by
          rw [hdiff_eq]
    _ ≤ ∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
          |X xy * Y xy - Xc xy * Yc xy| ∂joint :=
          habs_int
    _ ≤ ∫ xy : (Fin n → ℝ) × (Fin m → ℝ),
          |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂joint :=
          hmono
    _ =
        (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| * |dY xy| ∂joint) +
          (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dX xy| ∂joint) +
          (∫ xy : (Fin n → ℝ) × (Fin m → ℝ), |dY xy| ∂joint) := hsplit
    _ ≤
        Real.sqrt (gaussianClampSecondError n F) *
            Real.sqrt (gaussianClampSecondError m G) +
          Real.sqrt (gaussianClampSecondError n F) +
          Real.sqrt (gaussianClampSecondError m G) := by
          linarith
    _ ≤ ζ + 2 * Real.sqrt ζ := by
          linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
