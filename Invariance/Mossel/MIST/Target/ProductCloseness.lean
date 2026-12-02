import Invariance.Mossel.MIST.Target.TruncTransfer
import Invariance.Mossel.Truncation.Closeness
import Gaussian.Bivariate.Product

/-!
# Gaussian product closeness under clamping

This file proves the Gaussian analogue, for correlated products, of the finite truncation
estimates in `Invariance.Mossel.Truncation.Closeness`. In the proof of Theorem 6.3 of Mossel,
"Gaussian bounds for noise correlation of functions", the Gaussian replacement functions are not
a priori `[0, 1]`-valued, and Borell's theorem is applied only after clamping. The main theorem,
`abs_gaussianProductStability_sub_gaussianClampedTargetProduct_le`, bounds the change from the raw
correlated Gaussian product `E[F(X) G(Y)]` to the clamped one by the second-moment clamp errors
`ζ_F, ζ_G` that also control the mean shift: the change is at most
`√ζ_F √ζ_G + √ζ_F + √ζ_G`.
-/

namespace Invariance.Mossel

open scoped ENNReal
open MeasureTheory


noncomputable section

/--
Cauchy–Schwarz for a product of absolute values on a probability space:
`∫ |f| |g| ≤ √(∫ f²) √(∫ g²)`.

This is the continuous analogue of the finite estimate
`avg_abs_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment`.
-/
theorem integral_abs_mul_abs_le_sqrt_integral_sq_mul_sqrt_integral_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f g : α → ℝ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun x : α => f x ^ (2 : ℕ)) μ)
    (hg_sq : Integrable (fun x : α => g x ^ (2 : ℕ)) μ) :
    (∫ x, |f x| * |g x| ∂μ)
      ≤
    Real.sqrt (∫ x, f x ^ (2 : ℕ) ∂μ) *
      Real.sqrt (∫ x, g x ^ (2 : ℕ) ∂μ) := by
  have hf_nonneg : 0 ≤ᵐ[μ] fun x : α => |f x| := by
    filter_upwards with x
    exact abs_nonneg _
  have hg_nonneg : 0 ≤ᵐ[μ] fun x : α => |g x| := by
    filter_upwards with x
    exact abs_nonneg _
  have hf_memLp : MemLp f (2 : ENNReal) μ :=
    (memLp_two_iff_integrable_sq hf_meas).2 (by simpa [pow_two] using hf_sq)
  have hg_memLp : MemLp g (2 : ENNReal) μ :=
    (memLp_two_iff_integrable_sq hg_meas).2 (by simpa [pow_two] using hg_sq)
  have hf_abs_memLp : MemLp (fun x : α => |f x|) (2 : ENNReal) μ := by
    change MemLp |f| (2 : ENNReal) μ
    exact MeasureTheory.MemLp.abs (μ := μ) (p := (2 : ENNReal)) (f := f) hf_memLp
  have hg_abs_memLp : MemLp (fun x : α => |g x|) (2 : ENNReal) μ := by
    change MemLp |g| (2 : ENNReal) μ
    exact MeasureTheory.MemLp.abs (μ := μ) (p := (2 : ENNReal)) (f := g) hg_memLp
  have hconj : (2 : ℝ).HolderConjugate (2 : ℝ) := by
    constructor <;> norm_num
  have hf_abs_memLp' :
      MemLp (fun x : α => |f x|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hf_abs_memLp
  have hg_abs_memLp' :
      MemLp (fun x : α => |g x|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hg_abs_memLp
  have hholder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) hconj
      hf_nonneg hg_nonneg hf_abs_memLp' hg_abs_memLp'
  simpa [Real.rpow_natCast, Real.sqrt_eq_rpow] using hholder

/--
If two Gaussian target observables have finite second moments under their
standard Gaussian marginals, then their product is integrable under the
coordinatewise correlated Gaussian coupling.
-/
theorem integrable_mul_comp_bivariateGaussianPi_of_integrable_sq
    {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (F G : (Fin N → ℝ) → ℝ)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_sq :
      Integrable (fun x : Fin N → ℝ => F x ^ (2 : ℕ)) (gaussianPi N))
    (hG_sq :
      Integrable (fun x : Fin N → ℝ => G x ^ (2 : ℕ)) (gaussianPi N)) :
    Integrable
      (fun xy : Fin N → ℝ × ℝ =>
        F (Gaussian.projFstPi (n := N) xy) *
          G (Gaussian.projSndPi (n := N) xy))
      (Gaussian.bivariateGaussianPi N ρ) := by
  let μ2n : Measure (Fin N → ℝ × ℝ) := Gaussian.bivariateGaussianPi N ρ
  let XF : (Fin N → ℝ × ℝ) → ℝ := fun xy => F (Gaussian.projFstPi (n := N) xy)
  let YG : (Fin N → ℝ × ℝ) → ℝ := fun xy => G (Gaussian.projSndPi (n := N) xy)
  have : IsProbabilityMeasure μ2n := by
    dsimp [μ2n, Gaussian.bivariateGaussianPi]
    infer_instance
  have hXF_meas : AEStronglyMeasurable XF μ2n := by
    exact (hF_meas.comp (Gaussian.measurable_projFstPi (n := N))).aestronglyMeasurable
  have hYG_meas : AEStronglyMeasurable YG μ2n := by
    exact (hG_meas.comp (Gaussian.measurable_projSndPi (n := N))).aestronglyMeasurable
  have hXF_sq :
      Integrable (fun xy : Fin N → ℝ × ℝ => XF xy ^ (2 : ℕ)) μ2n := by
    simpa [μ2n, XF] using
      Gaussian.integrable_comp_projFstPi (n := N) (ρ := ρ)
        (fun x : Fin N → ℝ => F x ^ (2 : ℕ)) hF_sq
  have hYG_sq :
      Integrable (fun xy : Fin N → ℝ × ℝ => YG xy ^ (2 : ℕ)) μ2n := by
    simpa [μ2n, YG] using
      Gaussian.integrable_comp_projSndPi (n := N) (ρ := ρ) hρ
        (fun x : Fin N → ℝ => G x ^ (2 : ℕ)) hG_sq
  have hXF_memLp : MemLp XF (2 : ENNReal) μ2n :=
    (memLp_two_iff_integrable_sq hXF_meas).2 (by simpa [pow_two] using hXF_sq)
  have hYG_memLp : MemLp YG (2 : ENNReal) μ2n :=
    (memLp_two_iff_integrable_sq hYG_meas).2 (by simpa [pow_two] using hYG_sq)
  have : ENNReal.HolderTriple (2 : ENNReal) (2 : ENNReal) (1 : ENNReal) := by
    infer_instance
  change Integrable (XF * YG) μ2n
  exact MeasureTheory.MemLp.integrable_mul (μ := μ2n) hXF_memLp hYG_memLp

namespace FiniteProbabilityMass

/--
Under the `ρ`-correlated Gaussian coupling (`0 < ρ < 1`), clamping both targets to `[0, 1]`
changes the correlated product by at most `√ζ_F √ζ_G + √ζ_F + √ζ_G`, where `ζ_F, ζ_G` are the
Gaussian clamp errors `gaussianClampSecondError`.

Besides `GaussianTargetPairRegular` (square-integrability of the clamp errors and the marginal
identities), the only hypothesis is integrability of the raw product under the correlated
coupling; for polynomial coefficient targets it follows from the Gaussian coefficient model.
-/
theorem abs_gaussianProductStability_sub_gaussianClampedTargetProduct_le
    {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (F G : (Fin N → ℝ) → ℝ)
    (H : GaussianTargetPairRegular N F G)
    (hraw_int :
      Integrable
        (fun xy : Fin N → ℝ × ℝ =>
          F (Gaussian.projFstPi (n := N) xy) *
            G (Gaussian.projSndPi (n := N) xy))
        (Gaussian.bivariateGaussianPi N ρ)) :
    |gaussianProductStability N ρ F G -
        gaussianClampedTargetProduct N ρ F G|
      ≤
    Real.sqrt (gaussianClampSecondError N F) *
        Real.sqrt (gaussianClampSecondError N G) +
      Real.sqrt (gaussianClampSecondError N F) +
      Real.sqrt (gaussianClampSecondError N G) := by
  let μ2n : Measure (Fin N → ℝ × ℝ) := Gaussian.bivariateGaussianPi N ρ
  let X : (Fin N → ℝ × ℝ) → ℝ := fun xy => F (Gaussian.projFstPi (n := N) xy)
  let Y : (Fin N → ℝ × ℝ) → ℝ := fun xy => G (Gaussian.projSndPi (n := N) xy)
  let Xc : (Fin N → ℝ × ℝ) → ℝ := fun xy => clamp01 (X xy)
  let Yc : (Fin N → ℝ × ℝ) → ℝ := fun xy => clamp01 (Y xy)
  let dX : (Fin N → ℝ × ℝ) → ℝ := fun xy => X xy - Xc xy
  let dY : (Fin N → ℝ × ℝ) → ℝ := fun xy => Y xy - Yc xy
  have : IsProbabilityMeasure μ2n := by
    dsimp [μ2n, Gaussian.bivariateGaussianPi]
    infer_instance
  have hXc_meas : Measurable Xc := by
    exact measurable_clamp01_comp (H.left.measurable.comp (Gaussian.measurable_projFstPi (n := N)))
  have hYc_meas : Measurable Yc := by
    exact measurable_clamp01_comp (H.right.measurable.comp (Gaussian.measurable_projSndPi (n := N)))
  have hclamp_int : Integrable (fun xy : Fin N → ℝ × ℝ => Xc xy * Yc xy) μ2n := by
    refine Integrable.of_bound (hXc_meas.mul hYc_meas).aestronglyMeasurable 1 ?_
    filter_upwards with xy
    have hXc_range := clamp01_mem_Icc (X xy)
    have hYc_range := clamp01_mem_Icc (Y xy)
    have hprod_nonneg : 0 ≤ Xc xy * Yc xy :=
      mul_nonneg hXc_range.1 hYc_range.1
    have hprod_le_one : Xc xy * Yc xy ≤ (1 : ℝ) := by
      calc
        Xc xy * Yc xy ≤ 1 * Yc xy :=
          mul_le_mul_of_nonneg_right hXc_range.2 hYc_range.1
        _ ≤ 1 := by simpa using hYc_range.2
    rw [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
    exact hprod_le_one
  have hdX_meas : AEStronglyMeasurable dX μ2n := by
    exact ((H.left.measurable.comp (Gaussian.measurable_projFstPi (n := N))).sub hXc_meas).aestronglyMeasurable
  have hdY_meas : AEStronglyMeasurable dY μ2n := by
    exact ((H.right.measurable.comp (Gaussian.measurable_projSndPi (n := N))).sub hYc_meas).aestronglyMeasurable
  have hdX_sq_int : Integrable (fun xy : Fin N → ℝ × ℝ => dX xy ^ (2 : ℕ)) μ2n := by
    simpa [μ2n, dX, X, Xc] using
      Gaussian.integrable_comp_projFstPi (n := N) (ρ := ρ)
        (fun x : Fin N → ℝ => (F x - clamp01 (F x)) ^ (2 : ℕ))
        H.left.clampErrorSquareIntegrable
  have hdY_sq_int : Integrable (fun xy : Fin N → ℝ × ℝ => dY xy ^ (2 : ℕ)) μ2n := by
    simpa [μ2n, dY, Y, Yc] using
      Gaussian.integrable_comp_projSndPi (n := N) (ρ := ρ) hρ
        (fun x : Fin N → ℝ => (G x - clamp01 (G x)) ^ (2 : ℕ))
        H.right.clampErrorSquareIntegrable
  have hdX_abs_int : Integrable (fun xy : Fin N → ℝ × ℝ => |dX xy|) μ2n := by
    have hmem : MemLp dX (2 : ENNReal) μ2n :=
      (memLp_two_iff_integrable_sq hdX_meas).2 (by simpa [pow_two] using hdX_sq_int)
    exact hmem.integrable (μ := μ2n) (q := (2 : ENNReal)) (by norm_num) |>.abs
  have hdY_abs_int : Integrable (fun xy : Fin N → ℝ × ℝ => |dY xy|) μ2n := by
    have hmem : MemLp dY (2 : ENNReal) μ2n :=
      (memLp_two_iff_integrable_sq hdY_meas).2 (by simpa [pow_two] using hdY_sq_int)
    exact hmem.integrable (μ := μ2n) (q := (2 : ENNReal)) (by norm_num) |>.abs
  have hdX_abs_mul_dY_abs_int :
      Integrable (fun xy : Fin N → ℝ × ℝ => |dX xy| * |dY xy|) μ2n := by
    have hmemX : MemLp (fun xy : Fin N → ℝ × ℝ => |dX xy|) (2 : ENNReal) μ2n := by
      have hmem : MemLp dX (2 : ENNReal) μ2n :=
        (memLp_two_iff_integrable_sq hdX_meas).2 (by simpa [pow_two] using hdX_sq_int)
      change MemLp |dX| (2 : ENNReal) μ2n
      exact MeasureTheory.MemLp.abs (μ := μ2n) (p := (2 : ENNReal)) (f := dX) hmem
    have hmemY : MemLp (fun xy : Fin N → ℝ × ℝ => |dY xy|) (2 : ENNReal) μ2n := by
      have hmem : MemLp dY (2 : ENNReal) μ2n :=
        (memLp_two_iff_integrable_sq hdY_meas).2 (by simpa [pow_two] using hdY_sq_int)
      change MemLp |dY| (2 : ENNReal) μ2n
      exact MeasureTheory.MemLp.abs (μ := μ2n) (p := (2 : ENNReal)) (f := dY) hmem
    have : ENNReal.HolderTriple (2 : ENNReal) (2 : ENNReal) (1 : ENNReal) := by
      infer_instance
    exact MeasureTheory.MemLp.integrable_mul (μ := μ2n) hmemX hmemY
  have hright_int :
      Integrable
        (fun xy : Fin N → ℝ × ℝ =>
          |dX xy| * |dY xy| + |dX xy| + |dY xy|)
        μ2n := by
    exact (hdX_abs_mul_dY_abs_int.add hdX_abs_int).add hdY_abs_int
  have hdiff_int :
      Integrable
        (fun xy : Fin N → ℝ × ℝ => X xy * Y xy - Xc xy * Yc xy)
        μ2n := by
    exact hraw_int.sub hclamp_int
  have hdiff_eq :
      gaussianProductStability N ρ F G -
          gaussianClampedTargetProduct N ρ F G =
        ∫ xy : Fin N → ℝ × ℝ, X xy * Y xy - Xc xy * Yc xy ∂μ2n := by
    change
      (∫ xy : Fin N → ℝ × ℝ, X xy * Y xy ∂μ2n) -
          (∫ xy : Fin N → ℝ × ℝ, Xc xy * Yc xy ∂μ2n) =
        ∫ xy : Fin N → ℝ × ℝ, X xy * Y xy - Xc xy * Yc xy ∂μ2n
    rw [integral_sub hraw_int hclamp_int]
  have hpoint :
      ∀ xy : Fin N → ℝ × ℝ,
        |X xy * Y xy - Xc xy * Yc xy|
          ≤ |dX xy| * |dY xy| + |dX xy| + |dY xy| := by
    intro xy
    simpa [Xc, Yc, dX, dY] using abs_mul_sub_clamp01_mul_clamp01_le (X xy) (Y xy)
  have hmono :
      (∫ xy : Fin N → ℝ × ℝ, |X xy * Y xy - Xc xy * Yc xy| ∂μ2n)
        ≤
      ∫ xy : Fin N → ℝ × ℝ,
        |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂μ2n := by
    exact integral_mono hdiff_int.abs hright_int hpoint
  have hsplit :
      (∫ xy : Fin N → ℝ × ℝ,
        |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂μ2n)
        =
      (∫ xy : Fin N → ℝ × ℝ, |dX xy| * |dY xy| ∂μ2n) +
        (∫ xy : Fin N → ℝ × ℝ, |dX xy| ∂μ2n) +
        (∫ xy : Fin N → ℝ × ℝ, |dY xy| ∂μ2n) := by
    calc
      (∫ xy : Fin N → ℝ × ℝ,
        |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂μ2n)
          =
        (∫ xy : Fin N → ℝ × ℝ, |dX xy| * |dY xy| + |dX xy| ∂μ2n) +
          (∫ xy : Fin N → ℝ × ℝ, |dY xy| ∂μ2n) := by
          exact integral_add (hdX_abs_mul_dY_abs_int.add hdX_abs_int) hdY_abs_int
      _ =
        (∫ xy : Fin N → ℝ × ℝ, |dX xy| * |dY xy| ∂μ2n) +
          (∫ xy : Fin N → ℝ × ℝ, |dX xy| ∂μ2n) +
          (∫ xy : Fin N → ℝ × ℝ, |dY xy| ∂μ2n) := by
          rw [integral_add hdX_abs_mul_dY_abs_int hdX_abs_int]
  have hprod_bound :
      (∫ xy : Fin N → ℝ × ℝ, |dX xy| * |dY xy| ∂μ2n)
        ≤
      Real.sqrt (gaussianClampSecondError N F) *
        Real.sqrt (gaussianClampSecondError N G) := by
    have hbase :=
      integral_abs_mul_abs_le_sqrt_integral_sq_mul_sqrt_integral_sq
        μ2n dX dY hdX_meas hdY_meas hdX_sq_int hdY_sq_int
    have hXsq :
        (∫ xy : Fin N → ℝ × ℝ, dX xy ^ (2 : ℕ) ∂μ2n)
          = gaussianClampSecondError N F := by
      simpa [μ2n, dX, X, Xc, gaussianClampSecondError, gaussianMean] using
        Gaussian.integral_comp_projFstPi (n := N) (ρ := ρ)
          (fun x : Fin N → ℝ => (F x - clamp01 (F x)) ^ (2 : ℕ))
          H.left.clampErrorSquareIntegrable
    have hYsq :
        (∫ xy : Fin N → ℝ × ℝ, dY xy ^ (2 : ℕ) ∂μ2n)
          = gaussianClampSecondError N G := by
      simpa [μ2n, dY, Y, Yc, gaussianClampSecondError, gaussianMean] using
        Gaussian.integral_comp_projSndPi (n := N) (ρ := ρ) hρ
          (fun x : Fin N → ℝ => (G x - clamp01 (G x)) ^ (2 : ℕ))
          H.right.clampErrorSquareIntegrable
    simpa [hXsq, hYsq] using hbase
  have hX_abs_bound :
      (∫ xy : Fin N → ℝ × ℝ, |dX xy| ∂μ2n)
        ≤ Real.sqrt (gaussianClampSecondError N F) := by
    have hbase :=
      Gaussian.integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure
        μ2n dX hdX_meas hdX_sq_int
    have hXsq :
        (∫ xy : Fin N → ℝ × ℝ, dX xy ^ (2 : ℕ) ∂μ2n)
          = gaussianClampSecondError N F := by
      simpa [μ2n, dX, X, Xc, gaussianClampSecondError, gaussianMean] using
        Gaussian.integral_comp_projFstPi (n := N) (ρ := ρ)
          (fun x : Fin N → ℝ => (F x - clamp01 (F x)) ^ (2 : ℕ))
          H.left.clampErrorSquareIntegrable
    simpa [hXsq] using hbase
  have hY_abs_bound :
      (∫ xy : Fin N → ℝ × ℝ, |dY xy| ∂μ2n)
        ≤ Real.sqrt (gaussianClampSecondError N G) := by
    have hbase :=
      Gaussian.integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure
        μ2n dY hdY_meas hdY_sq_int
    have hYsq :
        (∫ xy : Fin N → ℝ × ℝ, dY xy ^ (2 : ℕ) ∂μ2n)
          = gaussianClampSecondError N G := by
      simpa [μ2n, dY, Y, Yc, gaussianClampSecondError, gaussianMean] using
        Gaussian.integral_comp_projSndPi (n := N) (ρ := ρ) hρ
          (fun x : Fin N → ℝ => (G x - clamp01 (G x)) ^ (2 : ℕ))
          H.right.clampErrorSquareIntegrable
    simpa [hYsq] using hbase
  have habs_int :
      |∫ xy : Fin N → ℝ × ℝ, X xy * Y xy - Xc xy * Yc xy ∂μ2n|
        ≤
      ∫ xy : Fin N → ℝ × ℝ, |X xy * Y xy - Xc xy * Yc xy| ∂μ2n := by
    simpa using
      (MeasureTheory.abs_integral_le_integral_abs
        (μ := μ2n)
        (f := fun xy : Fin N → ℝ × ℝ => X xy * Y xy - Xc xy * Yc xy))
  calc
    |gaussianProductStability N ρ F G -
        gaussianClampedTargetProduct N ρ F G|
        = |∫ xy : Fin N → ℝ × ℝ, X xy * Y xy - Xc xy * Yc xy ∂μ2n| := by
          rw [hdiff_eq]
    _ ≤ ∫ xy : Fin N → ℝ × ℝ, |X xy * Y xy - Xc xy * Yc xy| ∂μ2n :=
          habs_int
    _ ≤ ∫ xy : Fin N → ℝ × ℝ,
          |dX xy| * |dY xy| + |dX xy| + |dY xy| ∂μ2n :=
          hmono
    _ =
        (∫ xy : Fin N → ℝ × ℝ, |dX xy| * |dY xy| ∂μ2n) +
          (∫ xy : Fin N → ℝ × ℝ, |dX xy| ∂μ2n) +
          (∫ xy : Fin N → ℝ × ℝ, |dY xy| ∂μ2n) := hsplit
    _ ≤
        Real.sqrt (gaussianClampSecondError N F) *
            Real.sqrt (gaussianClampSecondError N G) +
          Real.sqrt (gaussianClampSecondError N F) +
          Real.sqrt (gaussianClampSecondError N G) := by
          linarith

/--
If the clamp errors satisfy `ζ_F ≤ δF` and `ζ_G ≤ δG`, clamping changes the correlated Gaussian
product by at most `√δF √δG + √δF + √δG`.
-/
theorem abs_gaussianProductStability_sub_gaussianClampedTargetProduct_le_of_errors
    {N : ℕ} {ρ δF δG : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (F G : (Fin N → ℝ) → ℝ)
    (H : GaussianTargetPairRegular N F G)
    (hraw_int :
      Integrable
        (fun xy : Fin N → ℝ × ℝ =>
          F (Gaussian.projFstPi (n := N) xy) *
            G (Gaussian.projSndPi (n := N) xy))
        (Gaussian.bivariateGaussianPi N ρ))
    (hF : gaussianClampSecondError N F ≤ δF)
    (hG : gaussianClampSecondError N G ≤ δG) :
    |gaussianProductStability N ρ F G -
        gaussianClampedTargetProduct N ρ F G|
      ≤ Real.sqrt δF * Real.sqrt δG + Real.sqrt δF + Real.sqrt δG := by
  have hbase :=
    abs_gaussianProductStability_sub_gaussianClampedTargetProduct_le
      hρ F G H hraw_int
  have hsqrtF : Real.sqrt (gaussianClampSecondError N F) ≤ Real.sqrt δF :=
    Real.sqrt_le_sqrt hF
  have hsqrtG : Real.sqrt (gaussianClampSecondError N G) ≤ Real.sqrt δG :=
    Real.sqrt_le_sqrt hG
  have hprod :
      Real.sqrt (gaussianClampSecondError N F) *
          Real.sqrt (gaussianClampSecondError N G)
        ≤ Real.sqrt δF * Real.sqrt δG :=
    mul_le_mul hsqrtF hsqrtG (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith

/--
If `gaussianPairTargetTruncMean N F G ≤ ζ` (the sum of the two clamp errors), clamping changes the
correlated Gaussian product by at most `ζ + 2 √ζ`.
-/
theorem abs_gaussianProductStability_sub_gaussianClampedTargetProduct_le_of_pairTargetTruncMean
    {N : ℕ} {ρ ζ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (F G : (Fin N → ℝ) → ℝ)
    (H : GaussianTargetPairRegular N F G)
    (hraw_int :
      Integrable
        (fun xy : Fin N → ℝ × ℝ =>
          F (Gaussian.projFstPi (n := N) xy) *
            G (Gaussian.projSndPi (n := N) xy))
        (Gaussian.bivariateGaussianPi N ρ))
    (hζ : gaussianPairTargetTruncMean N F G ≤ ζ) :
    |gaussianProductStability N ρ F G -
        gaussianClampedTargetProduct N ρ F G|
      ≤ ζ + 2 * Real.sqrt ζ := by
  have hF :
      gaussianClampSecondError N F ≤ ζ :=
    (gaussianClampSecondError_left_le_pairTargetTruncMean N F G).trans hζ
  have hG :
      gaussianClampSecondError N G ≤ ζ :=
    (gaussianClampSecondError_right_le_pairTargetTruncMean N F G).trans hζ
  have hbase :=
    abs_gaussianProductStability_sub_gaussianClampedTargetProduct_le_of_errors
      hρ F G H hraw_int hF hG
  have hζ_nonneg : 0 ≤ ζ :=
    (gaussianClampSecondError_nonneg N F).trans hF
  have hsqrt_mul : Real.sqrt ζ * Real.sqrt ζ = ζ := by
    simpa [pow_two] using Real.sq_sqrt hζ_nonneg
  nlinarith [hbase]

end FiniteProbabilityMass

end

end Invariance.Mossel
