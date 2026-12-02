import ForMathlib.MeasureTheory.SignedMeasure.FromDensity
import ForMathlib.MeasureTheory.SignedMeasure.C0Norm
import ForMathlib.MeasureTheory.SignedMeasure.RnDerivCLM
import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import ForMathlib.MeasureTheory.SignedRMK.Bridge
import Mathlib.Basic.ENNReal.Real
import ForMathlib.MeasureTheory.WithDensityIntegral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# The `C₀` integration functional of a density signed measure

For a finite measure `μ` and a measurable `g` with `|g| ≤ 1` a.e., the integration functional
`SignedMeasure.c0SignedIntegralCLM s` on `C₀(X, ℝ)` of the signed measure
`s = μ.withDensityᵥ g` (`ofMeasureDensity μ g`) is the multiplier functional
`f ↦ ∫ g * f dμ` (`c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul`; the
a.e.-strongly-measurable case is
`c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul_of_aestronglyMeasurable`). This
matches a functional given as `φ ↦ ∫ φ * g dμ`, such as the coordinate distributional derivative
`Gaussian.coordDistDeriv`, with a signed measure. The proof writes `s` as the difference of the
measures with densities `g⁺` and `g⁻` and applies `SignedRMK.clm_eq_c0SignedIntegralCLM_of_repr`.

The file also computes the total variation of `μ.withDensityᵥ g` for integrable measurable `g`,
namely `|g| · μ` (`totalVariation_ofMeasureDensity_eq`), and its Radon–Nikodym derivative with
respect to that total variation, the sign of `g` (`rnDeriv_totalVariation_ofMeasureDensity_eq`).
-/

namespace ForMathlib

open _root_.MeasureTheory
open scoped ZeroAtInfty ENNReal

noncomputable section

namespace SignedMeasure

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- `(ofReal r).toReal - (ofReal (-r)).toReal = r`: the positive and negative parts of `r`. -/
lemma sub_toReal_ofReal_neg (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  by_cases hr : 0 ≤ r
  · have h1 : (ENNReal.ofReal r).toReal = r :=
      (ENNReal.toReal_ofReal_eq_iff (a := r)).2 hr
    have hneg : -r ≤ 0 := neg_nonpos.mpr hr
    have h2 : (ENNReal.ofReal (-r)).toReal = 0 := by
      have : ENNReal.ofReal (-r) = 0 := (ENNReal.ofReal_eq_zero (p := -r)).2 hneg
      simp only [this, ENNReal.toReal_zero]
    nlinarith [h1, h2]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have h1 : (ENNReal.ofReal r).toReal = 0 := by
      have : ENNReal.ofReal r = 0 := (ENNReal.ofReal_eq_zero (p := r)).2 hr'
      simp only [this, ENNReal.toReal_zero]
    have hpos : 0 ≤ -r := neg_nonneg.mpr hr'
    have h2 : (ENNReal.ofReal (-r)).toReal = -r :=
      (ENNReal.toReal_ofReal_eq_iff (a := -r)).2 hpos
    nlinarith [h1, h2]

section Aux

/-- The measure `|g| · μ` (`μ.withDensity (ENNReal.ofReal ∘ |g|)`); by
`totalVariation_ofMeasureDensity_eq` it is the total variation of `μ.withDensityᵥ g`. -/
noncomputable def totalVariationMeasure_ofMeasureDensity (μ : MeasureTheory.Measure X) (g : X → ℝ) :
    MeasureTheory.Measure X :=
  μ.withDensity fun x => ENNReal.ofReal |g x|

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [BorelSpace X] in
@[simp] lemma totalVariationMeasure_ofMeasureDensity_apply (μ : MeasureTheory.Measure X) (g : X → ℝ)
    (s : Set X) :
    totalVariationMeasure_ofMeasureDensity (X := X) μ g s =
      μ.withDensity (fun x => ENNReal.ofReal |g x|) s := rfl

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [BorelSpace X] in
/-- For a finite measure `μ` and an integrable measurable `g`, the total variation of
`μ.withDensityᵥ g` is `|g| · μ`. -/
theorem totalVariation_ofMeasureDensity_eq
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] {g : X → ℝ}
    (hg_meas : Measurable g) (hg_int : MeasureTheory.Integrable g μ) :
    (ForMathlib.SignedMeasure.ofMeasureDensity μ g).totalVariation =
      totalVariationMeasure_ofMeasureDensity (X := X) μ g := by
  classical
  -- Decompose `μ.withDensityᵥ g` as a difference of two mutually singular positive measures.
  let μPlus : MeasureTheory.Measure X := μ.withDensity fun x => ENNReal.ofReal (g x)
  let μMinus : MeasureTheory.Measure X := μ.withDensity fun x => ENNReal.ofReal (-g x)
  have : MeasureTheory.IsFiniteMeasure μPlus :=
    MeasureTheory.isFiniteMeasure_withDensity_ofReal (μ := μ) (f := g) hg_int.hasFiniteIntegral
  have : MeasureTheory.IsFiniteMeasure μMinus :=
    MeasureTheory.isFiniteMeasure_withDensity_ofReal (μ := μ) (f := fun x => -g x)
      (hg_int.neg.hasFiniteIntegral)
  have hms : MeasureTheory.Measure.MutuallySingular μPlus μMinus := by
    simpa [μPlus, μMinus] using
      (MeasureTheory.withDensity_ofReal_mutuallySingular (μ := μ) (f := g) hg_meas)
  let j : MeasureTheory.JordanDecomposition X := ⟨μPlus, μMinus, hms⟩

  have hj : (ForMathlib.SignedMeasure.ofMeasureDensity μ g) = j.toSignedMeasure := by
    have hdecomp :
        (μ.withDensityᵥ g : MeasureTheory.SignedMeasure X) =
          (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
      simpa [μPlus, μMinus] using
        (MeasureTheory.withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part
          (μ := μ) (f := g) hg_int)
    simpa [ForMathlib.SignedMeasure.ofMeasureDensity, j, MeasureTheory.JordanDecomposition.toSignedMeasure] using
      hdecomp.trans rfl

  have htjd : (ForMathlib.SignedMeasure.ofMeasureDensity μ g).toJordanDecomposition = j := by
    simp only [hj, MeasureTheory.JordanDecomposition.toJordanDecomposition_toSignedMeasure]

  have htv : (ForMathlib.SignedMeasure.ofMeasureDensity μ g).totalVariation = μPlus + μMinus := by
    simp only [MeasureTheory.SignedMeasure.totalVariation, htjd, j]

  have hsum : μPlus + μMinus = μ.withDensity (fun x => ENNReal.ofReal |g x|) := by
    ext s hs
    -- pointwise: `max g 0 + max (-g) 0 = |g|`.
    have hpoint : (fun x => ENNReal.ofReal (g x) + ENNReal.ofReal (-g x)) =
        fun x => ENNReal.ofReal |g x| := by
      funext x
      by_cases hx : 0 ≤ g x
      · have hx' : -g x ≤ 0 := neg_nonpos.mpr hx
        have : ENNReal.ofReal (-g x) = 0 := (ENNReal.ofReal_eq_zero (p := -g x)).2 hx'
        simp [abs_of_nonneg hx, this]
      · have hx' : g x ≤ 0 := le_of_not_ge hx
        have : ENNReal.ofReal (g x) = 0 := (ENNReal.ofReal_eq_zero (p := g x)).2 hx'
        simp [abs_of_nonpos hx', this]
    -- rewrite the sum of `withDensity` measures as one `withDensity` measure.
    simp [μPlus, μMinus, MeasureTheory.withDensity_apply, hs, MeasureTheory.Measure.add_apply]
    have : (∫⁻ x in s, ENNReal.ofReal |g x| ∂μ) =
        ∫⁻ x in s, ENNReal.ofReal (g x) + ENNReal.ofReal (-g x) ∂μ := by
      simp only [hpoint]
    rw [this]
    have hf : Measurable fun x => (ENNReal.ofReal (g x) : ENNReal) := hg_meas.ennreal_ofReal
    have hg : Measurable fun x => (ENNReal.ofReal (-g x) : ENNReal) := hg_meas.neg.ennreal_ofReal
    change
      (∫⁻ x, (ENNReal.ofReal (g x) : ENNReal) ∂μ.restrict s) +
          ∫⁻ x, (ENNReal.ofReal (-g x) : ENNReal) ∂μ.restrict s =
        ∫⁻ x, (ENNReal.ofReal (g x) : ENNReal) + (ENNReal.ofReal (-g x) : ENNReal) ∂μ.restrict s
    simpa [Pi.add_apply] using (MeasureTheory.lintegral_add_aux (μ := μ.restrict s) hf hg).symm

  simpa [totalVariationMeasure_ofMeasureDensity, hsum] using htv.trans hsum

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [BorelSpace X] in
/-- For a finite measure `μ` and an integrable measurable `g`, the Radon–Nikodym derivative of
`μ.withDensityᵥ g` with respect to its total variation `|g| · μ` is a.e. the sign of `g`
(`g / |g|`, and `0` where `g = 0`). -/
theorem rnDeriv_totalVariation_ofMeasureDensity_eq
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] {g : X → ℝ}
    (hg_meas : Measurable g) (hg_int : MeasureTheory.Integrable g μ) :
    (ForMathlib.SignedMeasure.ofMeasureDensity μ g).rnDeriv
        (totalVariationMeasure_ofMeasureDensity (X := X) μ g) =ᵐ[
          totalVariationMeasure_ofMeasureDensity (X := X) μ g]
      fun x => if g x = 0 then 0 else g x / |g x| := by
  classical
  let μTV : MeasureTheory.Measure X := totalVariationMeasure_ofMeasureDensity (X := X) μ g
  have : MeasureTheory.IsFiniteMeasure μTV := by
    -- `μTV = μ.withDensity (ENNReal.ofReal ∘ |g|)` and `|g|` is integrable.
    refine MeasureTheory.isFiniteMeasure_withDensity_ofReal (μ := μ) (f := fun x => |g x|)
      (hg_int.abs.hasFiniteIntegral)
  have htv :
      (ForMathlib.SignedMeasure.ofMeasureDensity μ g).totalVariation = μTV :=
    totalVariation_ofMeasureDensity_eq (X := X) (μ := μ) (g := g) hg_meas hg_int

  let sgn : X → ℝ := fun x => if g x = 0 then 0 else g x / |g x|
  have hmul : (fun x => |g x| * sgn x) = g := by
    funext x
    by_cases hx : g x = 0
    · simp [sgn, hx]
    · have hxabs : |g x| ≠ 0 := by simpa [abs_eq_zero] using hx
      -- Use commutativity: `|g| * (g/|g|) = g`.
      calc
        |g x| * sgn x = |g x| * (g x / |g x|) := by simp [sgn, hx]
        _ = |g x| * (g x * (|g x|)⁻¹) := by simp [div_eq_mul_inv]
        _ = g x * (|g x| * (|g x|)⁻¹) := by
              simp only [mul_left_comm]
        _ = g x := by
              simp only [ne_eq, hxabs, not_false_eq_true, mul_inv_cancel₀, mul_one]

  -- `μTV.withDensityᵥ sgn = μ.withDensityᵥ g`.
  have hwith :
      (μTV.withDensityᵥ sgn : MeasureTheory.SignedMeasure X) =
        (μ.withDensityᵥ g : MeasureTheory.SignedMeasure X) := by
    have hgnorm : Measurable fun x => ‖g x‖ := by
      change Measurable (norm ∘ g)
      exact measurable_norm.comp hg_meas
    have hf : AEMeasurable (fun x => (ENNReal.ofReal |g x| : ENNReal)) μ :=
      (by
        -- `AEMeasurable` is enough for `withDensityᵥ_smul_eq_withDensityᵥ_withDensity'`.
        simpa [Real.norm_eq_abs] using (hgnorm.ennreal_ofReal).aemeasurable)
    have hflt : ∀ᵐ x ∂μ, (ENNReal.ofReal |g x| : ENNReal) < ⊤ :=
      Filter.Eventually.of_forall (fun x => by simp only [ENNReal.ofReal_lt_top])
    have hint : MeasureTheory.Integrable (fun x => (ENNReal.ofReal |g x|).toReal • sgn x) μ := by
      -- Pointwise this is `g`.
      have : (fun x => (ENNReal.ofReal |g x|).toReal • sgn x) =ᵐ[μ] g := by
        refine Filter.Eventually.of_forall (fun x => ?_)
        have hxnonneg : 0 ≤ |g x| := abs_nonneg (g x)
        have hxmul : |g x| * sgn x = g x := by
          simpa using congrArg (fun h => h x) hmul
        simp [smul_eq_mul, ENNReal.toReal_ofReal hxnonneg, hxmul]
      exact hg_int.congr this.symm
    have hwd :=
      (MeasureTheory.withDensityᵥ_smul_eq_withDensityᵥ_withDensity' (μ := μ)
        (f := fun x => (ENNReal.ofReal |g x| : ENNReal)) (g := sgn) hf hflt hint)
    have hwd' :
        (μTV.withDensityᵥ sgn : MeasureTheory.SignedMeasure X) =
          (μ.withDensityᵥ g : MeasureTheory.SignedMeasure X) := by
      simpa [μTV, totalVariationMeasure_ofMeasureDensity, smul_eq_mul, hmul] using hwd.symm
    exact hwd'

  -- Both `sgn` and `rnDeriv` are integrable w.r.t `μTV`.
  have hI_sgn : MeasureTheory.Integrable sgn μTV := by
    -- `‖sgn‖ ≤ 1` everywhere.
    have hbd : ∀ x, ‖sgn x‖ ≤ (1 : ℝ) := by
      intro x
      by_cases hx : g x = 0
      · simp [sgn, hx]
      · have hxabs : |g x| ≠ 0 := by simpa [abs_eq_zero] using hx
        have : ‖g x / |g x|‖ = 1 := by
          simp only [norm_div, Real.norm_eq_abs, abs_abs, ne_eq, hxabs, not_false_eq_true, div_self]
        simp only [hx, ↓reduceIte, this, le_refl, sgn]
    -- `sgn` is bounded, hence integrable under finite measure.
    have : MeasureTheory.IsFiniteMeasure μTV := by
      -- `μTV` is a `withDensity` of a finite measure.
      refine MeasureTheory.isFiniteMeasure_withDensity_ofReal (μ := μ) (f := fun x => |g x|)
        (hg_int.abs.hasFiniteIntegral)
    have hmeas : MeasureTheory.AEStronglyMeasurable sgn μTV := by
      have hset0 : MeasurableSet {x | g x = 0} := by
        -- `MeasurableSet (g ⁻¹' {0})`.
        simpa [Set.preimage, Set.mem_singleton_iff] using hg_meas (measurableSet_singleton (0 : ℝ))
      have : Measurable sgn := by
        refine Measurable.ite hset0 measurable_const ?_
        -- measurability of `g / |g|`.
        have habs : Measurable fun x => |g x| := by
          rw [show (fun x => |g x|) = norm ∘ g by
            funext x
            simp [Function.comp_apply, Real.norm_eq_abs]]
          exact measurable_norm.comp hg_meas
        exact hg_meas.div habs
      exact this.aestronglyMeasurable
    refine ForMathlib.MeasureTheory.integrable_of_ae_norm_le_const (μ := μTV) (g := sgn) (C := (1 : ℝ)) hmeas ?_
    exact Filter.Eventually.of_forall (fun x => hbd x)

  have hI_rn :
      MeasureTheory.Integrable ((ForMathlib.SignedMeasure.ofMeasureDensity μ g).rnDeriv μTV) μTV :=
    MeasureTheory.SignedMeasure.integrable_rnDeriv _ _

  -- `μTV.withDensityᵥ (rnDeriv ...) = s` by Radon–Nikodym, since `μTV` is the total variation.
  have hAC :
      MeasureTheory.VectorMeasure.AbsolutelyContinuous
        (ForMathlib.SignedMeasure.ofMeasureDensity μ g : MeasureTheory.SignedMeasure X)
        μTV.toENNRealVectorMeasure := by
    -- Use `s ≪ᵥ μ` iff `s.totalVariation ≪ μ` and the fact `s.totalVariation = μTV`.
    have : MeasureTheory.Measure.AbsolutelyContinuous
        (ForMathlib.SignedMeasure.ofMeasureDensity μ g).totalVariation μTV := by
      -- since `totalVariation = μTV` (by `htv`), this is reflexivity.
      simpa [htv] using
        (MeasureTheory.Measure.absolutelyContinuous_rfl :
          MeasureTheory.Measure.AbsolutelyContinuous μTV μTV)
    -- Convert to vector-measure absolute continuity.
    have hμ' :
        MeasureTheory.Measure.AbsolutelyContinuous
          (ForMathlib.SignedMeasure.ofMeasureDensity μ g).totalVariation
          μTV.toENNRealVectorMeasure.ennrealToMeasure := by
      simpa [MeasureTheory.VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] using this
    have := (MeasureTheory.SignedMeasure.absolutelyContinuous_ennreal_iff
      (s := ForMathlib.SignedMeasure.ofMeasureDensity μ g) (μ := μTV.toENNRealVectorMeasure)).2 hμ'
    simpa using this

  have hwd_rn :
      μTV.withDensityᵥ ((ForMathlib.SignedMeasure.ofMeasureDensity μ g).rnDeriv μTV) =
        (ForMathlib.SignedMeasure.ofMeasureDensity μ g : MeasureTheory.SignedMeasure X) := by
    have : MeasureTheory.SigmaFinite μTV := by infer_instance
    exact (MeasureTheory.SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq
      (s := ForMathlib.SignedMeasure.ofMeasureDensity μ g) (μ := μTV)).1 hAC

  -- Uniqueness of densities under `μTV.withDensityᵥ`.
  have hEq : ((ForMathlib.SignedMeasure.ofMeasureDensity μ g).rnDeriv μTV) =ᵐ[μTV] sgn := by
    refine (hI_rn.ae_eq_of_withDensityᵥ_eq (μ := μTV) (f := (ForMathlib.SignedMeasure.ofMeasureDensity μ g).rnDeriv μTV)
      (g := sgn) hI_sgn ?_).trans ?_
    · -- both densities give the same signed measure
      simpa [ForMathlib.SignedMeasure.ofMeasureDensity] using (hwd_rn.trans hwith.symm)
    · exact Filter.EventuallyEq.rfl
  simpa [μTV, totalVariationMeasure_ofMeasureDensity, sgn] using hEq

end Aux

/-- For a finite measure `μ` and a measurable `g` with `|g| ≤ 1` a.e., the `C₀` integration
functional of `μ.withDensityᵥ g` is the multiplier functional `f ↦ ∫ g * f dμ`. -/
theorem c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] {g : X → ℝ}
    (hg_meas : Measurable g) (hg1 : ∀ᵐ x ∂μ, |g x| ≤ (1 : ℝ)) :
    SignedMeasure.c0SignedIntegralCLM (ForMathlib.SignedMeasure.ofMeasureDensity μ g) =
      SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := g) hg_meas hg1 := by
  classical
  -- `g` is integrable since `|g| ≤ 1` a.e. and `μ` is finite.
  have hg_int : MeasureTheory.Integrable g μ := by
    exact
      ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ) (g := g) (C := (1 : ℝ))
        (hg_meas := hg_meas.aestronglyMeasurable) (hg_bound := hg1)

  -- Define the positive/negative part measures.
  let μPlus : MeasureTheory.Measure X := μ.withDensity fun x => ENNReal.ofReal (g x)
  let μMinus : MeasureTheory.Measure X := μ.withDensity fun x => ENNReal.ofReal (-g x)
  have : MeasureTheory.IsFiniteMeasure μPlus :=
    MeasureTheory.isFiniteMeasure_withDensity_ofReal (μ := μ) (f := g) hg_int.hasFiniteIntegral
  have hg_int_neg : MeasureTheory.Integrable (fun x => -g x) μ := by
    exact hg_int.neg
  have : MeasureTheory.IsFiniteMeasure μMinus :=
    MeasureTheory.isFiniteMeasure_withDensity_ofReal (μ := μ) (f := fun x => -g x)
      hg_int_neg.hasFiniteIntegral

  -- Identify the multiplier functional with the signed-integral functional of
  -- `μPlus - μMinus`, using `SignedRMK.clm_eq_c0SignedIntegralCLM_of_repr`.
  have hrepr :
      SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := g) hg_meas hg1 =
        SignedMeasure.c0SignedIntegralCLM (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
    refine
      (ForMathlib.SignedRMK.clm_eq_c0SignedIntegralCLM_of_repr
        (Λ := SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := g) hg_meas hg1)
        (μPlus := μPlus) (μMinus := μMinus) ?_)
    intro f
    have htopPlus : ∀ᵐ x ∂μ, (ENNReal.ofReal (g x) : ℝ≥0∞) < ∞ :=
      Filter.Eventually.of_forall (fun x => by simp only [ENNReal.ofReal_lt_top])
    have htopMinus : ∀ᵐ x ∂μ, (ENNReal.ofReal (-g x) : ℝ≥0∞) < ∞ :=
      Filter.Eventually.of_forall (fun x => by simp only [ENNReal.ofReal_lt_top])
    have hμPlus :
        (∫ x, f x ∂μPlus) = ∫ x, (ENNReal.ofReal (g x)).toReal * (f x) ∂μ := by
      simpa [μPlus] using
        (ForMathlib.MeasureTheory.integral_withDensity_eq_integral_toReal_mul (μ := μ)
          (f := fun x => (ENNReal.ofReal (g x) : ℝ≥0∞)) (hf := (hg_meas.ennreal_ofReal))
          (hf_lt_top := htopPlus) (g := fun x => f x))
    have hμMinus :
        (∫ x, f x ∂μMinus) = ∫ x, (ENNReal.ofReal (-g x)).toReal * (f x) ∂μ := by
      simpa [μMinus] using
        (ForMathlib.MeasureTheory.integral_withDensity_eq_integral_toReal_mul (μ := μ)
          (f := fun x => (ENNReal.ofReal (-g x) : ℝ≥0∞)) (hf := (hg_meas.neg.ennreal_ofReal))
          (hf_lt_top := htopMinus) (g := fun x => f x))
    have hpoint :
        (fun x => g x * f x) =ᵐ[μ]
          fun x => ((ENNReal.ofReal (g x)).toReal * f x) - ((ENNReal.ofReal (-g x)).toReal * f x) := by
      refine Filter.Eventually.of_forall (fun x => ?_)
      have hsub : (ENNReal.ofReal (g x)).toReal - (ENNReal.ofReal (-g x)).toReal = g x :=
        sub_toReal_ofReal_neg (r := g x)
      calc
        g x * f x
            = ((ENNReal.ofReal (g x)).toReal - (ENNReal.ofReal (-g x)).toReal) * f x := by
              simp only [hsub]
        _ = ((ENNReal.ofReal (g x)).toReal * f x) - ((ENNReal.ofReal (-g x)).toReal * f x) := by
              simp only [sub_mul]
    -- integrability for `integral_sub`
    have hIntPlus : MeasureTheory.Integrable (fun x => (ENNReal.ofReal (g x)).toReal * f x) μ := by
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => (ENNReal.ofReal (g x)).toReal * f x) μ := by
        have : Measurable (fun x => (ENNReal.ofReal (g x)).toReal * f x) := by fun_prop
        exact this.aestronglyMeasurable
      refine ForMathlib.MeasureTheory.integrable_of_ae_norm_le_const (μ := μ) (g := fun x =>
        (ENNReal.ofReal (g x)).toReal * f x) (C := ‖f‖) hmeas ?_
      have hfbd : ∀ x, ‖f x‖ ≤ ‖f‖ := by
        intro x
        have hx := (BoundedContinuousFunction.norm_coe_le_norm (f := f.toBCF) x)
        simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hx
      filter_upwards [hg1] with x hxg
      have hx0 : 0 ≤ (ENNReal.ofReal (g x)).toReal := by simp
      have hx1 : (ENNReal.ofReal (g x)).toReal ≤ 1 := by
        have hle_abs : (ENNReal.ofReal (g x)).toReal ≤ |g x| := by
          by_cases h0 : 0 ≤ g x
          · -- `ofReal` does nothing in the nonnegative case.
            have : (ENNReal.ofReal (g x)).toReal = g x := by
              simp only [h0, ENNReal.toReal_ofReal]
            -- `g x ≤ |g x|`.
            simpa [this] using (le_abs_self (g x))
          · -- `ofReal` truncates to `0` in the negative case.
            have h0' : g x ≤ 0 := le_of_not_ge h0
            have : (ENNReal.ofReal (g x)).toReal = 0 := by
              have hmax : max (g x) 0 = 0 := max_eq_right h0'
              simpa [ENNReal.toReal_ofReal, hmax]
            -- `0 ≤ |g x|`.
            rw [this]
            exact abs_nonneg (g x)
        exact le_trans hle_abs hxg
      have : ‖(ENNReal.ofReal (g x)).toReal * f x‖ ≤ ‖f x‖ := by
        have hle : |(ENNReal.ofReal (g x)).toReal| ≤ (1 : ℝ) := by
          simpa [abs_of_nonneg hx0] using hx1
        have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ‖f x‖)
        simpa [Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using this
      exact le_trans this (hfbd x)
    have hIntMinus : MeasureTheory.Integrable (fun x => (ENNReal.ofReal (-g x)).toReal * f x) μ := by
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => (ENNReal.ofReal (-g x)).toReal * f x) μ := by
        have : Measurable (fun x => (ENNReal.ofReal (-g x)).toReal * f x) := by fun_prop
        exact this.aestronglyMeasurable
      refine ForMathlib.MeasureTheory.integrable_of_ae_norm_le_const (μ := μ) (g := fun x =>
        (ENNReal.ofReal (-g x)).toReal * f x) (C := ‖f‖) hmeas ?_
      have hfbd : ∀ x, ‖f x‖ ≤ ‖f‖ := by
        intro x
        have hx := (BoundedContinuousFunction.norm_coe_le_norm (f := f.toBCF) x)
        simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hx
      filter_upwards [hg1] with x hxg
      have hx0 : 0 ≤ (ENNReal.ofReal (-g x)).toReal := by simp
      have hx1 : (ENNReal.ofReal (-g x)).toReal ≤ 1 := by
        have hle_abs : (ENNReal.ofReal (-g x)).toReal ≤ |g x| := by
          by_cases h0 : 0 ≤ -g x
          · have hto : (ENNReal.ofReal (-g x)).toReal = -g x := by
              simp only [h0, ENNReal.toReal_ofReal]
            -- `-g x ≤ |g x|`.
            have hle : -g x ≤ |g x| := by
              simpa [abs_neg] using (le_abs_self (-g x))
            simpa [hto] using hle
          · have h0' : -g x ≤ 0 := le_of_not_ge h0
            have hto : (ENNReal.ofReal (-g x)).toReal = 0 := by
              have hmax : max (-g x) 0 = 0 := max_eq_right h0'
              simpa [ENNReal.toReal_ofReal, hmax]
            rw [hto]
            exact abs_nonneg (g x)
        exact le_trans hle_abs hxg
      have : ‖(ENNReal.ofReal (-g x)).toReal * f x‖ ≤ ‖f x‖ := by
        have hle : |(ENNReal.ofReal (-g x)).toReal| ≤ (1 : ℝ) := by
          simpa [abs_of_nonneg hx0] using hx1
        have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ‖f x‖)
        simpa [Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using this
      exact le_trans this (hfbd x)
    calc
      (SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := g) hg_meas hg1) f = ∫ x, g x * f x ∂μ := by
        simp [SignedMeasure.c0IntegralCLM_mul]
      _ = ∫ x, ((ENNReal.ofReal (g x)).toReal * f x) - ((ENNReal.ofReal (-g x)).toReal * f x) ∂μ := by
        simpa using (MeasureTheory.integral_congr_ae hpoint)
      _ =
          (∫ x, (ENNReal.ofReal (g x)).toReal * f x ∂μ) -
            (∫ x, (ENNReal.ofReal (-g x)).toReal * f x ∂μ) := by
        simpa [sub_eq_add_neg] using
          (MeasureTheory.integral_sub (μ := μ)
            (f := fun x => (ENNReal.ofReal (g x)).toReal * f x)
            (g := fun x => (ENNReal.ofReal (-g x)).toReal * f x) hIntPlus hIntMinus)
      _ = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) := by
        simp [hμPlus, hμMinus]

  -- Identify the signed measure `μPlus - μMinus` with `μ.withDensityᵥ g`.
  have hsSM :
      (μPlus.toSignedMeasure - μMinus.toSignedMeasure : MeasureTheory.SignedMeasure X) =
        ForMathlib.SignedMeasure.ofMeasureDensity μ g := by
    simpa [μPlus, μMinus, ForMathlib.SignedMeasure.ofMeasureDensity] using
      (MeasureTheory.withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part (μ := μ) (f := g) hg_int).symm

  have hrepr' :
      SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := g) hg_meas hg1 =
        SignedMeasure.c0SignedIntegralCLM (ForMathlib.SignedMeasure.ofMeasureDensity μ g) := by
    simpa [hsSM] using hrepr
  simpa using hrepr'.symm

/-- The a.e.-strongly-measurable version of
`c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul`: the multiplier functional is taken
with the measurable representative `hg_meas.mk g` of `g`. -/
theorem c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul_of_aestronglyMeasurable
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] {g : X → ℝ}
    (hg_meas : MeasureTheory.AEStronglyMeasurable g μ) (hg1 : ∀ᵐ x ∂μ, |g x| ≤ (1 : ℝ)) :
    SignedMeasure.c0SignedIntegralCLM (ForMathlib.SignedMeasure.ofMeasureDensity μ g) =
      SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := hg_meas.mk g) hg_meas.measurable_mk
        (by
          -- Transfer the a.e. bound to the measurable representative.
          filter_upwards [hg1, hg_meas.ae_eq_mk] with x hx1 hxEq
          simpa [hxEq] using hx1) := by
  -- Replace `g` by the measurable representative `hg_meas.mk g`.
  have hwd :
      ForMathlib.SignedMeasure.ofMeasureDensity μ g =
        ForMathlib.SignedMeasure.ofMeasureDensity μ (hg_meas.mk g) := by
    -- `withDensityᵥ` is invariant under a.e.-equality of the density.
    simpa [ForMathlib.SignedMeasure.ofMeasureDensity] using
      (MeasureTheory.WithDensityᵥEq.congr_ae (μ := μ) hg_meas.ae_eq_mk)
  -- Apply the measurable case.
  simpa [hwd] using
    (c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul (X := X) (μ := μ) (g := hg_meas.mk g)
      hg_meas.measurable_mk
      (by
        filter_upwards [hg1, hg_meas.ae_eq_mk] with x hx1 hxEq
        simpa [hxEq] using hx1))

end SignedMeasure

end

end ForMathlib
