import ForMathlib.MeasureTheory.SignedMeasure.Bounds
import ForMathlib.MeasureTheory.SignedMeasure.WithDensity
import ForMathlib.MeasureTheory.SignedRMK.Basic
import ForMathlib.MeasureTheory.SignedMeasure.C0Norm
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The `C₀` integration functional via the Radon–Nikodym derivative

A `C₀` function `f` can be integrated against a signed measure `s` using the Radon–Nikodym
derivative of `s` with respect to its total variation:

`∫ f ds = ∫ (s.rnDeriv s.totalVariation) * f d(s.totalVariation)`.

This is the polar decomposition of `s`; it does not refer to the Jordan parts of `s` or their
regularity.

## Main definitions and results

* `c0IntegralCLM_mul`: for a finite measure `μ` and measurable `g` with `|g| ≤ 1` a.e., the
  functional `f ↦ ∫ g * f dμ` on `C₀(X, ℝ)`, of operator norm at most `μ.real univ`.
* `c0SignedIntegralCLM_rnDeriv`: the functional `f ↦ ∫ f ds` above, as a continuous linear map.
* `c0SignedIntegralCLM_rnDeriv_eq_c0SignedIntegralCLM`: it agrees with the functional
  `SignedMeasure.c0SignedIntegralCLM` defined via the Jordan decomposition.
-/

namespace ForMathlib

open scoped ZeroAtInfty

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

open scoped CompactlySupported

/-!
## The integral against a signed measure via the Radon–Nikodym derivative
-/

/-- The integral `∫ (s.rnDeriv s.totalVariation) * f d(s.totalVariation)` of `f ∈ C₀(X,ℝ)`
against the signed measure `s`. -/
noncomputable def c0SignedIntegral_rnDeriv (s : MeasureTheory.SignedMeasure X) (f : C₀(X, ℝ)) : ℝ :=
  ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation

omit [BorelSpace X] in
@[simp] lemma c0SignedIntegral_rnDeriv_apply (s : MeasureTheory.SignedMeasure X) (f : C₀(X, ℝ)) :
    c0SignedIntegral_rnDeriv (X := X) s f =
      ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation := rfl

/-!
## The `C₀` integral functional of a bounded measurable multiplier

If `μ` is a finite measure and `g` is measurable with `|g| ≤ 1` `μ`-a.e., then `f ↦ ∫ g * f dμ`
is a bounded linear functional on `C₀` with operator norm at most `μ.real univ`. Applied to the
Radon–Nikodym derivative of a signed measure with respect to its total variation, this gives
`c0SignedIntegralCLM_rnDeriv`.
-/

section Multiplier

variable {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ] {g : X → ℝ}

private lemma integrable_mul_c0 (hg : Measurable g) (hg1 : ∀ᵐ x ∂μ, |g x| ≤ 1) (f : C₀(X, ℝ)) :
    MeasureTheory.Integrable (fun x => g x * f x) μ := by
  -- Dominate by `|f|`, which is integrable w.r.t. a finite measure.
  have hf : MeasureTheory.Integrable (fun x => f x) μ := by
    change MeasureTheory.Integrable (⇑f.toBCF) μ
    exact BoundedContinuousFunction.integrable (μ := μ) f.toBCF
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => g x * f x) μ := by
    have : Measurable (fun x => g x * f x) := hg.mul f.continuous.measurable
    exact this.aestronglyMeasurable
  refine MeasureTheory.Integrable.mono' (by simpa using hf.norm) hmeas ?_
  filter_upwards [hg1] with x hx
  have : ‖g x * f x‖ ≤ ‖f x‖ := by
    -- `‖g*f‖ = |g|*‖f‖ ≤ ‖f‖`
    have := mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ ‖f x‖)
    simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using this
  exact this

/-- The bounded linear functional `f ↦ ∫ g * f dμ` on `C₀(X,ℝ)` when `|g| ≤ 1` `μ`-a.e. -/
noncomputable def c0IntegralCLM_mul (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (hg : Measurable g) (hg1 : ∀ᵐ x ∂μ, |g x| ≤ 1) : C₀(X, ℝ) →L[ℝ] ℝ :=
  (LinearMap.mkContinuous
      { toFun := fun f => ∫ x, g x * f x ∂μ
        map_add' := by
          intro f₁ f₂
          have h1 := integrable_mul_c0 (μ := μ) (g := g) hg hg1 f₁
          have h2 := integrable_mul_c0 (μ := μ) (g := g) hg hg1 f₂
          -- expand and use `integral_add`
          calc
            ∫ x, g x * (f₁ x + f₂ x) ∂μ = ∫ x, (g x * f₁ x) + (g x * f₂ x) ∂μ := by
              simp only [mul_add]
            _ = (∫ x, g x * f₁ x ∂μ) + (∫ x, g x * f₂ x ∂μ) := by
              simpa using
                (MeasureTheory.integral_add (μ := μ) (f := fun x => g x * f₁ x)
                  (g := fun x => g x * f₂ x) h1 h2)
        map_smul' := by
          intro c f
          have hf := integrable_mul_c0 (μ := μ) (g := g) hg hg1 f
          -- use `integral_smul` and rearrange
          calc
            ∫ x, g x * (c • f x) ∂μ = ∫ x, c • (g x * f x) ∂μ := by
              simp only [smul_eq_mul, mul_left_comm]
            _ = c • ∫ x, g x * f x ∂μ := by
              simpa using
                (MeasureTheory.integral_smul c (fun x => g x * f x) :
                  (∫ x, c • (g x * f x) ∂μ) = _)
            _ = (RingHom.id ℝ) c • ∫ x, g x * f x ∂μ := by
              simp }
      (μ.real Set.univ)
      (by
        intro f
        -- `‖∫ g*f dμ‖ ≤ ∫ ‖g*f‖ dμ ≤ ∫ ‖f‖ dμ ≤ μ.real univ * ‖f‖`
        have hfint := integrable_mul_c0 (μ := μ) (g := g) hg hg1 f
        have hnorm_le : ‖∫ x, g x * f x ∂μ‖ ≤ ∫ x, ‖g x * f x‖ ∂μ := by
          simpa using
            (MeasureTheory.norm_integral_le_integral_norm (f := fun x => g x * f x) (μ := μ))
        have hmul_le : (∫ x, ‖g x * f x‖ ∂μ) ≤ ∫ x, ‖f x‖ ∂μ := by
          have h0 : 0 ≤ᵐ[μ] fun x => ‖g x * f x‖ := by
            exact Filter.Eventually.of_forall (fun x => by positivity)
          have hif : MeasureTheory.Integrable (fun x => ‖f x‖) μ := by
            have hf' : MeasureTheory.Integrable (fun x => f x) μ := by
              change MeasureTheory.Integrable (⇑f.toBCF) μ
              exact BoundedContinuousFunction.integrable (μ := μ) f.toBCF
            simpa using hf'.norm
          have hle : (fun x => ‖g x * f x‖) ≤ᵐ[μ] fun x => ‖f x‖ := by
            filter_upwards [hg1] with x hx
            have := mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ ‖f x‖)
            simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using this
          exact MeasureTheory.integral_mono_of_nonneg (μ := μ) h0 hif hle
        have hbf : (∫ x, ‖f x‖ ∂μ) ≤ μ.real Set.univ * ‖f‖ := by
          -- `‖f x‖ ≤ ‖f‖` pointwise, compare to constant.
          have hconst :
              (∫ x, ‖f‖ ∂μ) = μ.real Set.univ * ‖f‖ := by
            simp only [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
          have hle : (∫ x, ‖f x‖ ∂μ) ≤ ∫ x, (‖f‖ : ℝ) ∂μ := by
            have h0 : 0 ≤ᵐ[μ] fun x => ‖f x‖ := by
              exact Filter.Eventually.of_forall (fun x => by positivity)
            have hif : MeasureTheory.Integrable (fun x => ‖f x‖) μ := by
              have hf' : MeasureTheory.Integrable (fun x => f x) μ := by
                change MeasureTheory.Integrable (⇑f.toBCF) μ
                exact BoundedContinuousFunction.integrable (μ := μ) f.toBCF
              simpa using hf'.norm
            have hic : MeasureTheory.Integrable (fun _ : X => (‖f‖ : ℝ)) μ := by
              simp only [enorm_norm, ne_eq, enorm_ne_top, not_false_eq_true, MeasureTheory.integrable_const_enorm]
            have hle' : (fun x => ‖f x‖) ≤ᵐ[μ] fun _ : X => (‖f‖ : ℝ) := by
              exact Filter.Eventually.of_forall (fun x => by
                -- use the bounded-continuous-function bound to avoid requiring `CompactSpace X`
                have hx := (BoundedContinuousFunction.norm_coe_le_norm (f := f.toBCF) x)
                simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hx)
            exact MeasureTheory.integral_mono_of_nonneg (μ := μ) h0 hic hle'
          exact le_trans hle (by simp only [hconst, mul_comm, le_refl])
        have : ‖∫ x, g x * f x ∂μ‖ ≤ μ.real Set.univ * ‖f‖ :=
          le_trans hnorm_le (le_trans hmul_le hbf)
        simpa [mul_assoc, mul_comm, mul_left_comm] using this))

end Multiplier


/-!
## The `C₀` signed integral functional via the Radon–Nikodym derivative

The integral `∫ (s.rnDeriv s.totalVariation) * f d(s.totalVariation)` as a continuous linear map
on `C₀`, and its identification with `ForMathlib.SignedMeasure.c0SignedIntegralCLM`, which is
defined from the Jordan decomposition.
-/

/-- The bounded linear functional `f ↦ ∫ (s.rnDeriv s.totalVariation) * f d(s.totalVariation)`
on `C₀(X,ℝ)`, for a signed measure `s`. -/
noncomputable def c0SignedIntegralCLM_rnDeriv (s : MeasureTheory.SignedMeasure X) :
    C₀(X, ℝ) →L[ℝ] ℝ := by
  classical
  let μ : MeasureTheory.Measure X := s.totalVariation
  have : MeasureTheory.IsFiniteMeasure μ := by
    dsimp [μ, MeasureTheory.SignedMeasure.totalVariation]
    infer_instance
  refine c0IntegralCLM_mul (X := X) (μ := μ) (g := fun x => s.rnDeriv μ x)
    (hg := ?_) (hg1 := ?_)
  · simpa [μ] using (MeasureTheory.SignedMeasure.measurable_rnDeriv s μ)
  · simpa [μ] using (ae_abs_rnDeriv_totalVariation_le_one (s := s))

@[simp] lemma c0SignedIntegralCLM_rnDeriv_apply (s : MeasureTheory.SignedMeasure X) (f : C₀(X, ℝ)) :
    c0SignedIntegralCLM_rnDeriv (X := X) s f =
      ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation := by
  classical
  simp [c0SignedIntegralCLM_rnDeriv, SignedMeasure.c0IntegralCLM_mul]

omit [BorelSpace X] in
private lemma integral_eq_integral_toReal_rnDeriv_mul_of_ac
    {μ ν : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (hμν : MeasureTheory.Measure.AbsolutelyContinuous μ ν) (f : C₀(X, ℝ)) :
    (∫ x, f x ∂μ) = ∫ x, (μ.rnDeriv ν x).toReal * (f x) ∂ν := by
  have hw : ν.withDensity (μ.rnDeriv ν) = μ := by
    simpa using (MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν hμν)
  have h0 : ∀ᵐ x ∂ν, μ.rnDeriv ν x < ⊤ := MeasureTheory.Measure.rnDeriv_lt_top μ ν
  simpa [hw, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    (integral_withDensity_eq_integral_toReal_smul (μ := ν)
      (f_meas := MeasureTheory.Measure.measurable_rnDeriv μ ν) h0 (g := fun x => f x))

private lemma integrable_toReal_rnDeriv_mul_c0
    {μ ν : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsFiniteMeasure ν] (f : C₀(X, ℝ)) :
    MeasureTheory.Integrable (fun x => (μ.rnDeriv ν x).toReal * f x) ν := by
  have hInt : MeasureTheory.Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := by
    exact
      MeasureTheory.integrable_toReal_of_lintegral_ne_top
        (MeasureTheory.Measure.measurable_rnDeriv μ ν).aemeasurable
        (MeasureTheory.Measure.lintegral_rnDeriv_lt_top μ ν).ne
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => f x) ν := by
    exact f.continuous.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂ν, ‖f x‖ ≤ ‖f‖ := by
    exact Filter.Eventually.of_forall (fun x =>
      by
        have hx := (BoundedContinuousFunction.norm_coe_le_norm (f := f.toBCF) x)
        simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hx)
  simpa [mul_comm, mul_left_comm, mul_assoc] using (hInt.mul_bdd (c := ‖f‖) hmeas hbound)

/-- The Radon–Nikodym form of the `C₀` integral functional of a signed measure agrees with the
Jordan form `SignedMeasure.c0SignedIntegralCLM`, i.e. `f ↦ ∫ f d(s⁺) - ∫ f d(s⁻)`. -/
theorem c0SignedIntegralCLM_rnDeriv_eq_c0SignedIntegralCLM
  [T2Space X] [LocallyCompactSpace X]
    (s : MeasureTheory.SignedMeasure X) :
    c0SignedIntegralCLM_rnDeriv (X := X) s = SignedMeasure.c0SignedIntegralCLM (X := X) s := by
  classical
  ext f
  set μp : MeasureTheory.Measure X := s.toJordanDecomposition.posPart with hμp
  set μm : MeasureTheory.Measure X := s.toJordanDecomposition.negPart with hμm
  let μ : MeasureTheory.Measure X := s.totalVariation
  have : MeasureTheory.IsFiniteMeasure μ := by
    dsimp [μ, MeasureTheory.SignedMeasure.totalVariation]
    infer_instance

  have hμp_ac : MeasureTheory.Measure.AbsolutelyContinuous μp μ := by
    refine MeasureTheory.Measure.absolutelyContinuous_of_le ?_
    intro t
    simp only [hμp, MeasureTheory.SignedMeasure.totalVariation, MeasureTheory.Measure.add_apply, self_le_add_right, μ]
  have hμm_ac : MeasureTheory.Measure.AbsolutelyContinuous μm μ := by
    refine MeasureTheory.Measure.absolutelyContinuous_of_le ?_
    intro t
    simp only [hμm, MeasureTheory.SignedMeasure.totalVariation, MeasureTheory.Measure.add_apply, self_le_add_left, μ]

  have hreprμp :
      (∫ x, f x ∂μp) = ∫ x, (μp.rnDeriv μ x).toReal * (f x) ∂μ := by
    exact integral_eq_integral_toReal_rnDeriv_mul_of_ac (X := X) hμp_ac f
  have hreprμm :
      (∫ x, f x ∂μm) = ∫ x, (μm.rnDeriv μ x).toReal * (f x) ∂μ := by
    exact integral_eq_integral_toReal_rnDeriv_mul_of_ac (X := X) hμm_ac f

  have hIntμp : MeasureTheory.Integrable (fun x => (μp.rnDeriv μ x).toReal * f x) μ := by
    exact integrable_toReal_rnDeriv_mul_c0 (X := X) (μ := μp) (ν := μ) f
  have hIntμm : MeasureTheory.Integrable (fun x => (μm.rnDeriv μ x).toReal * f x) μ := by
    exact integrable_toReal_rnDeriv_mul_c0 (X := X) (μ := μm) (ν := μ) f

  calc
    c0SignedIntegralCLM_rnDeriv (X := X) s f
        = ∫ x, (s.rnDeriv μ x) * (f x) ∂μ := by
            simp [μ]
    _ = ∫ x, ((μp.rnDeriv μ x).toReal - (μm.rnDeriv μ x).toReal) * (f x) ∂μ := by
          simp [MeasureTheory.SignedMeasure.rnDeriv_def, μ, hμp, hμm]
    _ = (∫ x, (μp.rnDeriv μ x).toReal * (f x) ∂μ) -
          (∫ x, (μm.rnDeriv μ x).toReal * (f x) ∂μ) := by
          simpa [sub_mul] using
            (MeasureTheory.integral_sub (μ := μ)
              (f := fun x => (μp.rnDeriv μ x).toReal * f x)
              (g := fun x => (μm.rnDeriv μ x).toReal * f x) hIntμp hIntμm)
    _ = (∫ x, f x ∂μp) - (∫ x, f x ∂μm) := by
          simp [hreprμp, hreprμm]
    _ = SignedMeasure.c0SignedIntegralCLM (X := X) s f := by
          simp [SignedMeasure.c0SignedIntegralCLM_apply, hμp, hμm]

end SignedMeasure

end

end ForMathlib
