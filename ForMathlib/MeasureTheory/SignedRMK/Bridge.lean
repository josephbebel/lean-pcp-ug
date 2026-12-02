import ForMathlib.MeasureTheory.SignedMeasure.C0Norm
import ForMathlib.MeasureTheory.SignedMeasure.Jordan
import ForMathlib.MeasureTheory.SignedMeasure.RnDerivCLM
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# From the difference-of-measures form to the canonical signed-integral functional

The signed Riesz–Markov–Kakutani theorem (`ForMathlib.SignedRMK.exists_measure_sub_measure_of_clm`)
writes a bounded linear functional `Λ : C₀(X,ℝ) →L[ℝ] ℝ` in an explicit "difference of measures"
form:

`Λ f = ∫ f dμPlus - ∫ f dμMinus`.

Arguments about functions of bounded variation (BV) on Gaussian space instead work with the
canonical signed measure `s := μPlus.toSignedMeasure - μMinus.toSignedMeasure`, the dominating
measure `μ := s.totalVariation`, and the Radon–Nikodym derivative `g := s.rnDeriv μ` (with
`|g| ≤ 1` a.e.).

`clm_eq_c0SignedIntegralCLM_of_repr` identifies `Λ` with the canonical `C₀` signed-integral
functional `SignedMeasure.c0SignedIntegralCLM s`. Its proof first writes the difference
as a Radon–Nikodym integral against `μPlus + μMinus`, then changes the reference measure to
`s.totalVariation`. When `μPlus` and `μMinus` are mutually singular the identification is
`clm_eq_c0SignedIntegralCLM_of_repr_of_mutuallySingular`.
-/

namespace ForMathlib

open _root_.MeasureTheory
open scoped ZeroAtInfty

noncomputable section

namespace SignedRMK

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

namespace BridgeLemmas
open _root_.MeasureTheory

variable (μPlus μMinus : MeasureTheory.Measure X)
  [MeasureTheory.IsFiniteMeasure μPlus] [MeasureTheory.IsFiniteMeasure μMinus]

omit [TopologicalSpace X] [BorelSpace X] [MeasureTheory.IsFiniteMeasure μPlus] [MeasureTheory.IsFiniteMeasure μMinus] in
lemma absCont_left_add :
    MeasureTheory.Measure.AbsolutelyContinuous μPlus (μPlus + μMinus) := by
  refine MeasureTheory.Measure.absolutelyContinuous_of_le ?_
  intro s
  simp

omit [TopologicalSpace X] [BorelSpace X] [MeasureTheory.IsFiniteMeasure μPlus] [MeasureTheory.IsFiniteMeasure μMinus] in
lemma absCont_right_add :
    MeasureTheory.Measure.AbsolutelyContinuous μMinus (μPlus + μMinus) := by
  refine MeasureTheory.Measure.absolutelyContinuous_of_le ?_
  intro s
  simp

omit [BorelSpace X] in
lemma integral_eq_integral_toReal_rnDeriv_mul_of_ac
    {μ ν : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (hμν : MeasureTheory.Measure.AbsolutelyContinuous μ ν) (f : C₀(X, ℝ)) :
    (∫ x, f x ∂μ) = ∫ x, (μ.rnDeriv ν x).toReal * (f x) ∂ν := by
  have hw : ν.withDensity (μ.rnDeriv ν) = μ := by
    simpa using (MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν hμν)
  have h0 : ∀ᵐ x ∂ν, μ.rnDeriv ν x < ⊤ := MeasureTheory.Measure.rnDeriv_lt_top μ ν
  simpa [hw, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    (integral_withDensity_eq_integral_toReal_smul (μ := ν)
      (f_meas := MeasureTheory.Measure.measurable_rnDeriv μ ν) h0 (g := fun x => f x))

lemma integrable_toReal_rnDeriv_mul_c0
    {μ ν : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (f : C₀(X, ℝ)) :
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

lemma integral_sub_eq_integral_sub_toReal_rnDeriv_mul_add
    (f : C₀(X, ℝ)) :
    (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) =
      ∫ x,
        (((μPlus.rnDeriv (μPlus + μMinus) x).toReal -
            (μMinus.rnDeriv (μPlus + μMinus) x).toReal) * f x) ∂(μPlus + μMinus) := by
  have hreprμp :
      (∫ x, f x ∂μPlus) =
        ∫ x, (μPlus.rnDeriv (μPlus + μMinus) x).toReal * f x ∂(μPlus + μMinus) := by
    exact integral_eq_integral_toReal_rnDeriv_mul_of_ac (X := X)
      (μ := μPlus) (ν := μPlus + μMinus) (hμν := absCont_left_add (μPlus := μPlus) (μMinus := μMinus)) f
  have hreprμm :
      (∫ x, f x ∂μMinus) =
        ∫ x, (μMinus.rnDeriv (μPlus + μMinus) x).toReal * f x ∂(μPlus + μMinus) := by
    exact integral_eq_integral_toReal_rnDeriv_mul_of_ac (X := X)
      (μ := μMinus) (ν := μPlus + μMinus) (hμν := absCont_right_add (μPlus := μPlus) (μMinus := μMinus)) f
  have hIntPlus :
      MeasureTheory.Integrable
        (fun x => (μPlus.rnDeriv (μPlus + μMinus) x).toReal * f x) (μPlus + μMinus) := by
    exact integrable_toReal_rnDeriv_mul_c0 (X := X) (μ := μPlus) (ν := μPlus + μMinus) f
  have hIntMinus :
      MeasureTheory.Integrable
        (fun x => (μMinus.rnDeriv (μPlus + μMinus) x).toReal * f x) (μPlus + μMinus) := by
    exact integrable_toReal_rnDeriv_mul_c0 (X := X) (μ := μMinus) (ν := μPlus + μMinus) f
  calc
    (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)
        = (∫ x, (μPlus.rnDeriv (μPlus + μMinus) x).toReal * f x ∂(μPlus + μMinus)) -
            (∫ x, (μMinus.rnDeriv (μPlus + μMinus) x).toReal * f x ∂(μPlus + μMinus)) := by
            simp [hreprμp, hreprμm]
    _ = ∫ x,
          ((μPlus.rnDeriv (μPlus + μMinus) x).toReal * f x -
            (μMinus.rnDeriv (μPlus + μMinus) x).toReal * f x) ∂(μPlus + μMinus) := by
          simpa using
            (Eq.symm (MeasureTheory.integral_sub (μ := μPlus + μMinus)
              (f := fun x => (μPlus.rnDeriv (μPlus + μMinus) x).toReal * f x)
              (g := fun x => (μMinus.rnDeriv (μPlus + μMinus) x).toReal * f x) hIntPlus hIntMinus))
    _ = ∫ x,
          (((μPlus.rnDeriv (μPlus + μMinus) x).toReal -
            (μMinus.rnDeriv (μPlus + μMinus) x).toReal) * f x) ∂(μPlus + μMinus) := by
          congr 1
          funext x
          ring

omit [TopologicalSpace X] [BorelSpace X] in
lemma toSignedMeasure_eq_withDensityᵥ_toReal_rnDeriv_left :
    (μPlus.toSignedMeasure : MeasureTheory.SignedMeasure X) =
      (μPlus + μMinus).withDensityᵥ (fun x => ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal) := by
  have hμ : MeasureTheory.Measure.AbsolutelyContinuous μPlus (μPlus + μMinus) :=
    absCont_left_add (μPlus := μPlus) (μMinus := μMinus)
  have hto : (∫⁻ x, μPlus.rnDeriv (μPlus + μMinus) x ∂(μPlus + μMinus)) ≠ ⊤ :=
    (MeasureTheory.Measure.lintegral_rnDeriv_lt_top μPlus (μPlus + μMinus)).ne
  have hw : (μPlus + μMinus).withDensity (μPlus.rnDeriv (μPlus + μMinus)) = μPlus := by
    simpa using (MeasureTheory.Measure.withDensity_rnDeriv_eq μPlus (μPlus + μMinus) hμ)
  have hWD :
      (μPlus + μMinus).withDensityᵥ (fun x => (μPlus.rnDeriv (μPlus + μMinus) x).toReal) =
        ((μPlus + μMinus).withDensity (μPlus.rnDeriv (μPlus + μMinus))).toSignedMeasure := by
    simpa using
      (MeasureTheory.withDensityᵥ_toReal (μ := (μPlus + μMinus))
        (f := μPlus.rnDeriv (μPlus + μMinus))
        (hfm := (MeasureTheory.Measure.measurable_rnDeriv μPlus (μPlus + μMinus)).aemeasurable) hto)
  have hts :
      ((μPlus + μMinus).withDensity (μPlus.rnDeriv (μPlus + μMinus))).toSignedMeasure =
        (μPlus.toSignedMeasure : MeasureTheory.SignedMeasure X) := by
    simp only [hw]
  simp only [hWD, hts]

omit [TopologicalSpace X] [BorelSpace X] in
lemma toSignedMeasure_eq_withDensityᵥ_toReal_rnDeriv_right :
    (μMinus.toSignedMeasure : MeasureTheory.SignedMeasure X) =
      (μPlus + μMinus).withDensityᵥ (fun x => ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) := by
  have hμ : MeasureTheory.Measure.AbsolutelyContinuous μMinus (μPlus + μMinus) :=
    absCont_right_add (μPlus := μPlus) (μMinus := μMinus)
  have hto : (∫⁻ x, μMinus.rnDeriv (μPlus + μMinus) x ∂(μPlus + μMinus)) ≠ ⊤ :=
    (MeasureTheory.Measure.lintegral_rnDeriv_lt_top μMinus (μPlus + μMinus)).ne
  have hw : (μPlus + μMinus).withDensity (μMinus.rnDeriv (μPlus + μMinus)) = μMinus := by
    simpa using (MeasureTheory.Measure.withDensity_rnDeriv_eq μMinus (μPlus + μMinus) hμ)
  have hWD :
      (μPlus + μMinus).withDensityᵥ (fun x => (μMinus.rnDeriv (μPlus + μMinus) x).toReal) =
        ((μPlus + μMinus).withDensity (μMinus.rnDeriv (μPlus + μMinus))).toSignedMeasure := by
    simpa using
      (MeasureTheory.withDensityᵥ_toReal (μ := (μPlus + μMinus))
        (f := μMinus.rnDeriv (μPlus + μMinus))
        (hfm := (MeasureTheory.Measure.measurable_rnDeriv μMinus (μPlus + μMinus)).aemeasurable) hto)
  have hts :
      ((μPlus + μMinus).withDensity (μMinus.rnDeriv (μPlus + μMinus))).toSignedMeasure =
        (μMinus.toSignedMeasure : MeasureTheory.SignedMeasure X) := by
    simp only [hw]
  simp only [hWD, hts]

omit [TopologicalSpace X] [BorelSpace X] in
lemma sub_toSignedMeasure_eq_withDensityᵥ_sub_rnDeriv_toReal :
    (μPlus.toSignedMeasure - μMinus.toSignedMeasure : MeasureTheory.SignedMeasure X) =
      (μPlus + μMinus).withDensityᵥ (fun x =>
        ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
          ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) := by
  have hL := toSignedMeasure_eq_withDensityᵥ_toReal_rnDeriv_left
    (μPlus := μPlus) (μMinus := μMinus)
  have hR := toSignedMeasure_eq_withDensityᵥ_toReal_rnDeriv_right
    (μPlus := μPlus) (μMinus := μMinus)
  have hIntL :
      MeasureTheory.Integrable (fun x => ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal) (μPlus + μMinus) := by
    exact
      MeasureTheory.integrable_toReal_of_lintegral_ne_top
        (MeasureTheory.Measure.measurable_rnDeriv μPlus (μPlus + μMinus)).aemeasurable
        (MeasureTheory.Measure.lintegral_rnDeriv_lt_top μPlus (μPlus + μMinus)).ne
  have hIntR :
      MeasureTheory.Integrable (fun x => ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) (μPlus + μMinus) := by
    exact
      MeasureTheory.integrable_toReal_of_lintegral_ne_top
        (MeasureTheory.Measure.measurable_rnDeriv μMinus (μPlus + μMinus)).aemeasurable
        (MeasureTheory.Measure.lintegral_rnDeriv_lt_top μMinus (μPlus + μMinus)).ne
  calc
    (μPlus.toSignedMeasure - μMinus.toSignedMeasure : MeasureTheory.SignedMeasure X)
        = (μPlus + μMinus).withDensityᵥ (fun x => ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal) -
            (μPlus + μMinus).withDensityᵥ (fun x => ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) := by
          simp only [hL, hR]
    _ = (μPlus + μMinus).withDensityᵥ (fun x =>
          ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
            ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) := by
          symm
          change
            (μPlus + μMinus).withDensityᵥ
                ((fun x => ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal) -
                  fun x => ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) =
              (μPlus + μMinus).withDensityᵥ
                  (fun x => ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal) -
                (μPlus + μMinus).withDensityᵥ
                  (fun x => ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal)
          exact MeasureTheory.withDensityᵥ_sub (μ := (μPlus + μMinus)) hIntL hIntR

omit [TopologicalSpace X] [BorelSpace X] in
/-- The Radon–Nikodym derivative of `μPlus.toSignedMeasure - μMinus.toSignedMeasure` with respect
to `μPlus + μMinus` is a.e. the difference of the real-valued derivatives of `μPlus` and
`μMinus`. -/
lemma rnDeriv_sub_toSignedMeasure_eq_ae :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    s.rnDeriv (μPlus + μMinus) =ᵐ[(μPlus + μMinus)]
      (fun x =>
        ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
          ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) := by
  intro s
  have hIntS : MeasureTheory.Integrable (s.rnDeriv (μPlus + μMinus)) (μPlus + μMinus) :=
    MeasureTheory.SignedMeasure.integrable_rnDeriv s (μPlus + μMinus)
  have hIntL : MeasureTheory.Integrable
      (fun x => ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal) (μPlus + μMinus) :=
    MeasureTheory.integrable_toReal_of_lintegral_ne_top
      (MeasureTheory.Measure.measurable_rnDeriv μPlus (μPlus + μMinus)).aemeasurable
      (MeasureTheory.Measure.lintegral_rnDeriv_lt_top μPlus (μPlus + μMinus)).ne
  have hIntM : MeasureTheory.Integrable
      (fun x => ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) (μPlus + μMinus) :=
    MeasureTheory.integrable_toReal_of_lintegral_ne_top
      (MeasureTheory.Measure.measurable_rnDeriv μMinus (μPlus + μMinus)).aemeasurable
      (MeasureTheory.Measure.lintegral_rnDeriv_lt_top μMinus (μPlus + μMinus)).ne
  have hIntR : MeasureTheory.Integrable
      (fun x =>
        ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
          ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) (μPlus + μMinus) := by
    exact (hIntL.sub hIntM)
  have hsAlt :
      (μPlus + μMinus).withDensityᵥ (fun x =>
        ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
          ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) = s := by
    simpa [s] using
      (sub_toSignedMeasure_eq_withDensityᵥ_sub_rnDeriv_toReal
        (μPlus := μPlus) (μMinus := μMinus)).symm
  have hsAC :
      MeasureTheory.VectorMeasure.AbsolutelyContinuous s
        (μPlus + μMinus).toENNRealVectorMeasure := by
    simpa [hsAlt] using
      (MeasureTheory.Measure.withDensityᵥ_absolutelyContinuous (μ := (μPlus + μMinus))
        (f := fun x =>
          ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
            ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal))
  have hsWD :
      (μPlus + μMinus).withDensityᵥ (s.rnDeriv (μPlus + μMinus)) = s := by
    simpa using
      (MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq (s := s) (μ := (μPlus + μMinus)) hsAC)
  exact (MeasureTheory.Integrable.ae_eq_of_withDensityᵥ_eq (μ := (μPlus + μMinus))
    (f := s.rnDeriv (μPlus + μMinus)) (g := fun x =>
      ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
        ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal)
    hIntS hIntR (by simpa [hsAlt] using hsWD))

lemma integral_sub_eq_integral_rnDeriv_mul_add
    (f : C₀(X, ℝ)) :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) =
      ∫ x, (s.rnDeriv (μPlus + μMinus) x) * (f x) ∂(μPlus + μMinus) := by
  intro s
  have hmain :
      (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) =
        ∫ x,
          (((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
            ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) * f x ∂(μPlus + μMinus) :=
    integral_sub_eq_integral_sub_toReal_rnDeriv_mul_add
      (μPlus := μPlus) (μMinus := μMinus) f
  have hAe :
      s.rnDeriv (μPlus + μMinus) =ᵐ[(μPlus + μMinus)] fun x =>
        ((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
          ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal := by
    simpa [s] using
      (rnDeriv_sub_toSignedMeasure_eq_ae (μPlus := μPlus) (μMinus := μMinus))
  have hIntCong :
      (∫ x, (s.rnDeriv (μPlus + μMinus) x) * f x ∂(μPlus + μMinus)) =
        ∫ x,
          (((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
            ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) * f x ∂(μPlus + μMinus) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hAe] with x hx
    simp [hx]
  calc
    (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)
        = ∫ x,
            (((μPlus.rnDeriv (μPlus + μMinus) x)).toReal -
              ((μMinus.rnDeriv (μPlus + μMinus) x)).toReal) * f x ∂(μPlus + μMinus) := hmain
    _ = ∫ x, (s.rnDeriv (μPlus + μMinus) x) * f x ∂(μPlus + μMinus) := by
          simpa using hIntCong.symm

omit [BorelSpace X] in
/-- Changing the reference measure from `μPlus + μMinus` to the total variation of
`s = μPlus.toSignedMeasure - μMinus.toSignedMeasure` does not change `∫ (ds/dν) f dν`. -/
lemma integral_rnDeriv_mul_add_eq_integral_rnDeriv_totalVariation
    (f : C₀(X, ℝ)) :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    (∫ x, (s.rnDeriv (μPlus + μMinus) x) * (f x) ∂(μPlus + μMinus)) =
      ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation := by
  let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
  let μ0 : MeasureTheory.Measure X := μPlus + μMinus
  let μ : MeasureTheory.Measure X := s.totalVariation
  have : MeasureTheory.IsFiniteMeasure μ0 := by infer_instance
  have : MeasureTheory.IsFiniteMeasure μ := by
    dsimp [μ, MeasureTheory.SignedMeasure.totalVariation]
    infer_instance
  have : MeasureTheory.SigmaFinite μ0 := by infer_instance
  have : MeasureTheory.SigmaFinite μ := by infer_instance

  have hsAlt : μ0.withDensityᵥ (s.rnDeriv μ0) = s := by
    have hsEq :
        s =
          μ0.withDensityᵥ (fun x =>
            ((μPlus.rnDeriv μ0 x)).toReal - ((μMinus.rnDeriv μ0 x)).toReal) := by
      simpa [s, μ0] using
        (sub_toSignedMeasure_eq_withDensityᵥ_sub_rnDeriv_toReal (μPlus := μPlus) (μMinus := μMinus))
    have hsAC :
        MeasureTheory.VectorMeasure.AbsolutelyContinuous s μ0.toENNRealVectorMeasure := by
      simpa [hsEq] using
        (MeasureTheory.Measure.withDensityᵥ_absolutelyContinuous (μ := μ0)
          (f := fun x => ((μPlus.rnDeriv μ0 x)).toReal - ((μMinus.rnDeriv μ0 x)).toReal))
    simpa using (MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq (s := s) (μ := μ0) hsAC)

  have hsTv : μ.withDensityᵥ (s.rnDeriv μ) = s := by
    simpa [μ] using (ForMathlib.SignedMeasure.withDensityᵥ_rnDeriv_totalVariation_eq (s := s))

  have hμac : MeasureTheory.Measure.AbsolutelyContinuous μ μ0 := by
    refine MeasureTheory.Measure.absolutelyContinuous_of_le ?_
    intro t
    have hle : μ t ≤ μ0 t := by
      have hj :
          s.toJordanDecomposition =
            MeasureTheory.Measure.jordanDecompositionOfToSignedMeasureSub μPlus μMinus := by
        simp only [MeasureTheory.Measure.toJordanDecomposition_toSignedMeasure_sub, s]
      have hpos : s.toJordanDecomposition.posPart t ≤ μPlus t := by
        have hEq : s.toJordanDecomposition.posPart = μPlus - μMinus := by
          simp [hj, MeasureTheory.Measure.jordanDecompositionOfToSignedMeasureSub]
        have hle' : (μPlus - μMinus) ≤ μPlus := MeasureTheory.Measure.sub_le
        simpa [hEq] using (hle' t)
      have hneg : s.toJordanDecomposition.negPart t ≤ μMinus t := by
        have hEq : s.toJordanDecomposition.negPart = μMinus - μPlus := by
          simp [hj, MeasureTheory.Measure.jordanDecompositionOfToSignedMeasureSub]
        have hle' : (μMinus - μPlus) ≤ μMinus := MeasureTheory.Measure.sub_le
        simpa [hEq] using (hle' t)
      have htv :
          μ t = s.toJordanDecomposition.posPart t + s.toJordanDecomposition.negPart t := by
        simp [μ, MeasureTheory.SignedMeasure.totalVariation]
      have hsum :
          s.toJordanDecomposition.posPart t + s.toJordanDecomposition.negPart t ≤ μPlus t + μMinus t :=
        add_le_add hpos hneg
      simpa [μ0, htv] using hsum
    simpa [μ0] using hle

  have hSmul :
      μ0.withDensityᵥ (fun x => (μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) =
        μ.withDensityᵥ (s.rnDeriv μ) := by
    simpa [μ] using
      (MeasureTheory.withDensityᵥ_rnDeriv_smul (μ := μ) (ν := μ0) (f := fun x => (s.rnDeriv μ x))
        (hμν := hμac) (hf := MeasureTheory.SignedMeasure.integrable_rnDeriv s μ))

  have hDensEq :
      s.rnDeriv μ0 =ᵐ[μ0] fun x => (μ.rnDeriv μ0 x).toReal * (s.rnDeriv μ x) := by
    have hInt1 : MeasureTheory.Integrable (s.rnDeriv μ0) μ0 :=
      MeasureTheory.SignedMeasure.integrable_rnDeriv s μ0
    have hInt2 : MeasureTheory.Integrable (fun x => (μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) μ0 := by
      have hIntμ : MeasureTheory.Integrable (s.rnDeriv μ) μ :=
        MeasureTheory.SignedMeasure.integrable_rnDeriv s μ
      exact
        (MeasureTheory.integrable_rnDeriv_smul_iff
          (μ := μ) (ν := μ0) (f := fun x => s.rnDeriv μ x) hμac).2 hIntμ
    refine MeasureTheory.Integrable.ae_eq_of_withDensityᵥ_eq (μ := μ0) hInt1 hInt2 ?_
    have hRight :
        μ0.withDensityᵥ (fun x => (μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) = s := by
      simpa [hsTv] using (hSmul.trans hsTv)
    calc
      μ0.withDensityᵥ (s.rnDeriv μ0) = s := hsAlt
      _ = μ0.withDensityᵥ (fun x => (μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) := by
            simpa using hRight.symm

  have hLhs :
      (∫ x, (s.rnDeriv μ0 x) * (f x) ∂μ0) =
        ∫ x, ((μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) * (f x) ∂μ0 := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hDensEq] with x hx
    simp only [hx, mul_assoc, smul_eq_mul]

  have hChange :
      (∫ x, ((μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) * (f x) ∂μ0) =
        ∫ x, (s.rnDeriv μ x) * (f x) ∂μ := by
    have hEq :
        (fun x => ((μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) * (f x)) =
          fun x => (μ.rnDeriv μ0 x).toReal • ((s.rnDeriv μ x) * (f x)) := by
      funext x
      simp only [smul_eq_mul, mul_assoc]
    simpa [hEq, smul_eq_mul, mul_assoc] using
      (MeasureTheory.integral_rnDeriv_smul (μ := μ) (ν := μ0)
        (f := fun x => (s.rnDeriv μ x) * (f x)) hμac)

  calc
    (∫ x, (s.rnDeriv (μPlus + μMinus) x) * (f x) ∂(μPlus + μMinus))
        = ∫ x, ((μ.rnDeriv μ0 x).toReal • (s.rnDeriv μ x)) * (f x) ∂μ0 := by
          simpa [μ0] using hLhs
    _ = ∫ x, (s.rnDeriv μ x) * (f x) ∂μ := hChange
    _ = ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation := by
          simp [μ]

end BridgeLemmas

/-- A functional given as `f ↦ ∫ f dμPlus - ∫ f dμMinus`, for finite measures `μPlus` and
`μMinus`, equals the canonical `C₀` signed-integral functional of
`μPlus.toSignedMeasure - μMinus.toSignedMeasure`. The two measures need not be mutually
singular. -/
theorem clm_eq_c0SignedIntegralCLM_of_repr
    [T2Space X] [LocallyCompactSpace X]
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (μPlus μMinus : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μPlus] [MeasureTheory.IsFiniteMeasure μMinus]
    (hΛ : ∀ f : C₀(X, ℝ), Λ f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) :
    Λ =
      SignedMeasure.c0SignedIntegralCLM (X := X) (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  classical
  let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
  ext f
  have hRN :
      SignedMeasure.c0SignedIntegralCLM (X := X) s f =
        SignedMeasure.c0SignedIntegralCLM_rnDeriv (X := X) s f := by
    simpa using congrArg (fun T => T f)
      (SignedMeasure.c0SignedIntegralCLM_rnDeriv_eq_c0SignedIntegralCLM (X := X) s).symm
  have hRN_repr :
      SignedMeasure.c0SignedIntegralCLM_rnDeriv (X := X) s f =
        (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) := by
    have h1 :
        (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) =
          ∫ x, (s.rnDeriv (μPlus + μMinus) x) * (f x) ∂(μPlus + μMinus) := by
      simpa [s] using
        (BridgeLemmas.integral_sub_eq_integral_rnDeriv_mul_add (X := X) (μPlus := μPlus) (μMinus := μMinus) f)
    have h2 :
        (∫ x, (s.rnDeriv (μPlus + μMinus) x) * (f x) ∂(μPlus + μMinus)) =
          ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation := by
      simpa [s] using
        (BridgeLemmas.integral_rnDeriv_mul_add_eq_integral_rnDeriv_totalVariation
          (X := X) (μPlus := μPlus) (μMinus := μMinus) f)
    have h3 :
        SignedMeasure.c0SignedIntegralCLM_rnDeriv (X := X) s f =
          ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation := by
      simp only [SignedMeasure.c0SignedIntegralCLM_rnDeriv_apply]
    calc
      SignedMeasure.c0SignedIntegralCLM_rnDeriv (X := X) s f
          = ∫ x, (s.rnDeriv s.totalVariation x) * (f x) ∂s.totalVariation := h3
      _ = ∫ x, (s.rnDeriv (μPlus + μMinus) x) * (f x) ∂(μPlus + μMinus) := by
            simpa using h2.symm
      _ = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) := by
            simpa using h1.symm
  simp only [hΛ f, s, hRN, hRN_repr]

/-- The identification of `clm_eq_c0SignedIntegralCLM_of_repr` when the two representing measures
are mutually singular, where it follows directly from
`SignedMeasure.c0SignedIntegralCLM_apply_eq_sub_of_mutuallySingular`. -/
theorem clm_eq_c0SignedIntegralCLM_of_repr_of_mutuallySingular
   [T2Space X] [LocallyCompactSpace X]
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (μPlus μMinus : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μPlus] [MeasureTheory.IsFiniteMeasure μMinus]
    (hms : MeasureTheory.Measure.MutuallySingular μPlus μMinus)
    (hΛ : ∀ f : C₀(X, ℝ), Λ f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) :
    Λ =
      SignedMeasure.c0SignedIntegralCLM (X := X) (μPlus.toSignedMeasure - μMinus.toSignedMeasure) := by
  classical
  ext f
  have hCLM :
      SignedMeasure.c0SignedIntegralCLM (X := X) (μPlus.toSignedMeasure - μMinus.toSignedMeasure) f =
        (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) := by
    simpa using
      (SignedMeasure.c0SignedIntegralCLM_apply_eq_sub_of_mutuallySingular
        (X := X) (μPlus := μPlus) (μMinus := μMinus) hms f)
  simp only [hΛ f, hCLM]

end SignedRMK

end

end ForMathlib
