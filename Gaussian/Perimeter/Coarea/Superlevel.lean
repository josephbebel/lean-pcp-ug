import Mathlib.MeasureTheory.Integral.Prod
import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.Measure.Basic
import Gaussian.NoiseStability.BorellDefs

/-!
# Weighted layer-cake identity over superlevel sets

This file proves a layer-cake identity that turns statements about the superlevel sets
`{x | u < f x}` into statements about functions `f : ℝⁿ → [0,1]`: for an integrable weight `h`,

`∫ f·h dγ = ∫_{u∈(0,1]} ∫ 1_{u<f}·h dγ du`

(`Coarea.integral_mul_eq_integral_superlevel_indicator_mul`), together with the product-space
integrability needed for the Fubini swap. Unlike the coarea formula of geometric measure theory,
which relates total variation to perimeter, it uses only the pointwise identity
`a = ∫_{0<u≤1} 1_{u<a} du` for `a ∈ [0,1]` and Fubini–Tonelli.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace Coarea

lemma integral_superlevelIndicator_eq (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a = ∫ u in (Set.Ioc (0 : ℝ) 1), superlevelIndicator u a := by
  -- The case `b = 0` of `abs_sub_eq_integral_superlevelIndicator`.
  have h :=
      abs_sub_eq_integral_superlevelIndicator (a := a) (b := (0 : ℝ))
        ha0 ha1 (by simp) (by simp)
  have hcongr :
      (∫ u in (Set.Ioc (0 : ℝ) 1), |superlevelIndicator u a - superlevelIndicator u 0|) =
        ∫ u in (Set.Ioc (0 : ℝ) 1), superlevelIndicator u a := by
    refine MeasureTheory.integral_congr_ae ?_
    -- integrals over a set are integrals w.r.t. the restricted measure
    show
      (fun u : ℝ => |superlevelIndicator u a - superlevelIndicator u 0|) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        fun u : ℝ => superlevelIndicator u a
    have hmem :
        ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), u ∈ Set.Ioc (0 : ℝ) 1 := by
      simpa using (MeasureTheory.ae_restrict_mem (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
        measurableSet_Ioc)
    filter_upwards [hmem] with u hu
    have hu0 : 0 < u := hu.1
    have h0 : superlevelIndicator u (0 : ℝ) = 0 := by
      simp [superlevelIndicator, (not_lt_of_gt hu0)]
    have hnonneg : 0 ≤ superlevelIndicator u a := by
      by_cases hlt : u < a <;> simp [superlevelIndicator, hlt]
    simp [h0, hnonneg]
  have h' : |a| = ∫ u in (Set.Ioc (0 : ℝ) 1), superlevelIndicator u a := by
    simpa [hcongr] using h
  simpa [abs_of_nonneg ha0] using h'

lemma superlevelIndicator_eq_gaussianIndicator_superlevelSet
    (f : Rn(n) → ℝ) (u : ℝ) (x : Rn(n)) :
    superlevelIndicator u (f x) = gaussianIndicator (n := n) (superlevelSet (n := n) f u) x := by
  by_cases h : u < f x
  · have : x ∈ superlevelSet (n := n) f u := by simpa [superlevelSet] using h
    simp [superlevelIndicator, superlevelSet, gaussianIndicator, setIndicator', h]
  · have : x ∉ superlevelSet (n := n) f u := by simpa [superlevelSet] using h
    simp [superlevelIndicator, superlevelSet, gaussianIndicator, setIndicator', h]

/--
Layer-cake identity with a weight: for measurable `f : ℝⁿ → [0,1]` and a measurable weight `h`
integrable for the Gaussian measure,
`∫ f·h dγ = ∫_{u∈(0,1]} ∫ 1_{u<f}·h dγ du`.
-/
theorem integral_mul_eq_integral_superlevel_indicator_mul
    (f h : Rn(n) → ℝ)
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hh_int : Integrable h (gaussianPi n))
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∫ x, f x * h x ∂gaussianPi n) =
      ∫ u in (Set.Ioc (0 : ℝ) 1),
        (∫ x, gaussianIndicator (n := n) (superlevelSet (n := n) f u) x * h x ∂gaussianPi n) := by
  classical
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := by
    refine MeasureTheory.isFiniteMeasure_restrict.2 ?_
    simp
  let F : Rn(n) → ℝ → ℝ := fun x u => superlevelIndicator u (f x) * h x

  have hF_meas : Measurable (fun p : Rn(n) × ℝ => F p.1 p.2) := by
    have hf' : Measurable fun p : Rn(n) × ℝ => f p.1 := hf_meas.comp measurable_fst
    have hh' : Measurable fun p : Rn(n) × ℝ => h p.1 := hh_meas.comp measurable_fst
    have hu : Measurable fun p : Rn(n) × ℝ => p.2 := measurable_snd
    have hsup :
        Measurable fun p : Rn(n) × ℝ => superlevelIndicator p.2 (f p.1) := by
      have hpred : MeasurableSet {p : Rn(n) × ℝ | p.2 < f p.1} := by
        simpa using (hu.lt hf')
      simpa [superlevelIndicator] using (measurable_const.ite hpred measurable_const)
    change Measurable
      ((fun p : Rn(n) × ℝ => superlevelIndicator p.2 (f p.1)) *
        fun p => h p.1)
    exact hsup.mul hh'

  have hF_int : Integrable (fun p : Rn(n) × ℝ => F p.1 p.2) ((gaussianPi n).prod ν) := by
    have hh_int_prod : Integrable (fun p : Rn(n) × ℝ => h p.1) ((gaussianPi n).prod ν) :=
      MeasureTheory.Integrable.comp_fst (μ := gaussianPi n) (ν := ν) hh_int
    have hbound :
        ∀ᵐ p ∂((gaussianPi n).prod ν), ‖F p.1 p.2‖ ≤ ‖h p.1‖ := by
      refine Filter.Eventually.of_forall ?_
      intro p
      have hsi : ‖superlevelIndicator p.2 (f p.1)‖ ≤ 1 := by
        dsimp [superlevelIndicator]
        by_cases hlt : p.2 < f p.1 <;> simp [hlt]
      calc
        ‖F p.1 p.2‖ = ‖superlevelIndicator p.2 (f p.1) * h p.1‖ := by rfl
        _ = ‖superlevelIndicator p.2 (f p.1)‖ * ‖h p.1‖ := by simp
        _ ≤ 1 * ‖h p.1‖ := by gcongr
        _ = ‖h p.1‖ := by simp
    exact Integrable.mono' hh_int_prod.norm hF_meas.aestronglyMeasurable hbound

  have h_point :
      ∀ x,
        f x * h x =
          ∫ u in (Set.Ioc (0 : ℝ) 1), F x u := by
    intro x
    have hf_rep := integral_superlevelIndicator_eq (a := f x) (hf01 x).1 (hf01 x).2
    have hmul :
        (∫ u in (Set.Ioc (0 : ℝ) 1), superlevelIndicator u (f x) * h x) =
          (∫ u in (Set.Ioc (0 : ℝ) 1), superlevelIndicator u (f x)) * h x := by
      simpa [ν, mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_mul_const (μ := ν) (r := h x) (f := fun u => superlevelIndicator u (f x)))
    calc
      f x * h x = (∫ u in (Set.Ioc (0 : ℝ) 1), superlevelIndicator u (f x)) * h x := by
            simpa using (congrArg (fun t : ℝ => t * h x) hf_rep)
      _ = ∫ u in (Set.Ioc (0 : ℝ) 1), superlevelIndicator u (f x) * h x := by
            exact hmul.symm
      _ = ∫ u in (Set.Ioc (0 : ℝ) 1), F x u := by simp [F]

  have h1 :
      (∫ x, f x * h x ∂gaussianPi n) =
        ∫ x, (∫ u, F x u ∂ν) ∂gaussianPi n := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simpa [ν] using (h_point x)

  have h2 :
      (∫ x, (∫ u, F x u ∂ν) ∂gaussianPi n) =
        ∫ u, (∫ x, F x u ∂gaussianPi n) ∂ν := by
    simpa [MeasureTheory.integral_prod] using
      (MeasureTheory.integral_integral_swap (μ := gaussianPi n) (ν := ν) (f := fun x u => F x u) hF_int)

  have hF' :
      (fun u : ℝ => ∫ x, F x u ∂gaussianPi n) =
        fun u : ℝ => ∫ x, gaussianIndicator (n := n) (superlevelSet (n := n) f u) x * h x ∂gaussianPi n := by
    funext u
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simp [F, superlevelIndicator_eq_gaussianIndicator_superlevelSet (n := n) (f := f) (u := u) (x := x)]

  have hν :
      (∫ u, (∫ x, F x u ∂gaussianPi n) ∂ν) =
        ∫ u in (Set.Ioc (0 : ℝ) 1), (∫ x, F x u ∂gaussianPi n) := by
    dsimp only [ν]

  calc
    (∫ x, f x * h x ∂gaussianPi n)
        = ∫ x, (∫ u, F x u ∂ν) ∂gaussianPi n := h1
    _ = ∫ u, (∫ x, F x u ∂gaussianPi n) ∂ν := h2
    _ = ∫ u in (Set.Ioc (0 : ℝ) 1), (∫ x, F x u ∂gaussianPi n) := by
          exact hν
    _ = ∫ u in (Set.Ioc (0 : ℝ) 1),
          (∫ x, gaussianIndicator (n := n) (superlevelSet (n := n) f u) x * h x ∂gaussianPi n) := by
          simp [hF']

/--
Product-space integrability for the coarea/layer-cake swap:
`(x,u) ↦ 1_{f>u}(x) * h(x)` is integrable on `γⁿ × (0,1]` whenever `h` is integrable on `γⁿ`
and `f : ℝⁿ → [0,1]` is measurable.
-/
theorem integrable_superlevel_indicator_mul
    (f h : Rn(n) → ℝ)
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hh_int : Integrable h (gaussianPi n)):
    Integrable
        (fun p : Rn(n) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1 * h p.1)
        ((gaussianPi n).prod (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  classical
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := by
    refine MeasureTheory.isFiniteMeasure_restrict.2 ?_
    simp
  let F : Rn(n) → ℝ → ℝ := fun x u => superlevelIndicator u (f x) * h x
  have hF_meas : Measurable (fun p : Rn(n) × ℝ => F p.1 p.2) := by
    have hf' : Measurable fun p : Rn(n) × ℝ => f p.1 := hf_meas.comp measurable_fst
    have hh' : Measurable fun p : Rn(n) × ℝ => h p.1 := hh_meas.comp measurable_fst
    have hu : Measurable fun p : Rn(n) × ℝ => p.2 := measurable_snd
    have hsup :
        Measurable fun p : Rn(n) × ℝ => superlevelIndicator p.2 (f p.1) := by
      have hpred : MeasurableSet {p : Rn(n) × ℝ | p.2 < f p.1} := by
        simpa using (hu.lt hf')
      simpa [superlevelIndicator] using (measurable_const.ite hpred measurable_const)
    change Measurable
      ((fun p : Rn(n) × ℝ => superlevelIndicator p.2 (f p.1)) *
        fun p => h p.1)
    exact hsup.mul hh'
  have hF_int :
      Integrable (fun p : Rn(n) × ℝ => F p.1 p.2) ((gaussianPi n).prod ν) := by
    have hh_int_prod : Integrable (fun p : Rn(n) × ℝ => h p.1) ((gaussianPi n).prod ν) :=
      MeasureTheory.Integrable.comp_fst (μ := gaussianPi n) (ν := ν) hh_int
    have hbound :
        ∀ᵐ p ∂((gaussianPi n).prod ν), ‖F p.1 p.2‖ ≤ ‖h p.1‖ := by
      refine Filter.Eventually.of_forall ?_
      intro p
      have hsi : ‖superlevelIndicator p.2 (f p.1)‖ ≤ 1 := by
        dsimp [superlevelIndicator]
        by_cases hlt : p.2 < f p.1 <;> simp [hlt]
      calc
        ‖F p.1 p.2‖ = ‖superlevelIndicator p.2 (f p.1) * h p.1‖ := by rfl
        _ = ‖superlevelIndicator p.2 (f p.1)‖ * ‖h p.1‖ := by simp
        _ ≤ 1 * ‖h p.1‖ := by gcongr
        _ = ‖h p.1‖ := by simp
    exact Integrable.mono' hh_int_prod.norm hF_meas.aestronglyMeasurable hbound
  have hEq :
      (fun p : Rn(n) × ℝ => F p.1 p.2) =ᵐ[((gaussianPi n).prod ν)]
        fun p : Rn(n) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1 * h p.1 := by
    refine Filter.Eventually.of_forall ?_
    intro p
    simp [F, superlevelIndicator_eq_gaussianIndicator_superlevelSet (n := n) (f := f) (u := p.2) (x := p.1)]
  simpa [ν, MeasureTheory.Measure.prod] using hF_int.congr hEq

end Coarea

end

end Gaussian
