import Mathlib
import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure
import Gaussian.Anticoncentration.KLS.OneDimDensityAux

/-!
# A nonatomic log-concave probability measure on `ℝ` has a log-concave density

The one-dimensional case of Borell's characterization of log-concave measures, for measures with
bounded support (`exists_logConcave_density`). The density is the right derivative of the
cumulative distribution function, whose logarithm is concave (`OneDim.concaveOn_log_cdfR`).
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Set Filter Topology

noncomputable section

/-- Borell in one dimension: a nonatomic log-concave probability measure on `ℝ` with bounded support
is `f dx` for a measurable log-concave `f` that is positive on an interval `(a, b)` with `a < b` and
zero outside it. The support is assumed bounded because `a, b` are real numbers; a Gaussian has a
log-concave density positive on all of `ℝ`. -/
theorem exists_logConcave_density {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsLogConcaveMeasure ν) (hna : ∀ x, ν {x} = 0)
    (hbdd : ∃ R : ℝ, ν (Set.Icc (-R) R)ᶜ = 0) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), a < b ∧ Measurable f ∧ IsLogConcaveFunR f ∧
      (∀ x ∈ Set.Ioo a b, 0 < f x) ∧ (∀ x, x ∉ Set.Ioo a b → f x = 0) ∧
      ν = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) := by
  have : NullSingletonClass ν := ⟨hna⟩
  obtain ⟨a, b, hab, hS⟩ := OneDim.exists_support_Icc hν hna hbdd
  set f : ℝ → ℝ := (Ioo a b).indicator (OneDim.dens ν) with hf
  have hfpos : ∀ x ∈ Ioo a b, 0 < f x := by
    intro x hx
    rw [hf, indicator_of_mem hx]
    exact OneDim.dens_pos hν hS hab hx.1 hx.2
  have hfzero : ∀ x, x ∉ Ioo a b → f x = 0 := fun x hx => by rw [hf, indicator_of_notMem hx]
  have hfnn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ Ioo a b
    · exact (hfpos x hx).le
    · rw [hfzero x hx]
  have hfm : Measurable f := by
    have : Measurable (OneDim.dens ν) := measurable_derivWithin_Ici (OneDim.cdfR ν)
    exact this.indicator measurableSet_Ioo
  have hlc : IsLogConcaveFunR f := by
    refine ⟨hfnn, ?_⟩
    intro x y s t hs ht hst
    by_cases hx : x ∈ Ioo a b
    · by_cases hy : y ∈ Ioo a b
      · have hz : s * x + t * y ∈ Ioo a b := by
          have := (convex_Ioo a b) hx hy hs.le ht.le hst
          simpa using this
        rw [hf, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
        exact OneDim.dens_logConcave hν hS hab hx.1 hy.1 hs ht hst
      · rw [hfzero y hy, Real.zero_rpow ht.ne', mul_zero]; exact hfnn _
    · rw [hfzero x hx, Real.zero_rpow hs.ne', zero_mul]; exact hfnn _
  refine ⟨a, b, f, hab, hfm, hlc, hfpos, hfzero, ?_⟩
  -- identify the measure through its CDF
  refine Measure.ext_of_Iic ν _ (fun y => ?_)
  rw [withDensity_apply _ measurableSet_Iic]
  rcases le_or_gt y a with hya | hya
  · rw [OneDim.measure_Iic_le hS hya]
    symm
    rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
    · simp
    · intro x hx
      have hxa : x ≤ a := le_trans (mem_Iic.mp hx) hya
      have : x ∉ Ioo a b := fun h => absurd h.1 (not_lt.mpr hxa)
      simp [hfzero x this]
  · set y₁ := min y b with hy₁
    have hay₁ : a < y₁ := lt_min hya hab
    have hy₁b : y₁ ≤ b := min_le_right _ _
    have hy₁y : y₁ ≤ y := min_le_left _ _
    -- the integrand vanishes outside `(a, y₁]` on `Iic y`
    have hind : ∀ x, (Iic y).indicator (fun x => ENNReal.ofReal (f x)) x =
        (Ioc a y₁).indicator (fun x => ENNReal.ofReal (f x)) x := by
      intro x
      by_cases hx : x ∈ Ioc a y₁
      · have hxy : x ∈ Iic y := le_trans hx.2 hy₁y
        rw [indicator_of_mem hx, indicator_of_mem hxy]
      · rw [indicator_of_notMem hx]
        by_cases hxy : x ∈ Iic y
        · rw [indicator_of_mem hxy]
          have : x ∉ Ioo a b := by
            intro h
            exact hx ⟨h.1, le_min (mem_Iic.mp hxy) h.2.le⟩
          simp [hfzero x this]
        · rw [indicator_of_notMem hxy]
    have hL : ∫⁻ x in Iic y, ENNReal.ofReal (f x) = ∫⁻ x in Ioc a y₁, ENNReal.ofReal (f x) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
      exact lintegral_congr hind
    rw [hL]
    -- FTC on `[a, y₁]`
    have hcont := OneDim.continuousOn_cdfR hν hS hab y₁
    have hderiv : ∀ x ∈ Ioo a y₁, HasDerivWithinAt (OneDim.cdfR ν) (f x) (Ioi x) x := by
      intro x hx
      have hxb : x ∈ Ioo a b := ⟨hx.1, lt_of_lt_of_le hx.2 hy₁b⟩
      rw [hf, indicator_of_mem hxb]
      exact (OneDim.hasDerivWithinAt_dens hν hS hab hx.1).mono Ioi_subset_Ici_self
    have hint : IntegrableOn f (Ioc a y₁) :=
      intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hderiv (fun x _ => hfnn x)
    have hftc : ∫ x in a..y₁, f x = OneDim.cdfR ν y₁ - OneDim.cdfR ν a :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hay₁.le hcont hderiv
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hay₁.le).mpr hint)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hfnn)]
    rw [← intervalIntegral.integral_of_le hay₁.le, hftc, OneDim.cdfR_of_le hS (le_refl a), sub_zero]
    have hy1 : OneDim.cdfR ν y₁ = OneDim.cdfR ν y := by
      rcases le_total y b with hyb | hyb
      · rw [hy₁, min_eq_left hyb]
      · rw [hy₁, min_eq_right hyb, OneDim.cdfR_of_ge hS (le_refl b), OneDim.cdfR_of_ge hS hyb]
    rw [hy1, OneDim.cdfR, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end

end CarberyWright
end
end Gaussian
