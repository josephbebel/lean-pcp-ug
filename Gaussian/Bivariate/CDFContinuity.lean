import Gaussian.Bivariate.Density.HasPDF
open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

set_option maxHeartbeats 1900000

/-!
# Continuity of the bivariate Gaussian CDF

For `|ρ| < 1`, the bivariate Gaussian is atomless and absolutely continuous with respect to
Lebesgue measure, lines have measure zero, and the CDF `(a, b) ↦ μ(Iic a ×ˢ Iic b)` is
continuous (`bivariateGaussianCDF_continuous`) and hence measurable.
-/

/-- For `|ρ| < 1`, the bivariate Gaussian has no atoms.

`bivariateGaussian ρ` is `(μ × μ).map (gaussianCoupling ρ)` with `μ = gaussianReal 0 1`. The
product `μ × μ` has no atoms, and for `|ρ| < 1` the coupling is injective, so the preimage of a
singleton is a singleton and has measure zero. -/
lemma noAtoms_bivariateGaussian (ρ : ℝ) (hρ : |ρ| < 1) :
    NullSingletonClass (bivariateGaussian ρ) := by
  -- The product μ × μ where μ = gaussianReal 0 1 is atomless
  have h_μ_noatoms : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  have h_prod_noatoms : NullSingletonClass ((ProbabilityTheory.gaussianReal 0 1).prod
      (ProbabilityTheory.gaussianReal 0 1)) := inferInstance
  -- The coupling map is injective for |ρ| < 1
  constructor
  intro ⟨x, y⟩
  unfold bivariateGaussian
  rw [Measure.map_apply (gaussianCoupling ρ).measurable (measurableSet_singleton _)]
  -- The coupling `(z₁, z₂) ↦ (z₁, ρz₁ + σz₂)` is injective when `σ ≠ 0`, so the preimage of
  -- `{(x, y)}` is the singleton `{(x, (y - ρx)/σ)}`.
  have hσ_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := Real.sqrt_ne_zero'.mpr hσ_pos
  have h_preimage : gaussianCoupling ρ ⁻¹' {(x, y)} =
      {(x, (y - ρ * x) / Real.sqrt (1 - ρ^2))} := by
    ext ⟨z₁, z₂⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, gaussianCoupling_apply, Prod.mk.injEq]
    constructor
    · intro ⟨h1, h2⟩
      rw [h1] at h2 ⊢
      constructor
      · rfl
      · field_simp at h2 ⊢
        linarith
    · intro ⟨h1, h2⟩
      constructor
      · exact h1
      · rw [h1, h2]
        field_simp
        ring
  rw [h_preimage]
  exact MeasureTheory.measure_singleton _

/-- For `|ρ| < 1`, the bivariate Gaussian is absolutely continuous with respect to Lebesgue
measure on `ℝ²`: it is Lebesgue measure with a density (`bivariateGaussian_withDensity`). -/
lemma bivariateGaussian_absolutelyContinuous (ρ : ℝ) (hρ : |ρ| < 1) :
    bivariateGaussian ρ ≪ MeasureTheory.volume := by
  -- `bivariateGaussian ρ = (volume.prod volume).withDensity (PDF)`, which is absolutely
  -- continuous with respect to the base measure
  rw [bivariateGaussian_withDensity ρ hρ]
  -- volume on ℝ² = volume.prod volume
  have h_vol : (MeasureTheory.volume : Measure (ℝ × ℝ)) =
      MeasureTheory.volume.prod MeasureTheory.volume := MeasureTheory.Measure.volume_eq_prod ℝ ℝ
  rw [h_vol]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _

/-- For `|ρ| < 1`, the bivariate Gaussian gives measure zero to every subset `{a} ×ˢ S` of a
vertical line, by absolute continuity. -/
lemma bivariateGaussian_vertical_line_zero (ρ : ℝ) (hρ : |ρ| < 1)
    (a : ℝ) (S : Set ℝ) :
    (bivariateGaussian ρ) ({a} ×ˢ S) = 0 := by
  have h_ac := bivariateGaussian_absolutelyContinuous ρ hρ
  apply h_ac
  -- `volume ({a} ×ˢ S) = volume {a} · volume S = 0`
  simp only [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
             measure_singleton, zero_mul]

/-- For `|ρ| < 1`, the bivariate Gaussian gives measure zero to every subset `S ×ˢ {b}` of a
horizontal line. -/
lemma bivariateGaussian_horizontal_line_zero (ρ : ℝ) (hρ : |ρ| < 1)
    (b : ℝ) (S : Set ℝ) :
    (bivariateGaussian ρ) (S ×ˢ {b}) = 0 := by
  have h_ac := bivariateGaussian_absolutelyContinuous ρ hρ
  apply h_ac
  -- `volume (S ×ˢ {b}) = volume S · volume {b} = 0`
  simp only [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
             measure_singleton, mul_zero]

/-- For `|ρ| < 1`, the bivariate Gaussian CDF `F(a,b) = μ((-∞,a] × (-∞,b])` is continuous.

The proof writes `F(a,b)` as the integral of the indicator of `Iic a ×ˢ Iic b` and applies
dominated convergence: as `(a', b') → (a, b)`, the indicators converge except on the lines
`{z.1 = a}` and `{z.2 = b}`, which are null (`bivariateGaussian_vertical_line_zero`,
`bivariateGaussian_horizontal_line_zero`). -/
lemma bivariateGaussianCDF_continuous (ρ : ℝ) (hρ : |ρ| < 1) :
    Continuous (fun ab : ℝ × ℝ => (bivariateGaussian ρ).real (Set.Iic ab.1 ×ˢ Set.Iic ab.2)) := by
  classical
  have : IsFiniteMeasure (bivariateGaussian ρ) := inferInstance
  let μ : Measure (ℝ × ℝ) := bivariateGaussian ρ
  let R : ℝ × ℝ → Set (ℝ × ℝ) := fun ab => Set.Iic ab.1 ×ˢ Set.Iic ab.2
  have hR_meas : ∀ ab, MeasurableSet (R ab) := by
    intro ab
    exact measurableSet_Iic.prod measurableSet_Iic

  rw [continuous_iff_continuousAt]
  intro p
  rcases p with ⟨a, b⟩
  have hfst : Filter.Tendsto (fun ab : ℝ × ℝ => ab.1) (nhds (a, b)) (nhds a) :=
    (continuous_fst : Continuous fun ab : ℝ × ℝ => ab.1).tendsto (a, b)
  have hsnd : Filter.Tendsto (fun ab : ℝ × ℝ => ab.2) (nhds (a, b)) (nhds b) :=
    (continuous_snd : Continuous fun ab : ℝ × ℝ => ab.2).tendsto (a, b)

  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun ab z => (R ab).indicator (fun _ => (1 : ℝ)) z
  have hF_meas :
      ∀ᶠ ab : ℝ × ℝ in nhds (a, b), AEStronglyMeasurable (F ab) μ := by
    refine Filter.Eventually.of_forall ?_
    intro ab
    exact (aestronglyMeasurable_const.indicator (hR_meas ab))
  have hF_bound :
      ∀ᶠ ab : ℝ × ℝ in nhds (a, b), ∀ᵐ z ∂μ, ‖F ab z‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall ?_
    intro ab
    refine Filter.Eventually.of_forall ?_
    intro z
    by_cases hz : z ∈ R ab <;> simp [F, hz, zero_le_one]
  have h_bound_integrable : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μ := by
    simp only [enorm_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true, integrable_const_enorm]

  have h_lim :
      ∀ᵐ z ∂μ, Filter.Tendsto (fun ab : ℝ × ℝ => F ab z) (nhds (a, b)) (nhds (F (a, b) z)) := by
    -- The only discontinuities of `ab ↦ (R ab).indicator 1 z` happen when `z.1 = a` or `z.2 = b`,
    -- which are μ-null sets for the bivariate Gaussian.
    have hA : μ ({a} ×ˢ (Set.univ : Set ℝ)) = 0 := by
      simpa [μ] using bivariateGaussian_vertical_line_zero ρ hρ a (Set.univ : Set ℝ)
    have hB : μ ((Set.univ : Set ℝ) ×ˢ {b}) = 0 := by
      simpa [μ] using bivariateGaussian_horizontal_line_zero ρ hρ b (Set.univ : Set ℝ)
    have h_boundary0 :
        μ (({a} ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ {b})) = 0 := by
      apply le_antisymm ?_ (zero_le)
      calc
        μ (({a} ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ {b}))
            ≤ μ ({a} ×ˢ (Set.univ : Set ℝ)) + μ ((Set.univ : Set ℝ) ×ˢ {b}) :=
          measure_union_le _ _
        _ = 0 := by simp [hA, hB]
    have h_ae :
        ∀ᵐ z ∂μ, z ∉ (({a} ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ {b})) :=
      (MeasureTheory.measure_eq_zero_iff_ae_notMem).1 h_boundary0
    refine h_ae.mono ?_
    intro z hz_boundary
    have hz1 : z.1 ≠ a := by
      intro hz1eq
      apply hz_boundary
      exact Or.inl (by simp only [Set.mem_prod, hz1eq, Set.mem_singleton_iff, Set.mem_univ, and_self])
    have hz2 : z.2 ≠ b := by
      intro hz2eq
      apply hz_boundary
      exact Or.inr (by simp only [Set.mem_prod, Set.mem_univ, hz2eq, Set.mem_singleton_iff, and_self])

    have h1 : ∀ᶠ ab : ℝ × ℝ in nhds (a, b), (z.1 ≤ ab.1) ↔ (z.1 ≤ a) := by
      rcases lt_or_gt_of_ne hz1 with hz1lt | hz1gt
      · have hz1le : z.1 ≤ a := le_of_lt hz1lt
        have h_ev : ∀ᶠ ab : ℝ × ℝ in nhds (a, b), z.1 < ab.1 := by
          have : Set.Ioi z.1 ∈ nhds a := Ioi_mem_nhds hz1lt
          have : (fun ab : ℝ × ℝ => ab.1) ⁻¹' Set.Ioi z.1 ∈ nhds (a, b) := hfst this
          simpa [Filter.Eventually, Set.preimage, Set.mem_Ioi] using this
        refine h_ev.mono ?_
        intro ab hab
        have hz1le' : z.1 ≤ ab.1 := le_of_lt hab
        exact iff_of_true hz1le' hz1le
      · have hz1nle : ¬ z.1 ≤ a := not_le_of_gt hz1gt
        have h_ev : ∀ᶠ ab : ℝ × ℝ in nhds (a, b), ab.1 < z.1 := by
          have : Set.Iio z.1 ∈ nhds a := Iio_mem_nhds hz1gt
          have : (fun ab : ℝ × ℝ => ab.1) ⁻¹' Set.Iio z.1 ∈ nhds (a, b) := hfst this
          simpa [Filter.Eventually, Set.preimage, Set.mem_Iio] using this
        refine h_ev.mono ?_
        intro ab hab
        have hz1nle' : ¬ z.1 ≤ ab.1 := not_le_of_gt (show z.1 > ab.1 from hab)
        exact iff_of_false hz1nle' hz1nle

    have h2 : ∀ᶠ ab : ℝ × ℝ in nhds (a, b), (z.2 ≤ ab.2) ↔ (z.2 ≤ b) := by
      rcases lt_or_gt_of_ne hz2 with hz2lt | hz2gt
      · have hz2le : z.2 ≤ b := le_of_lt hz2lt
        have h_ev : ∀ᶠ ab : ℝ × ℝ in nhds (a, b), z.2 < ab.2 := by
          have : Set.Ioi z.2 ∈ nhds b := Ioi_mem_nhds hz2lt
          have : (fun ab : ℝ × ℝ => ab.2) ⁻¹' Set.Ioi z.2 ∈ nhds (a, b) := hsnd this
          simpa [Filter.Eventually, Set.preimage, Set.mem_Ioi] using this
        refine h_ev.mono ?_
        intro ab hab
        have hz2le' : z.2 ≤ ab.2 := le_of_lt hab
        exact iff_of_true hz2le' hz2le
      · have hz2nle : ¬ z.2 ≤ b := not_le_of_gt hz2gt
        have h_ev : ∀ᶠ ab : ℝ × ℝ in nhds (a, b), ab.2 < z.2 := by
          have : Set.Iio z.2 ∈ nhds b := Iio_mem_nhds hz2gt
          have : (fun ab : ℝ × ℝ => ab.2) ⁻¹' Set.Iio z.2 ∈ nhds (a, b) := hsnd this
          simpa [Filter.Eventually, Set.preimage, Set.mem_Iio] using this
        refine h_ev.mono ?_
        intro ab hab
        have hz2nle' : ¬ z.2 ≤ ab.2 := not_le_of_gt (show z.2 > ab.2 from hab)
        exact iff_of_false hz2nle' hz2nle

    have hmem : ∀ᶠ ab : ℝ × ℝ in nhds (a, b), (z ∈ R ab) ↔ (z ∈ R (a, b)) := by
      filter_upwards [h1, h2] with ab h1ab h2ab
      change (z.1 ≤ ab.1 ∧ z.2 ≤ ab.2) ↔ (z.1 ≤ a ∧ z.2 ≤ b)
      exact and_congr h1ab h2ab
    have hEq : (fun ab : ℝ × ℝ => F ab z) =ᶠ[nhds (a, b)] fun _ => F (a, b) z := by
      filter_upwards [hmem] with ab hab
      by_cases hzmem : z ∈ R (a, b)
      · have hzmem' : z ∈ R ab := hab.mpr hzmem
        simp [F, hzmem, hzmem']
      · have hzmem' : z ∉ R ab := by
          intro hz'
          exact hzmem (hab.mp hz')
        simp [F, hzmem, hzmem']
    exact (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℝ × ℝ => F (a, b) z) (nhds (a, b)) (nhds (F (a, b) z)))
      |>.congr' hEq.symm

  have h_tendsto_int :
      Filter.Tendsto (fun ab : ℝ × ℝ => ∫ z, F ab z ∂μ) (nhds (a, b))
        (nhds (∫ z, F (a, b) z ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := nhds (a, b))
      (bound := fun _ : ℝ × ℝ => (1 : ℝ)) hF_meas hF_bound h_bound_integrable h_lim

  have h_eq : ∀ ab : ℝ × ℝ, (∫ z, F ab z ∂μ) = μ.real (R ab) := by
    intro ab
    have hs : MeasurableSet (R ab) := hR_meas ab
    simp only [hs, integral_indicator_const, smul_eq_mul, mul_one, μ, F]
  -- Convert the integral convergence statement into the desired continuity of the CDF.
  have h_tendsto_cdf :
      Filter.Tendsto (fun ab : ℝ × ℝ => μ.real (R ab)) (nhds (a, b)) (nhds (μ.real (R (a, b)))) := by
    have : Filter.Tendsto (fun ab : ℝ × ℝ => μ.real (R ab)) (nhds (a, b)) (nhds (∫ z, F (a, b) z ∂μ)) :=
      (Filter.Tendsto.congr (fun ab => h_eq ab) h_tendsto_int)
    simpa [h_eq (a, b)] using this
  change Filter.Tendsto
    (fun ab : ℝ × ℝ => (bivariateGaussian ρ).real (Set.Iic ab.1 ×ˢ Set.Iic ab.2))
    (nhds (a, b)) (nhds ((bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b)))
  simpa [μ, R] using h_tendsto_cdf

/-- For `|ρ| < 1`, the bivariate Gaussian CDF is measurable, being continuous. -/
lemma bivariateGaussianCDF_measurable (ρ : ℝ) (hρ : |ρ| < 1) :
    Measurable (fun ab : ℝ × ℝ => (bivariateGaussian ρ).real (Set.Iic ab.1 ×ˢ Set.Iic ab.2)) :=
  (bivariateGaussianCDF_continuous ρ hρ).measurable

end Gaussian
