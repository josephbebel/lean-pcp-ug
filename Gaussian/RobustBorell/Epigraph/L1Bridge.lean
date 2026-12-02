import Gaussian.RobustBorell.Epigraph.Reduction
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Epigraph symmetric difference equals Gaussian `L¹` distance

This file proves the identity that relates sets to functions in Mossel–Neeman, *Robust optimality
of Gaussian noise stability*. For measurable `f, g : ℝⁿ → (0,1)` let
`E(f) = {(z,x) | z ≤ Φ⁻¹(f(x))} ⊆ ℝⁿ⁺¹` be the epigraph set. Then
`γⁿ⁺¹(E(f) △ E(g)) = ∫ |f(x) - g(x)| dγⁿ(x)`
(`gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance'`), so closeness of epigraph sets in
symmetric difference is the same as closeness of the functions in Gaussian `L¹`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "γ1" =>
  (ProbabilityTheory.gaussianReal 0 1)

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

local notation3 "γn1" =>
  (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1))

/-! ## Symmetric difference of half-lines -/

/-- `γ¹((-∞, a] △ (-∞, b]) = |Φ(a) - Φ(b)|`. -/
lemma gaussianMeasure_symmDiff_Iic_eq_abs_sub_stdNormalCDF (a b : ℝ) :
    (γ1 (symmDiff (Set.Iic a) (Set.Iic b))).toReal = |stdNormalCDF a - stdNormalCDF b| := by
  classical
  by_cases hab : a ≤ b
  · have hsd : symmDiff (Set.Iic a) (Set.Iic b) = Set.Ioc a b := by
      ext z
      simp [symmDiff, hab, and_comm]
    have hIoc :
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc a b) =
          stdNormalCDF b - stdNormalCDF a := by
      simpa [stdNormalCDF] using stdNormalCDF_Ioc a b hab
    have hab' : stdNormalCDF a ≤ stdNormalCDF b :=
      (stdNormalCDF_strictMono.monotone hab)
    have habs : |stdNormalCDF a - stdNormalCDF b| = stdNormalCDF b - stdNormalCDF a := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hab')
    simpa [MeasureTheory.Measure.real, hsd, hIoc, habs]
  · have hba : b ≤ a := le_of_not_ge hab
    have hsd : symmDiff (Set.Iic a) (Set.Iic b) = Set.Ioc b a := by
      ext z
      simp [symmDiff, hba, and_comm]
    have hIoc :
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc b a) =
          stdNormalCDF a - stdNormalCDF b := by
      simpa [stdNormalCDF] using stdNormalCDF_Ioc b a hba
    have hba' : stdNormalCDF b ≤ stdNormalCDF a :=
      (stdNormalCDF_strictMono.monotone hba)
    have habs : |stdNormalCDF a - stdNormalCDF b| = stdNormalCDF a - stdNormalCDF b :=
      abs_of_nonneg (sub_nonneg.mpr hba')
    simpa [MeasureTheory.Measure.real, hsd, hIoc, habs]

/-! ## Main identity -/

/-- For measurable `f, g` with values in `(0,1)`, the standard Gaussian measure of
`E(f) △ E(g)` in `ℝⁿ⁺¹` equals the Gaussian `L¹` distance `∫ |f - g| dγⁿ`. The proof splits
`γⁿ⁺¹ = γ¹ × γⁿ` and applies Fubini; each vertical section is
`(-∞, Φ⁻¹(f x)] △ (-∞, Φ⁻¹(g x)]`, of measure `|f x - g x|`. -/
theorem gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance'
    (f g : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (hg_strict : ∀ x, 0 < g x ∧ g x < 1) :
    gaussianMeasure' (n + 1) (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) =
      gaussianL1Distance' n f g := by
  classical
  -- Split `γⁿ⁺¹` as `γ1 × γn` via `piFinSuccAbove`.
  let e :
      (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hmp :
      MeasureTheory.MeasurePreserving e (MeasureTheory.Measure.prod γ1 γn) γn1 := by
    simpa [e, MeasureTheory.Measure.prod] using
      (MeasureTheory.measurePreserving_piFinSuccAbove (μ := fun _ : Fin (n + 1) => γ1)
        (i := (0 : Fin (n + 1)))).symm

  -- Measurability of the epigraphs (needed for indicator integrals).
  have hEf : MeasurableSet (epigraphSet (n := n) f) :=
    measurableSet_epigraphSet (n := n) (f := f) hf
  have hEg : MeasurableSet (epigraphSet (n := n) g) :=
    measurableSet_epigraphSet (n := n) (f := g) hg
  have hEsym : MeasurableSet (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) := by
    simpa [symmDiff] using (hEf.diff hEg).union (hEg.diff hEf)

  -- Convert `gaussianMeasure'` to the mean of the indicator.
  have hMean :
      gaussianMeasure' (n + 1) (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) =
        gaussianMean (n + 1)
          (gaussianIndicator (n := n + 1) (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g))) :=
    (gaussianMean_gaussianIndicator (n := n + 1)
      (A := symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) hEsym).symm

  -- Change variables along `e`.
  have hchange :
      (∫ x : Fin (n + 1) → ℝ,
          gaussianIndicator (n := n + 1)
            (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) x ∂γn1) =
        ∫ p : ℝ × (Fin n → ℝ),
          gaussianIndicator (n := n + 1)
            (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e p)
            ∂(MeasureTheory.Measure.prod γ1 γn) := by
    rw [hmp.integral_comp e.measurableEmbedding]

  -- Membership in the epigraph in split coordinates.
  have hmem_f :
      ∀ p : ℝ × (Fin n → ℝ),
        (e p ∈ epigraphSet (n := n) f) ↔ p.1 ≤ stdNormalQuantile (f p.2) := by
    intro p
    have h0 : (e p) 0 = p.1 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have ht : tail0 (n := n) (e p) = p.2 := by
      funext i
      simp [tail0, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [epigraphSet, h0, ht]

  have hmem_g :
      ∀ p : ℝ × (Fin n → ℝ),
        (e p ∈ epigraphSet (n := n) g) ↔ p.1 ≤ stdNormalQuantile (g p.2) := by
    intro p
    have h0 : (e p) 0 = p.1 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have ht : tail0 (n := n) (e p) = p.2 := by
      funext i
      simp [tail0, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [epigraphSet, h0, ht]

  -- Pointwise (in `x`): the z-section measure equals `|f x - g x|`.
  have hsection :
      ∀ x : Fin n → ℝ,
        (γ1 (symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x))))).toReal =
          |f x - g x| := by
    intro x
    have hf' := hf_strict x
    have hg' := hg_strict x
    have h1 :
        (γ1 (symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x))))).toReal =
          |stdNormalCDF (stdNormalQuantile (f x)) - stdNormalCDF (stdNormalQuantile (g x))| :=
      gaussianMeasure_symmDiff_Iic_eq_abs_sub_stdNormalCDF
        (a := stdNormalQuantile (f x)) (b := stdNormalQuantile (g x))
    have h2 : stdNormalCDF (stdNormalQuantile (f x)) = f x :=
      stdNormalQuantile_spec (f x) hf'.1 hf'.2
    have h3 : stdNormalCDF (stdNormalQuantile (g x)) = g x :=
      stdNormalQuantile_spec (g x) hg'.1 hg'.2
    simpa [h2, h3, abs_sub_comm] using h1

  -- Compute the mean by Fubini on `(γ1 × γn)`.
  have hFubini :
      (∫ p : ℝ × (Fin n → ℝ),
          gaussianIndicator (n := n + 1)
            (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e p)
          ∂(MeasureTheory.Measure.prod γ1 γn)) =
        ∫ x : Fin n → ℝ, |f x - g x| ∂γn := by
    -- Integrability by boundedness.
    have hInt :
        MeasureTheory.Integrable
          (fun p : ℝ × (Fin n → ℝ) =>
            gaussianIndicator (n := n + 1)
              (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e p))
          (MeasureTheory.Measure.prod γ1 γn) := by
      refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
      · have hmeasInd :
            Measurable (gaussianIndicator (n := n + 1)
              (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g))) :=
          measurable_gaussianIndicator (n := n + 1)
            (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) hEsym
        exact (hmeasInd.comp e.measurable).aestronglyMeasurable
      · refine Filter.Eventually.of_forall ?_
        intro p
        by_cases hp :
            e p ∈ symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g) <;>
          simp [gaussianIndicator, setIndicator', hp]
    -- Apply Fubini with swapped order (we want outer γn, inner γ1).
    have hprod :
        (∫ p : ℝ × (Fin n → ℝ),
            gaussianIndicator (n := n + 1)
              (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e p)
          ∂(MeasureTheory.Measure.prod γ1 γn)) =
          ∫ x : Fin n → ℝ,
            (∫ z : ℝ,
                gaussianIndicator (n := n + 1)
                  (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e (z, x))
              ∂γ1) ∂γn := by
      -- `integral_prod_swap` puts the `γ¹` integral inside.
      let h : (Fin n → ℝ) × ℝ → ℝ := fun q =>
        gaussianIndicator (n := n + 1)
          (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e (q.2, q.1))
      have hfh : (fun p : ℝ × (Fin n → ℝ) =>
          gaussianIndicator (n := n + 1)
            (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e p)) =
          fun p => h p.swap := by funext p; simp [h, Prod.swap]
      rw [hfh, MeasureTheory.integral_prod_swap (f := h)]
      have hgInt : MeasureTheory.Integrable h (MeasureTheory.Measure.prod γn γ1) := by
        refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
        · have hmeasInd :
              Measurable (gaussianIndicator (n := n + 1)
                (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g))) :=
            measurable_gaussianIndicator (n := n + 1)
              (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) hEsym
          have hmeasH : Measurable h := by
            simp only [h]
            exact hmeasInd.comp (e.measurable.comp (Measurable.prodMk measurable_snd measurable_fst))
          exact hmeasH.aestronglyMeasurable
        · refine Filter.Eventually.of_forall ?_
          intro q
          simp only [h]
          by_cases hq :
              e (q.2, q.1) ∈ symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g) <;>
            simp [gaussianIndicator, setIndicator', hq]
      rw [MeasureTheory.integral_prod h hgInt]
    -- Compute the inner integral.
    refine hprod.trans ?_
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    -- The integrand is exactly the indicator of a 1D symmetric difference.
    have hinner :
        (∫ z : ℝ,
            gaussianIndicator (n := n + 1)
              (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e (z, x))
          ∂γ1) = |f x - g x| := by
      -- Rewrite the indicator as `if z ∈ symmDiff (Iic qf) (Iic qg) then 1 else 0`.
      have hrew :
          (fun z : ℝ =>
              gaussianIndicator (n := n + 1)
                (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e (z, x))) =
            fun z : ℝ =>
              if z ∈ symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x)))
              then 1 else 0 := by
        funext z
        have hfz : (e (z, x) ∈ epigraphSet (n := n) f) ↔ z ≤ stdNormalQuantile (f x) := by
          simpa using (hmem_f (p := (z, x)))
        have hgz : (e (z, x) ∈ epigraphSet (n := n) g) ↔ z ≤ stdNormalQuantile (g x) := by
          simpa using (hmem_g (p := (z, x)))
        have hsym_iff :
            e (z, x) ∈ symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g) ↔
              z ∈ symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x))) := by
          constructor
          · intro hs
            simp only [Set.mem_symmDiff, Set.mem_Iic] at hs ⊢
            simp only [hfz, hgz] at hs
            exact hs
          · intro hz
            simp only [Set.mem_symmDiff, Set.mem_Iic] at hz ⊢
            simp only [hfz, hgz]
            exact hz
        by_cases hs :
            e (z, x) ∈ symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)
        · simp [gaussianIndicator, setIndicator', hs, hsym_iff.mp hs]
        · simp [gaussianIndicator, setIndicator', hs, mt hsym_iff.mpr hs]
      have hmeas :
          MeasurableSet (symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x)))) := by
        simp [symmDiff]
      have hIntIndicator :
          (∫ z : ℝ,
              (if z ∈ symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x)))
              then (1 : ℝ) else 0) ∂γ1) =
            (γ1 (symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x))))).toReal := by
        have hInd :
            (fun z : ℝ => (if z ∈ symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x)))
              then (1 : ℝ) else 0)) =
              Set.indicator (symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x))))
                (fun _ : ℝ => (1 : ℝ)) := by
          funext z
          by_cases hz : z ∈ symmDiff (Set.Iic (stdNormalQuantile (f x))) (Set.Iic (stdNormalQuantile (g x))) <;>
            simp [Set.indicator, hz]
        rw [hInd]
        simp [MeasureTheory.Measure.real]
      simpa [hrew, hIntIndicator] using hsection x
    simp [hinner]

  calc gaussianMeasure' (n + 1) (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g))
      = gaussianMean (n + 1)
          (gaussianIndicator (n := n + 1) (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g))) := hMean
    _ = ∫ x : Fin (n + 1) → ℝ,
          gaussianIndicator (n := n + 1) (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) x ∂γn1 := by
        rfl
    _ = ∫ p : ℝ × (Fin n → ℝ),
          gaussianIndicator (n := n + 1)
            (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) g)) (e p)
          ∂(MeasureTheory.Measure.prod γ1 γn) := hchange
    _ = ∫ x : Fin n → ℝ, |f x - g x| ∂γn := hFubini
    _ = gaussianL1Distance' n f g := by simp [gaussianL1Distance']

end

end Gaussian.RobustBorell
