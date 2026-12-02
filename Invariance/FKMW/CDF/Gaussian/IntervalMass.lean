import Invariance.FKMW.CDF.Bridge
open Finset

/-!
# Gaussian CDF gaps and interval mass

The reduction, for the CDF-distance corollary (Corollary 5.11 of Filmus, Kindler, Mossel and
Wimmer, *Invariance principle on the slice*), from the increase of the Gaussian-endpoint CDF over
an interval to the Gaussian probability of that interval: the CDF bound follows from any bound on
the `𝒢_p`-probability that `harmonicExtension f` lies in an interval of width `η`
(`cor_cdf_distance_gaussian_explicit_of_interval_bound`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Indicator of the interval `(σ, σ + η]`. -/
def intervalIndicator (σ η : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioc σ (σ + η)) (fun _ : ℝ => (1 : ℝ))

lemma intervalIndicator_nonneg (σ η x : ℝ) : 0 ≤ intervalIndicator σ η x := by
  by_cases hx : x ∈ Set.Ioc σ (σ + η)
  · simp [intervalIndicator, hx]
  · simp [intervalIndicator, hx]

lemma intervalIndicator_le_one (σ η x : ℝ) : intervalIndicator σ η x ≤ 1 := by
  by_cases hx : x ∈ Set.Ioc σ (σ + η)
  · simp [intervalIndicator, hx]
  · simp [intervalIndicator, hx]

lemma measurable_intervalIndicator (σ η : ℝ) : Measurable (intervalIndicator σ η) := by
  simpa [intervalIndicator] using (measurable_const.indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc σ (σ + η))))

lemma cdfIndicator_succ_le_add_intervalIndicator (σ η x : ℝ) (hη_nonneg : 0 ≤ η) :
    cdfIndicator (σ + η) x ≤ cdfIndicator σ x + intervalIndicator σ η x := by
  by_cases hσ : x ≤ σ
  · have hση : x ≤ σ + η := le_trans hσ (le_add_of_nonneg_right hη_nonneg)
    have hxnot : x ∉ Set.Ioc σ (σ + η) := by
      intro hxmem
      exact (not_lt_of_ge hσ) hxmem.1
    simp [cdfIndicator, intervalIndicator, hσ, hση, hxnot]
  · by_cases hση : x ≤ σ + η
    · have hxmem : x ∈ Set.Ioc σ (σ + η) := by
        refine ⟨?_, hση⟩
        exact lt_of_not_ge hσ
      simp [cdfIndicator, intervalIndicator, hσ, hση, hxmem]
    · have hxnot : x ∉ Set.Ioc σ (σ + η) := by
        intro hxmem
        exact hση hxmem.2
      simp [cdfIndicator, intervalIndicator, hσ, hση, hxnot]

/-- Monotonicity of `gaussianMeanP` for measurable, uniformly bounded functions. -/
lemma gaussianMeanP_le_of_forall_le_of_abs_le_const
    {n : ℕ} {p C : ℝ}
    {f g : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hfg : ∀ x, f x ≤ g x)
    (hf_bound : ∀ x, |f x| ≤ C)
    (hg_bound : ∀ x, |g x| ≤ C) :
    gaussianMeanP n p f ≤ gaussianMeanP n p g := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsFiniteMeasure γn := by
    dsimp [γn]
    infer_instance
  have hf_int :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ => f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ C ?_
    · have hmeasAffine : Measurable (fun z : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * z i) := by
        fun_prop
      exact (hf_meas.comp hmeasAffine).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro z
      have hz := hf_bound (fun i => p + Real.sqrt (p * (1 - p)) * z i)
      simpa [Real.norm_eq_abs] using hz
  have hg_int :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ => g (fun i => p + Real.sqrt (p * (1 - p)) * z i)) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ C ?_
    · have hmeasAffine : Measurable (fun z : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * z i) := by
        fun_prop
      exact (hg_meas.comp hmeasAffine).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro z
      have hz := hg_bound (fun i => p + Real.sqrt (p * (1 - p)) * z i)
      simpa [Real.norm_eq_abs] using hz
  unfold gaussianMeanP Gaussian.gaussianMean
  refine MeasureTheory.integral_mono_ae hf_int hg_int ?_
  refine Filter.Eventually.of_forall ?_
  intro z
  exact hfg (fun i => p + Real.sqrt (p * (1 - p)) * z i)

/-- The Gaussian-endpoint CDF of `f` increases from `σ` to `σ + η` by at most the
`𝒢_p`-probability that the harmonic extension of `f` lies in `(σ, σ + η]`. -/
lemma gaussian_endpoint_cdf_gap_le_intervalIndicatorMean
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (p σ η : ℝ) (hη_nonneg : 0 ≤ η) :
    endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ + η))
      ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ) +
          gaussianMeanP n p (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x)) := by
  unfold endpointMean
  have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
    MultilinearPoly.harmonicExtension_continuous f
  have hmeas_cdfσ :
      Measurable (fun x : Fin n → ℝ => cdfIndicator σ (harmonicExtension (n := n) (r := r) f x)) :=
    (measurable_cdfIndicator σ).comp hcontHE.measurable
  have hmeas_cdfση :
      Measurable (fun x : Fin n → ℝ => cdfIndicator (σ + η) (harmonicExtension (n := n) (r := r) f x)) :=
    (measurable_cdfIndicator (σ + η)).comp hcontHE.measurable
  have hmeas_int :
      Measurable (fun x : Fin n → ℝ => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x)) :=
    (measurable_intervalIndicator σ η).comp hcontHE.measurable
  have hmono :
      gaussianMeanP n p
          (fun x => cdfIndicator (σ + η) (harmonicExtension (n := n) (r := r) f x))
        ≤
      gaussianMeanP n p
          (fun x =>
            cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) +
              intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x)) := by
    apply gaussianMeanP_le_of_forall_le_of_abs_le_const (n := n) (p := p) (C := 2)
    · exact hmeas_cdfση
    · exact hmeas_cdfσ.add hmeas_int
    · intro x
      exact cdfIndicator_succ_le_add_intervalIndicator σ η
        (harmonicExtension (n := n) (r := r) f x) hη_nonneg
    · intro x
      have hnonneg : 0 ≤ cdfIndicator (σ + η) (harmonicExtension (n := n) (r := r) f x) :=
        cdfIndicator_nonneg _ _
      have hone : cdfIndicator (σ + η) (harmonicExtension (n := n) (r := r) f x) ≤ 1 :=
        cdfIndicator_le_one _ _
      rw [abs_of_nonneg hnonneg]
      exact le_trans hone (by norm_num)
    · intro x
      have h1nonneg : 0 ≤ cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) :=
        cdfIndicator_nonneg _ _
      have h1one : cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) ≤ 1 :=
        cdfIndicator_le_one _ _
      have h2nonneg : 0 ≤ intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x) :=
        intervalIndicator_nonneg _ _ _
      have h2one : intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x) ≤ 1 :=
        intervalIndicator_le_one _ _ _
      rw [abs_of_nonneg (add_nonneg h1nonneg h2nonneg)]
      have hsum :
          cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) +
              intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x) ≤
            1 + 1 :=
        add_le_add h1one h2one
      simpa using le_trans hsum (by norm_num : (1 : ℝ) + 1 ≤ 2)
  calc
    gaussianMeanP n p
        (fun x => cdfIndicator (σ + η) (harmonicExtension (n := n) (r := r) f x))
      ≤
        gaussianMeanP n p
          (fun x =>
            cdfIndicator σ (harmonicExtension (n := n) (r := r) f x) +
              intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x)) := hmono
    _ =
        gaussianMeanP n p (fun x => cdfIndicator σ (harmonicExtension (n := n) (r := r) f x)) +
          gaussianMeanP n p (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x)) := by
            unfold gaussianMeanP Gaussian.gaussianMean
            let μ : MeasureTheory.Measure (Fin n → ℝ) :=
              MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
            have hInt1 :
                MeasureTheory.Integrable
                  (fun z : Fin n → ℝ =>
                    cdfIndicator σ
                      (harmonicExtension (n := n) (r := r) f
                        (fun i => p + Real.sqrt (p * (1 - p)) * z i))) μ := by
              refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
              · have hmeasAffine : Measurable (fun z : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * z i) := by
                  fun_prop
                exact (hmeas_cdfσ.comp hmeasAffine).aestronglyMeasurable
              · refine Filter.Eventually.of_forall ?_
                intro z
                have hnonneg :
                    0 ≤ cdfIndicator σ
                      (harmonicExtension (n := n) (r := r) f
                        (fun i => p + Real.sqrt (p * (1 - p)) * z i)) :=
                  cdfIndicator_nonneg _ _
                have hone :
                    cdfIndicator σ
                      (harmonicExtension (n := n) (r := r) f
                        (fun i => p + Real.sqrt (p * (1 - p)) * z i)) ≤ 1 :=
                  cdfIndicator_le_one _ _
                simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hone
            have hInt2 :
                MeasureTheory.Integrable
                  (fun z : Fin n → ℝ =>
                    intervalIndicator σ η
                      (harmonicExtension (n := n) (r := r) f
                        (fun i => p + Real.sqrt (p * (1 - p)) * z i))) μ := by
              refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
              · have hmeasAffine : Measurable (fun z : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * z i) := by
                  fun_prop
                exact (hmeas_int.comp hmeasAffine).aestronglyMeasurable
              · refine Filter.Eventually.of_forall ?_
                intro z
                have hnonneg :
                    0 ≤ intervalIndicator σ η
                      (harmonicExtension (n := n) (r := r) f
                        (fun i => p + Real.sqrt (p * (1 - p)) * z i)) :=
                  intervalIndicator_nonneg _ _ _
                have hone :
                    intervalIndicator σ η
                      (harmonicExtension (n := n) (r := r) f
                        (fun i => p + Real.sqrt (p * (1 - p)) * z i)) ≤ 1 :=
                  intervalIndicator_le_one _ _ _
                simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hone
            simpa [μ] using MeasureTheory.integral_add hInt1 hInt2

/-- Gaussian-endpoint CDF bound from an interval-mass bound. Under the hypotheses of the
Lévy-distance corollary with accuracy `η`, if the harmonic extension of `f` lies in each interval
`(σ, σ + η]` with `𝒢_p`-probability at most `A`, then the CDFs of `f` under the slice measure and
under `𝒢_p` differ by at most `A + η` everywhere. -/
theorem cor_cdf_distance_gaussian_explicit_of_interval_bound
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τslice : ℝ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hτ : τslice ≤ (levyXp p) ^ (-(d : ℝ)) * η ^ (240 : ℝ))
    (hn : (levyXp p) ^ (d : ℝ) / η ^ (240 : ℝ) ≤ (n : ℝ))
    (A : ℝ) (hA_nonneg : 0 ≤ A)
    (hinterval :
      ∀ σ : ℝ,
        gaussianMeanP n p
          (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x)) ≤ A) :
    ∀ σ : ℝ,
      |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ)| ≤ A + η := by
  apply cor_cdf_distance_gaussian_explicit_of_anticoncentration
    (n := n) (r := r)
    (hrn := hrn) (hn_pos := hn_pos)
    (f := f)
    (d := d) (hd := hd) (hdeg := hdeg)
    (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
    (τslice := τslice)
    (hVar := hVar) (h_low_influence := h_low_influence)
    (η := η) (hη_pos := hη_pos) (hη_lt_half := hη_lt_half)
    (hτ := hτ) (hn := hn)
    (A := A) (hA_nonneg := hA_nonneg)
  intro σ
  calc
    endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ + η))
      ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ) +
          gaussianMeanP n p
            (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x)) :=
        gaussian_endpoint_cdf_gap_le_intervalIndicatorMean (f := f) (p := p) (σ := σ) (η := η)
          (le_of_lt hη_pos)
    _ ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ) + A := by
          gcongr
          exact hinterval σ

end

end

end

end Invariance.FKMW
