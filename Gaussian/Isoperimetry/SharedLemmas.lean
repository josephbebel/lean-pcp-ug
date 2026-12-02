import Gaussian.Isoperimetry.ContinuityAtZero

/-!
# Integral estimates for the Bobkov argument

Small integral estimates used in the proof of Bobkov's inequality: bounding an integral by a
pointwise bound, the `L¹` bound on differences of Gaussian means, the range `[0, 1]` of the
Gaussian mean of a `[0, 1]`-valued function, additivity of three integrals, and positivity of
the Gaussian measure of a sup-norm ball.
-/

namespace Gaussian

open _root_.MeasureTheory Real

private lemma abs_add_le (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  simpa [Real.norm_eq_abs] using (norm_add_le a b)

lemma bobkov_integral_norm_le_const_of_forall
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {u : α → ℝ} (hu_int : Integrable u μ) {c : ℝ}
    (hbound : ∀ x, ‖u x‖ ≤ c) :
    ∫ x, ‖u x‖ ∂μ ≤ c := by
  have hmono :
      (∫ x, ‖u x‖ ∂μ) ≤ ∫ _x, (c : ℝ) ∂μ :=
    integral_mono hu_int.norm (integrable_const c) hbound
  simpa [integral_const, MeasureTheory.probReal_univ] using hmono

lemma bobkov_gaussianMean_norm_sub_le_l1 {n : ℕ}
    (f g : (Fin n → ℝ) → ℝ)
    (hf_int : Integrable f (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int : Integrable g (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    ‖gaussianMean n f - gaussianMean n g‖ ≤
      ∫ x, ‖f x - g x‖ ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hsub :
      Integrable (fun x => f x - g x) μn := hf_int.sub hg_int
  have hmean_sub :
      gaussianMean n f - gaussianMean n g =
        ∫ x, (f x - g x) ∂μn := by
    simp [Gaussian.gaussianMean, _root_.gaussianMean, μn, integral_sub hf_int hg_int]
  calc
    ‖gaussianMean n f - gaussianMean n g‖
        = ‖∫ x, (f x - g x) ∂μn‖ := by
            rw [hmean_sub]
    _ ≤ ∫ x, ‖f x - g x‖ ∂μn := norm_integral_le_integral_norm _

lemma bobkov_gaussianMean_mem_Icc_of_measurable_range01 {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ gaussianMean n f ∧ gaussianMean n f ≤ 1 := by
  let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hf_int : Integrable f μn := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    have hx := hf_range01 x
    have : |f x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    simpa [Real.norm_eq_abs] using this
  have hnonneg : 0 ≤ gaussianMean n f := by
    simp [gaussianMean]
    exact integral_nonneg (fun x => (hf_range01 x).1)
  have hle : gaussianMean n f ≤ 1 := by
    have hmono :
        ∫ x, f x ∂μn ≤ ∫ _x, (1 : ℝ) ∂μn :=
      integral_mono hf_int (integrable_const 1) (fun x => (hf_range01 x).2)
    change (∫ x, f x ∂μn) ≤ 1
    simpa [integral_const, MeasureTheory.probReal_univ] using hmono
  exact ⟨hnonneg, hle⟩

lemma bobkov_integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A B C : α → ℝ)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    (∫ x, A x + B x + C x ∂μ) = ((∫ x, A x ∂μ) + (∫ x, B x ∂μ)) + (∫ x, C x ∂μ) := by
  have hAB : Integrable (fun x => A x + B x) μ := hA.add hB
  calc
    (∫ x, A x + B x + C x ∂μ) = (∫ x, A x + B x ∂μ) + (∫ x, C x ∂μ) := by
      simpa using (integral_add hAB hC)
    _ = ((∫ x, A x ∂μ) + (∫ x, B x ∂μ)) + (∫ x, C x ∂μ) := by
      rw [integral_add hA hB]

lemma bobkov_gaussianPi_real_ball_norm_lt_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real
      {w : Fin n → ℝ | ‖w‖ < r} := by
  have hopen : IsOpen {w : Fin n → ℝ | ‖w‖ < r} := isOpen_lt continuous_norm continuous_const
  have hnonempty : (0 : Fin n → ℝ) ∈ {w : Fin n → ℝ | ‖w‖ < r} := by
    have h0 : ‖(0 : Fin n → ℝ)‖ = (0 : ℝ) := by simp
    simpa [h0] using hr
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hgauss_openPos : Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  have : ∀ i : Fin n, Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) := fun _ => hgauss_openPos
  have hpi_openPos : Measure.IsOpenPosMeasure (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    Measure.pi.isOpenPosMeasure _
  have hball_pos : (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
      {w : Fin n → ℝ | ‖w‖ < r} ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos _ hopen ⟨0, hnonempty⟩
  exact ENNReal.toReal_pos hball_pos (MeasureTheory.measure_ne_top _ _)

end Gaussian
