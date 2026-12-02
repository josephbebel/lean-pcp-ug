import Mathlib

/-!
# The tilt parameter: a zero of `α ↦ ∫ min (f, q_α) · u`

The real-variable step of `Gaussian.Anticoncentration.KLS.TiltCut`. For
`q_α τ = A e^{α (τ - x₀)}` the function `Ψ α = ∫ min (f τ) (q_α τ) · u τ dτ` is continuous with
limits `∫_{τ > x₀} f u` at `+∞` and `∫_{τ < x₀} f u` at `-∞`; if the total `∫ f u` vanishes and
`∫_{τ > x₀} f u ≠ 0`, the two limits have opposite signs and the intermediate value theorem gives
a zero (`TiltSetup.exists_tilt_zero`).
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Set Filter Topology

noncomputable section

/-- The truncation `min (f τ) (A e^{α (τ - x₀)})` of `f` by an exponential. -/
def tiltMin (f : ℝ → ℝ) (A x₀ α τ : ℝ) : ℝ := min (f τ) (A * Real.exp (α * (τ - x₀)))

theorem tiltMin_nonneg {f : ℝ → ℝ} (f0 : ∀ x, 0 ≤ f x) {A : ℝ} (hA : 0 ≤ A) (x₀ α τ : ℝ) :
    0 ≤ tiltMin f A x₀ α τ :=
  le_min (f0 τ) (by positivity)

theorem tiltMin_le {f : ℝ → ℝ} (A x₀ α τ : ℝ) : tiltMin f A x₀ α τ ≤ f τ := min_le_left _ _

theorem tendsto_tiltMin_atTop_pos {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) (x₀ τ : ℝ) (hτ : x₀ < τ) :
    Tendsto (fun α => tiltMin f A x₀ α τ) atTop (𝓝 (f τ)) := by
  have h1 : Tendsto (fun α : ℝ => α * (τ - x₀)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  have h2 : Tendsto (fun α : ℝ => A * Real.exp (α * (τ - x₀))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp h1).const_mul_atTop hA
  have h3 : ∀ᶠ α in atTop, f τ ≤ A * Real.exp (α * (τ - x₀)) := h2.eventually_ge_atTop _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h3] with α hα
  simp [tiltMin, min_eq_left hα]

theorem tendsto_tiltMin_atTop_neg {f : ℝ → ℝ} (f0 : ∀ x, 0 ≤ f x) {A : ℝ} (hA : 0 < A)
    (x₀ τ : ℝ) (hτ : τ < x₀) : Tendsto (fun α => tiltMin f A x₀ α τ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun α : ℝ => α * (τ - x₀)) atTop atBot :=
    tendsto_id.atTop_mul_const_of_neg (by linarith)
  have h2 : Tendsto (fun α : ℝ => A * Real.exp (α * (τ - x₀))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A
  refine squeeze_zero (fun α => tiltMin_nonneg f0 hA.le x₀ α τ) (fun α => min_le_right _ _) h2

theorem tendsto_tiltMin_atBot_neg {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) (x₀ τ : ℝ) (hτ : τ < x₀) :
    Tendsto (fun α => tiltMin f A x₀ α τ) atBot (𝓝 (f τ)) := by
  have h1 : Tendsto (fun α : ℝ => α * (τ - x₀)) atBot atTop :=
    tendsto_id.atBot_mul_const_of_neg (by linarith)
  have h2 : Tendsto (fun α : ℝ => A * Real.exp (α * (τ - x₀))) atBot atTop :=
    (Real.tendsto_exp_atTop.comp h1).const_mul_atTop hA
  have h3 : ∀ᶠ α in atBot, f τ ≤ A * Real.exp (α * (τ - x₀)) := h2.eventually_ge_atTop _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h3] with α hα
  simp [tiltMin, min_eq_left hα]

theorem tendsto_tiltMin_atBot_pos {f : ℝ → ℝ} (f0 : ∀ x, 0 ≤ f x) {A : ℝ} (hA : 0 < A)
    (x₀ τ : ℝ) (hτ : x₀ < τ) : Tendsto (fun α => tiltMin f A x₀ α τ) atBot (𝓝 0) := by
  have h1 : Tendsto (fun α : ℝ => α * (τ - x₀)) atBot atBot :=
    tendsto_id.atBot_mul_const (by linarith)
  have h2 : Tendsto (fun α : ℝ => A * Real.exp (α * (τ - x₀))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A
  refine squeeze_zero (fun α => tiltMin_nonneg f0 hA.le x₀ α τ) (fun α => min_le_right _ _) h2

theorem integral_Iio_of_total {F : ℝ → ℝ} (hF : Integrable F) (htot : ∫ τ, F τ = 0) (x₀ : ℝ) :
    (∫ τ in Iio x₀, F τ) = -∫ τ in Ioi x₀, F τ := by
  have h1 := integral_add_compl (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := x₀)) hF
  rw [compl_Ioi, htot] at h1
  have h2 : (∫ τ in Iic x₀, F τ) = ∫ τ in Iio x₀, F τ :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [h2] at h1
  linarith

theorem integral_Iic_of_total {F : ℝ → ℝ} (hF : Integrable F) (htot : ∫ τ, F τ = 0) (x₀ : ℝ) :
    (∫ τ in Iic x₀, F τ) = -∫ τ in Ioi x₀, F τ := by
  rw [← integral_Iio_of_total hF htot x₀]
  exact setIntegral_congr_set Iio_ae_eq_Iic.symm

/-- The standing hypotheses on the density `f` and the integrand `u`: `f` is measurable,
integrable, nonnegative and zero outside `(a, b)`, `u` is continuous, and `A > 0`. -/
structure TiltSetup (f u : ℝ → ℝ) (a b A : ℝ) : Prop where
  fm : Measurable f
  fi : Integrable f
  f0 : ∀ x, 0 ≤ f x
  fz : ∀ x, x ∉ Ioo a b → f x = 0
  uc : Continuous u
  hA : 0 < A

theorem TiltSetup.measurable_tilt {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) (x₀ α : ℝ) :
    Measurable fun τ => tiltMin f A x₀ α τ * u τ := by
  have := h.fm
  have := h.uc
  unfold tiltMin
  fun_prop

theorem TiltSetup.exists_bound_u {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ, f τ * ‖u τ‖ ≤ M * f τ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    h.uc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun τ => ?_⟩
  by_cases hτ : τ ∈ Ioo a b
  · have h2 : ‖u τ‖ ≤ max C 0 := (hC τ (Ioo_subset_Icc_self hτ)).trans (le_max_left _ _)
    calc f τ * ‖u τ‖ ≤ f τ * max C 0 := mul_le_mul_of_nonneg_left h2 (h.f0 τ)
      _ = max C 0 * f τ := mul_comm _ _
  · simp [h.fz τ hτ]

theorem TiltSetup.exists_bound {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x₀ α τ, ‖tiltMin f A x₀ α τ * u τ‖ ≤ M * f τ := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound_u
  refine ⟨M, hM0, fun x₀ α τ => ?_⟩
  rw [norm_mul, Real.norm_of_nonneg (tiltMin_nonneg h.f0 h.hA.le x₀ α τ)]
  exact (mul_le_mul_of_nonneg_right (tiltMin_le A x₀ α τ) (norm_nonneg _)).trans (hM τ)

theorem TiltSetup.integrable_mul {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) :
    Integrable (fun τ => f τ * u τ) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound_u
  refine (h.fi.const_mul M).mono' (h.fi.aestronglyMeasurable.mul h.uc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (h.f0 τ)]
  exact hM τ

theorem TiltSetup.continuous_psi {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) (x₀ : ℝ) :
    Continuous fun α => ∫ τ, tiltMin f A x₀ α τ * u τ := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  refine continuous_of_dominated (bound := fun τ => M * f τ) (fun α => ?_) (fun α => ?_) ?_ ?_
  · exact (h.measurable_tilt x₀ α).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun τ => hM x₀ α τ
  · exact h.fi.const_mul M
  · refine Filter.Eventually.of_forall fun τ => ?_
    have := h.uc
    unfold tiltMin
    fun_prop

theorem TiltSetup.tendsto_psi_atTop {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) (x₀ : ℝ) :
    Tendsto (fun α => ∫ τ, tiltMin f A x₀ α τ * u τ) atTop
      (𝓝 (∫ τ in Ioi x₀, f τ * u τ)) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hlim : ∫ τ in Ioi x₀, f τ * u τ = ∫ τ, (Ioi x₀).indicator (fun τ => f τ * u τ) τ := by
    rw [integral_indicator measurableSet_Ioi]
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun τ => M * f τ) ?_ ?_
    (h.fi.const_mul M) ?_
  · exact Filter.Eventually.of_forall fun α => (h.measurable_tilt x₀ α).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun α => Filter.Eventually.of_forall fun τ => hM x₀ α τ
  · have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ x₀ := by
      rw [ae_iff]; simp
    filter_upwards [hne] with τ hτ
    rcases lt_or_gt_of_ne hτ with hlt | hgt
    · have h0 := tendsto_tiltMin_atTop_neg h.f0 h.hA x₀ τ hlt
      have : (Ioi x₀).indicator (fun τ => f τ * u τ) τ = 0 := by
        simp [indicator, not_lt.2 hlt.le]
      rw [this]
      simpa using h0.mul_const (u τ)
    · have h0 := tendsto_tiltMin_atTop_pos (f := f) h.hA x₀ τ hgt
      have : (Ioi x₀).indicator (fun τ => f τ * u τ) τ = f τ * u τ := by
        simp [indicator, hgt]
      rw [this]
      exact h0.mul_const (u τ)

theorem TiltSetup.tendsto_psi_atBot {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) (x₀ : ℝ) :
    Tendsto (fun α => ∫ τ, tiltMin f A x₀ α τ * u τ) atBot
      (𝓝 (∫ τ in Iio x₀, f τ * u τ)) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hlim : ∫ τ in Iio x₀, f τ * u τ = ∫ τ, (Iio x₀).indicator (fun τ => f τ * u τ) τ := by
    rw [integral_indicator measurableSet_Iio]
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun τ => M * f τ) ?_ ?_
    (h.fi.const_mul M) ?_
  · exact Filter.Eventually.of_forall fun α => (h.measurable_tilt x₀ α).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun α => Filter.Eventually.of_forall fun τ => hM x₀ α τ
  · have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ x₀ := by
      rw [ae_iff]; simp
    filter_upwards [hne] with τ hτ
    rcases lt_or_gt_of_ne hτ with hlt | hgt
    · have h0 := tendsto_tiltMin_atBot_neg (f := f) h.hA x₀ τ hlt
      have : (Iio x₀).indicator (fun τ => f τ * u τ) τ = f τ * u τ := by
        simp [indicator, hlt]
      rw [this]
      exact h0.mul_const (u τ)
    · have h0 := tendsto_tiltMin_atBot_pos h.f0 h.hA x₀ τ hgt
      have : (Iio x₀).indicator (fun τ => f τ * u τ) τ = 0 := by
        simp [indicator, not_lt.2 hgt.le]
      rw [this]
      simpa using h0.mul_const (u τ)

/-- If `∫ f u = 0` and `∫_{τ > x₀} f u ≠ 0`, there is `α` with
`∫ min (f, A e^{α (τ - x₀)}) u = 0`. -/
theorem TiltSetup.exists_tilt_zero {f u : ℝ → ℝ} {a b A : ℝ} (h : TiltSetup f u a b A) (x₀ : ℝ)
    (htot : ∫ τ, f τ * u τ = 0) (hΦ : (∫ τ in Ioi x₀, f τ * u τ) ≠ 0) :
    ∃ α, ∫ τ, tiltMin f A x₀ α τ * u τ = 0 := by
  set Φ := ∫ τ in Ioi x₀, f τ * u τ with hΦdef
  have hsplit : (∫ τ in Iio x₀, f τ * u τ) = -Φ :=
    integral_Iio_of_total h.integrable_mul htot x₀
  have hc := h.continuous_psi x₀
  have hT := h.tendsto_psi_atTop x₀
  have hB := h.tendsto_psi_atBot x₀
  rw [hsplit] at hB
  rcases lt_or_gt_of_ne hΦ with hneg | hpos
  · obtain ⟨α₁, hα₁⟩ := (hT.eventually (gt_mem_nhds hneg)).exists
    obtain ⟨α₂, hα₂⟩ := (hB.eventually (lt_mem_nhds (neg_pos.2 hneg))).exists
    obtain ⟨α, hα⟩ := intermediate_value_univ α₁ α₂ hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hα₁.le, hα₂.le⟩)
    exact ⟨α, hα⟩
  · obtain ⟨α₁, hα₁⟩ := (hT.eventually (lt_mem_nhds hpos)).exists
    obtain ⟨α₂, hα₂⟩ := (hB.eventually (gt_mem_nhds (neg_neg_of_pos hpos))).exists
    obtain ⟨α, hα⟩ := intermediate_value_univ α₂ α₁ hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hα₂.le, hα₁.le⟩)
    exact ⟨α, hα⟩

end

end CarberyWright
end
end Gaussian
