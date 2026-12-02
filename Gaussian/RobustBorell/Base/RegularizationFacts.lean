import Gaussian.Measure.L1Distance
import Gaussian.Measure.Mean

/-!
# Range and mean facts for regularized functions

The robust Borell proof replaces `f` by a continuous regularization with values in
`[ε0, 1 - ε0]` and mean `ε0 + (1 - 2ε0) μ`. This file records the consequences used afterwards:

* a uniform interior bound gives measurability, a `[0,1]` range bound and a strict `(0,1)` range
  bound;
* an `L¹` bound `∫ ‖g - f‖ ≤ η` is a bound on `gaussianL1Distance' n f g`;
* the mean `ε0 + (1 - 2ε0) * (1/2)` equals `1/2`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- Values in `[ε, 1 - ε]` with `ε > 0` lie in `[0,1]`. -/
lemma range01_of_uniformInterior
    {α : Type*} (ε : ℝ) (hε : 0 < ε) (f : α → ℝ)
    (hf_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  intro x
  have hx := hf_interior x
  constructor
  · exact le_trans (le_of_lt hε) hx.1
  · have : 1 - ε ≤ (1 : ℝ) := by linarith [le_of_lt hε]
    exact le_trans hx.2 this

/-- An `L¹` bound `∫ ‖g - f‖ dγ ≤ η` gives `gaussianL1Distance' n f g ≤ η`. -/
lemma gaussianL1Distance'_le_of_integral_norm_sub_le
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) {η : ℝ}
    (hL1 : ∫ x, ‖g x - f x‖ ∂(MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ≤ η) :
    gaussianL1Distance' n f g ≤ η := by
  simpa [gaussianL1Distance', Real.norm_eq_abs, abs_sub_comm] using hL1

/-- A continuous `f` with values in `[ε0, 1 - ε0]` (`ε0 > 0`) is measurable, `[0,1]`-valued and
`(0,1)`-valued. -/
lemma regularized_range_strict_data
    {n : ℕ} (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_cont : Continuous f)
    (hf_interior : ∀ x : Fin n → ℝ, ε0 ≤ f x ∧ f x ≤ 1 - ε0) :
    Measurable f ∧
      (∀ x : Fin n → ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x : Fin n → ℝ, 0 < f x ∧ f x < 1) := by
  refine ⟨hf_cont.measurable, range01_of_uniformInterior ε0 hε0 f hf_interior, ?_⟩
  intro x
  have hx := hf_interior x
  refine ⟨lt_of_lt_of_le hε0 hx.1, ?_⟩
  have hlt : (1 - ε0 : ℝ) < 1 := by linarith [hε0]
  exact lt_of_le_of_lt hx.2 hlt

/-- The mean `ε0 + (1 - 2ε0) * (1/2)` equals `1/2`. -/
lemma gaussianMean_eq_half_of_regularized_mean
    (n : ℕ) (ε0 : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_mean :
      gaussianMean n f = ε0 + (1 - 2 * ε0) * (1 / 2 : ℝ)) :
    gaussianMean n f = (1 / 2 : ℝ) := by
  calc
    gaussianMean n f = ε0 + (1 - 2 * ε0) * (1 / 2 : ℝ) := hf_mean
    _ = (1 / 2 : ℝ) := by ring

lemma gaussianMean_eq_of_regularized_mean
    (n : ℕ) (ε0 μ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_mean :
      gaussianMean n f = ε0 + (1 - 2 * ε0) * μ) :
    gaussianMean n f = ε0 + (1 - 2 * ε0) * μ := hf_mean

/-- A continuous `f` with values in `[ε0, 1 - ε0]` (`ε0 > 0`) and mean
`ε0 + (1 - 2ε0) * (1/2)` is measurable, `[0,1]`-valued, `(0,1)`-valued, and has mean `1/2`. -/
lemma regularized_route2_data
    (n : ℕ) (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_cont : Continuous f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (hf_mean :
      gaussianMean n f = ε0 + (1 - 2 * ε0) * (1 / 2 : ℝ)) :
    Measurable f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, 0 < f x ∧ f x < 1) ∧
      gaussianMean n f = (1 / 2 : ℝ) := by
  obtain ⟨hf_meas, hf_range, hf_strict⟩ :=
    regularized_range_strict_data ε0 hε0 f hf_cont hf_interior
  exact ⟨hf_meas, hf_range, hf_strict,
    gaussianMean_eq_half_of_regularized_mean n ε0 f hf_mean⟩

/-- A continuous `f` with values in `[ε0, 1 - ε0]` (`ε0 > 0`) and mean `ε0 + (1 - 2ε0) μ` is
measurable, `[0,1]`-valued, `(0,1)`-valued, and has that mean. -/
lemma regularized_route2_data_of_mean
    (n : ℕ) (ε0 μ : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_cont : Continuous f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (hf_mean :
      gaussianMean n f = ε0 + (1 - 2 * ε0) * μ) :
    Measurable f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, 0 < f x ∧ f x < 1) ∧
      gaussianMean n f = ε0 + (1 - 2 * ε0) * μ := by
  obtain ⟨hf_meas, hf_range, hf_strict⟩ :=
    regularized_range_strict_data ε0 hε0 f hf_cont hf_interior
  exact ⟨hf_meas, hf_range, hf_strict,
    gaussianMean_eq_of_regularized_mean n ε0 μ f hf_mean⟩

end
