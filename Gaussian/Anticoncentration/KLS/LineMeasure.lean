import Mathlib
import Gaussian.Anticoncentration.KLS.Defs

/-!
# Measures `(f dτ).map (lineMap p v)` carried by a line

Integration formulas, additivity, scalar multiples, and recovery of the density from the measure.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Set

noncomputable section

/-- The measure on `ℝ` with density `f`. -/
def dens (f : ℝ → ℝ) : Measure ℝ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))

/-- The measure `(f dτ).map (lineMap p v)` on `ℝⁿ`. -/
def lineMeas {n : ℕ} (p v : Fin n → ℝ) (f : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  (dens f).map (lineMap p v)

theorem continuous_lineMap {n : ℕ} (p v : Fin n → ℝ) : Continuous (lineMap p v) := by
  unfold lineMap
  fun_prop

theorem measurable_lineMap {n : ℕ} (p v : Fin n → ℝ) : Measurable (lineMap p v) :=
  (continuous_lineMap p v).measurable

theorem dens_apply {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    dens f S = ∫⁻ x in S, ENNReal.ofReal (f x) := by
  unfold dens
  rw [withDensity_apply _ hS]

theorem dens_univ {f : ℝ → ℝ} : dens f univ = ∫⁻ x, ENNReal.ofReal (f x) := by
  unfold dens
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem dens_singleton (f : ℝ → ℝ) (x : ℝ) : dens f {x} = 0 :=
  withDensity_absolutelyContinuous _ _ (by simp)

theorem lineMeas_apply {n : ℕ} (p v : Fin n → ℝ) (f : ℝ → ℝ) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) : lineMeas p v f S = dens f (lineMap p v ⁻¹' S) := by
  unfold lineMeas
  rw [Measure.map_apply (measurable_lineMap p v) hS]

theorem integral_lineMeas {n : ℕ} (p v : Fin n → ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (f0 : ∀ x, 0 ≤ f x) {G : (Fin n → ℝ) → ℝ} (hG : Continuous G) :
    ∫ x, G x ∂(lineMeas p v f) = ∫ τ, f τ * G (lineMap p v τ) := by
  unfold lineMeas
  rw [integral_map (measurable_lineMap p v).aemeasurable hG.aestronglyMeasurable]
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp [ENNReal.toReal_ofReal (f0 τ)]

theorem setIntegral_lineMeas {n : ℕ} (p v : Fin n → ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (f0 : ∀ x, 0 ≤ f x) {G : (Fin n → ℝ) → ℝ} (hG : Continuous G) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) :
    ∫ x in S, G x ∂(lineMeas p v f) = ∫ τ in lineMap p v ⁻¹' S, f τ * G (lineMap p v τ) := by
  unfold lineMeas
  rw [setIntegral_map hS hG.aestronglyMeasurable (measurable_lineMap p v).aemeasurable]
  unfold dens
  rw [restrict_withDensity (measurable_lineMap p v hS)]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp [ENNReal.toReal_ofReal (f0 τ)]

theorem lineMeas_add {n : ℕ} (p v : Fin n → ℝ) {f₁ f₂ : ℝ → ℝ} (h₁ : Measurable f₁)
    (f₁0 : ∀ x, 0 ≤ f₁ x) (f₂0 : ∀ x, 0 ≤ f₂ x) :
    lineMeas p v (fun x => f₁ x + f₂ x) = lineMeas p v f₁ + lineMeas p v f₂ := by
  unfold lineMeas dens
  have : (fun x => ENNReal.ofReal (f₁ x + f₂ x)) =
      (fun x => ENNReal.ofReal (f₁ x)) + (fun x => ENNReal.ofReal (f₂ x)) := by
    funext x
    simp [ENNReal.ofReal_add (f₁0 x) (f₂0 x)]
  rw [this, withDensity_add_left (by fun_prop), Measure.map_add _ _ (measurable_lineMap p v)]

theorem lineMeas_smul {n : ℕ} (p v : Fin n → ℝ) {f : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    lineMeas p v (fun x => r * f x) = ENNReal.ofReal r • lineMeas p v f := by
  unfold lineMeas dens
  have : (fun x => ENNReal.ofReal (r * f x)) =
      ENNReal.ofReal r • (fun x => ENNReal.ofReal (f x)) := by
    funext x
    simp [ENNReal.ofReal_mul hr]
  rw [this, withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  ext S hS
  rw [Measure.map_apply (measurable_lineMap p v) hS, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_lineMap p v) hS]

/-- The coordinate `⟪x - p, v⟫ / ‖v‖²` of `x` along the line `lineMap p v`; for `v ≠ 0` it is a
left inverse of `lineMap p v` (`lineCoord_lineMap`). -/
def lineCoord {n : ℕ} (p v : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - p i) * v i) / ∑ i, v i * v i

theorem lineCoord_lineMap {n : ℕ} (p v : Fin n → ℝ) (hv : v ≠ 0) (τ : ℝ) :
    lineCoord p v (lineMap p v τ) = τ := by
  have hpos : 0 < ∑ i, v i * v i := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨j, Finset.mem_univ _, mul_self_pos.2 hj⟩
  unfold lineCoord lineMap
  have : ∑ i, ((p + τ • v) i - p i) * v i = τ * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  rw [this]
  exact mul_div_cancel_right₀ _ hpos.ne'

theorem measurable_lineCoord {n : ℕ} (p v : Fin n → ℝ) : Measurable (lineCoord p v) := by
  unfold lineCoord
  fun_prop

theorem lineMeas_map_lineCoord {n : ℕ} (p v : Fin n → ℝ) (hv : v ≠ 0) (f : ℝ → ℝ) :
    (lineMeas p v f).map (lineCoord p v) = dens f := by
  unfold lineMeas
  rw [Measure.map_map (measurable_lineCoord p v) (measurable_lineMap p v)]
  have : lineCoord p v ∘ lineMap p v = id := funext (lineCoord_lineMap p v hv)
  rw [this, Measure.map_id]

theorem dens_eq_of_lineMeas_eq {n : ℕ} (p v : Fin n → ℝ) (hv : v ≠ 0) {f g : ℝ → ℝ}
    (h : lineMeas p v f = lineMeas p v g) : dens f = dens g := by
  rw [← lineMeas_map_lineCoord p v hv f, ← lineMeas_map_lineCoord p v hv g, h]

/-- `dens f S > 0` when `f` is positive on a measurable set `S` of positive Lebesgue measure. -/
theorem dens_pos_of_pos {f : ℝ → ℝ} (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S)
    (hvol : 0 < volume S) (hpos : ∀ x ∈ S, 0 < f x) : 0 < dens f S := by
  rw [dens_apply hS]
  by_contra h
  have h0 : ∫⁻ x in S, ENNReal.ofReal (f x) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
  rw [lintegral_eq_zero_iff (by fun_prop)] at h0
  have hmem : ∀ᵐ x ∂(volume.restrict S), x ∈ S := ae_restrict_mem hS
  have hne : (volume.restrict S) ≠ 0 := by
    intro h'
    have := congrArg (fun μ => μ univ) h'
    simp at this
    exact hvol.ne' this
  have : (ae (volume.restrict S)).NeBot := ae_neBot.2 hne
  obtain ⟨x, hx0, hxS⟩ := (h0.and hmem).exists
  have := hpos x hxS
  simp at hx0
  linarith

end

end CarberyWright
end
end Gaussian
