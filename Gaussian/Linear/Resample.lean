import Mathlib.Data.Finset.Erase
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Resampling one coordinate of a product Gaussian

For the standard Gaussian `γn` on `Fin n → ℝ` and an integrable `f`, replacing coordinate `i`
by an independent `N(0,1)` sample does not change the integral:
`∫ f dγn = ∫ (∫ f (update z i t) dγ(t)) dγn(z)`.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- Resampling one coordinate of the standard Gaussian `γn = ∏ᵢ N(0,1)` preserves integrals: for
measurable `f` integrable against `γn` (with every slice `t ↦ f (update z i t)` integrable),
`∫ z, f z ∂γn = ∫ z, (∫ t, f (update z i t) ∂N(0,1)) ∂γn`.
The map `(z, t) ↦ update z i t` pushes `γn ⊗ N(0,1)` to `γn`; Fubini then gives the identity. -/
lemma integral_gaussianPi_resample {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_int_full : Integrable f (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hf_int : ∀ z, Integrable (fun t => f (Function.update z i t)) (ProbabilityTheory.gaussianReal 0 1)) :
    ∫ z, f z ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
    ∫ z, ∫ t, f (Function.update z i t) ∂(ProbabilityTheory.gaussianReal 0 1)
      ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let γ₁ := ProbabilityTheory.gaussianReal 0 1
  let φ : (Fin n → ℝ) × ℝ → (Fin n → ℝ) := fun p => Function.update p.1 i p.2

  -- Measurability of φ: update z i t is measurable in (z, t)
  have hφ_meas : Measurable φ := by
    apply Measurable.of_eval
    intro k
    by_cases hk : k = i
    · subst hk
      convert measurable_snd using 1
      ext ⟨z, t⟩; simp only [φ, Function.update_self]
    · convert (measurable_pi_apply k).comp measurable_fst using 1
      ext ⟨z, t⟩; simp only [φ, Function.comp_apply, Function.update_of_ne hk]

  -- the map `(z, t) ↦ update z i t` pushes `γn ⊗ N(0,1)` to `γn`
  have h_push : (γn.prod γ₁).map φ = γn := by
    symm
    apply MeasureTheory.Measure.pi_eq
    intro s hs
    rw [MeasureTheory.Measure.map_apply hφ_meas (MeasurableSet.pi Set.countable_univ (fun j _ => hs j))]
    have h_preimage : φ ⁻¹' Set.pi Set.univ s =
        (Set.pi Set.univ (Function.update s i Set.univ)) ×ˢ (s i) := by
      ext ⟨z, t⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        Function.update_apply]
      constructor
      · intro h
        constructor
        · intro j
          by_cases hj : j = i
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            have := h j
            simp only [φ, Function.update_of_ne hj] at this
            exact this
        · have := h i
          simp only [φ, Function.update_self] at this
          exact this
      · intro ⟨hz, ht⟩ j
        by_cases hj : j = i
        · subst hj; simp only [φ, Function.update_self]; exact ht
        · simp only [φ, Function.update_of_ne hj]
          have := hz j
          simp only [hj, ↓reduceIte] at this
          exact this
    rw [h_preimage]
    rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.pi_pi]
    have h_update_prod : (∏ j : Fin n, γ₁ (Function.update s i Set.univ j)) =
        γ₁ Set.univ * ∏ j ∈ Finset.univ.erase i, γ₁ (s j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp only [Function.update_self]
      · apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.mem_erase, ne_eq] at hj
        simp only [Function.update_of_ne hj.1]
    rw [h_update_prod]
    simp only [MeasureTheory.measure_univ, one_mul, γ₁]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]

  have h_mp : MeasurePreserving φ (γn.prod γ₁) γn := ⟨hφ_meas, h_push⟩

  have h_int_prod : Integrable (f ∘ φ) (γn.prod γ₁) :=
    h_mp.integrable_comp hf_meas.aestronglyMeasurable |>.mpr hf_int_full

  -- Change of variables
  have h_cov : ∫ z, f z ∂γn =
      ∫ p : (Fin n → ℝ) × ℝ, f (Function.update p.1 i p.2) ∂(γn.prod γ₁) := by
    conv_lhs => rw [← h_push]
    have hf_aemeas' : AEStronglyMeasurable f ((γn.prod γ₁).map φ) := by
      rw [h_push]; exact hf_meas.aestronglyMeasurable
    rw [MeasureTheory.integral_map hφ_meas.aemeasurable hf_aemeas']

  -- Fubini
  have h_fubini : ∫ p : (Fin n → ℝ) × ℝ, f (Function.update p.1 i p.2) ∂(γn.prod γ₁) =
      ∫ z, ∫ t, f (Function.update z i t) ∂γ₁ ∂γn :=
    MeasureTheory.integral_prod _ h_int_prod

  rw [h_cov, h_fubini]
end Gaussian
