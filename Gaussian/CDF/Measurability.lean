import Gaussian.CDF.Derivatives
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-!
# Measurability of the standard normal quantile function

`stdNormalQuantile` is measurable: it is continuous away from the two points `0` and `1`.
-/

/-- The standard normal quantile function is measurable.

Away from the finite set `{0, 1}` it is continuous: on `(0, 1)` by
`stdNormalQuantile_continuousAt`, and on `(-∞, 0)` and `(1, ∞)` it is locally constant equal
to `0`. Measurability then follows from `measurable_of_measurable_on_compl_finite`. -/
lemma measurable_stdNormalQuantile : Measurable stdNormalQuantile := by
  -- Reduce to the restriction to the complement of the finite set `{0, 1}`
  apply measurable_of_measurable_on_compl_finite {(0 : ℝ), 1} (by simp)
  -- The restriction to {0, 1}ᶜ is continuous, hence measurable
  refine Continuous.measurable ?_
  rw [continuous_iff_continuousAt]
  intro ⟨p, hp_mem⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp_mem
  obtain ⟨hp_ne0, hp_ne1⟩ := hp_mem
  -- Cases: p < 0, 0 < p < 1, or p > 1
  rcases lt_trichotomy p 0 with hp_neg | hp_zero | hp_pos
  · -- p < 0: `stdNormalQuantile` vanishes near p
    have h_zero : stdNormalQuantile p = 0 := by
      simp only [stdNormalQuantile]
      split_ifs with h
      · exact absurd hp_neg (not_lt.mpr (le_of_lt h.1))
      · rfl
    rw [ContinuousAt]
    -- The function equals 0 on a neighborhood of p
    have h_nhd' : ∀ᶠ q : ({(0 : ℝ), 1}ᶜ : Set ℝ) in nhds ⟨p, hp_mem⟩, (q : ℝ) < 0 := by
      have h_cont := continuous_subtype_val.continuousAt (x := ⟨p, hp_mem⟩)
      exact h_cont.eventually (Iio_mem_nhds hp_neg)
    apply tendsto_const_nhds.congr'
    filter_upwards [h_nhd'] with ⟨q, hq_mem⟩ hq_neg
    simp only [Set.domRestrict_apply]
    have hp_val : stdNormalQuantile p = 0 := h_zero
    have hq_val : stdNormalQuantile q = 0 := by
      unfold stdNormalQuantile
      split_ifs with h
      · exact absurd hq_neg (not_lt.mpr (le_of_lt h.1))
      · rfl
    rw [hp_val, hq_val]
  · -- p = 0: contradiction with hp_ne0
    exact absurd hp_zero hp_ne0
  · -- p > 0
    rcases lt_trichotomy p 1 with hp_lt1 | hp_eq1 | hp_gt1
    · -- 0 < p < 1: `stdNormalQuantile_continuousAt`
      have hp01 : 0 < p ∧ p < 1 := ⟨hp_pos, hp_lt1⟩
      have h_cont := stdNormalQuantile_continuousAt hp01.1 hp01.2
      rw [ContinuousAt]
      exact h_cont.comp continuous_subtype_val.continuousAt
    · -- p = 1: contradiction with hp_ne1
      exact absurd hp_eq1 hp_ne1
    · -- p > 1: `stdNormalQuantile` vanishes near p
      have h_zero : stdNormalQuantile p = 0 := by
        simp only [stdNormalQuantile]
        split_ifs with h
        · linarith [h.2]
        · rfl
      rw [ContinuousAt]
      -- The function equals 0 on a neighborhood of p
      have h_nhd' : ∀ᶠ q : ({(0 : ℝ), 1}ᶜ : Set ℝ) in nhds ⟨p, hp_mem⟩, (q : ℝ) > 1 := by
        have h_cont := continuous_subtype_val.continuousAt (x := ⟨p, hp_mem⟩)
        exact h_cont.eventually (Ioi_mem_nhds hp_gt1)
      apply tendsto_const_nhds.congr'
      filter_upwards [h_nhd'] with ⟨q, hq_mem⟩ hq_gt1
      simp only [Set.domRestrict_apply]
      have hp_val : stdNormalQuantile p = 0 := h_zero
      have hq_val : stdNormalQuantile q = 0 := by
        unfold stdNormalQuantile
        split_ifs with h
        · linarith [h.2]
        · rfl
      rw [hp_val, hq_val]

end Gaussian
