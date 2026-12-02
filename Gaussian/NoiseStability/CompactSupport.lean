import Mathlib.Topology.Algebra.Support
import Gaussian.NoiseStability.Clamp
open Function

/-!
# Compact support lemmas

A continuous real function with compact support is bounded, and clamping to `[0, 1]` preserves
compact support.
-/

namespace Gaussian

open Set Filter Topology

variable {α : Type*} [TopologicalSpace α]

/-- A continuous function with compact support is bounded. -/
lemma exists_forall_norm_le_of_continuous_hasCompactSupport
    (f : α → ℝ) (hf_cont : Continuous f) (hf_comp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  classical
  obtain (hs | hs) := (tsupport f).eq_empty_or_nonempty
  · have hf0 : f = 0 := tsupport_eq_empty_iff.mp hs
    refine ⟨0, le_rfl, fun x => ?_⟩
    simp [hf0]
  · obtain ⟨z, hz, hmax⟩ := hf_comp.exists_isMaxOn hs (hf_cont.norm.continuousOn)
    refine ⟨‖f z‖, norm_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact (isMaxOn_iff.mp hmax) x hx
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Clamping to `[0, 1]` preserves compact support. -/
lemma hasCompactSupport_clamp01 (f : α → ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => clamp01 (f x)) := by
  have h_support : support (fun x => clamp01 (f x)) ⊆ support f := by
    intro x hx
    have : f x ≠ 0 := by
      intro hfx
      apply hx
      simp [clamp01, hfx]
    exact this
  exact hf.mono h_support

end Gaussian
