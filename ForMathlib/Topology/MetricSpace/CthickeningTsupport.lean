import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Lemmas about `cthickening` and `tsupport`

Membership in iterated closed thickenings (`x` within `r` of a point of `cthickening R s` lies in
`cthickening (r + R) s`), the converse exclusion for closed sets, and the vanishing of a compactly
supported function outside its topological support. These are used in approximation arguments.
-/

namespace ForMathlib

open scoped ZeroAtInfty CompactlySupported

noncomputable section

open Topology _root_.Metric

variable {α β : Type*} [PseudoMetricSpace α] [TopologicalSpace β] [Zero β]

lemma mem_cthickening_add_of_mem_cthickening_cthickening {ε δ : ℝ} {s : Set α} {x : α}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hx : x ∈ cthickening ε (cthickening δ s)) :
    x ∈ cthickening (ε + δ) s :=
  (cthickening_cthickening_subset (α := α) (ε := ε) (δ := δ) (s := s) hε hδ) hx

lemma mem_cthickening_add_of_mem_cthickening_of_dist_le {R r : ℝ} {s : Set α} {x₀ x : α}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hx₀ : x₀ ∈ cthickening R s) (hx : dist x x₀ ≤ r) :
    x ∈ cthickening (r + R) s := by
  -- First, `x ∈ cthickening r (cthickening R s)` by definition.
  have hx' : x ∈ cthickening r (cthickening R s) :=
    mem_cthickening_of_dist_le x x₀ r (cthickening R s) hx₀ hx
  exact mem_cthickening_add_of_mem_cthickening_cthickening (α := α) (x := x)
    (hε := hr) (hδ := hR) hx'

lemma notMem_of_notMem_cthickening_of_dist_le {R r : ℝ} {s : Set α} {x₀ x : α} (hs : IsClosed s)
    (hx₀ : x₀ ∉ cthickening R s) (hx : dist x x₀ ≤ r) (hr : r ≤ R) :
    x ∉ s := by
  intro hxS
  have hx_inf : infEDist x s = 0 :=
    (mem_iff_infEDist_zero_of_closed (x := x) (s := s) hs).1 hxS
  have hx₀_le : infEDist x₀ s ≤ infEDist x s + edist x₀ x := infEDist_le_infEDist_add_edist
  have hdist : edist x₀ x ≤ ENNReal.ofReal R := by
    -- `edist x₀ x = ofReal (dist x₀ x) ≤ ofReal R`
    have : dist x₀ x ≤ R := by
      simpa [dist_comm] using (le_trans hx hr)
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal this
  have hle : infEDist x₀ s ≤ ENNReal.ofReal R := by
    -- `infEDist x₀ s ≤ 0 + edist x₀ x ≤ ofReal R`
    have : infEDist x₀ s ≤ (0 : ENNReal) + edist x₀ x := by
      simpa [hx_inf] using hx₀_le
    exact le_trans this (by simpa using (add_le_add_left hdist (0 : ENNReal)))
  -- Contradict `x₀ ∉ cthickening R s`.
  exact hx₀ (by simpa [Metric.mem_cthickening_iff] using hle)

namespace Cc

variable {X : Type*} [TopologicalSpace X] {f : C_c(X, β)} {x : X}

lemma eq_zero_of_notMem_tsupport (hx : x ∉ tsupport (f : X → β)) : f x = 0 := by
  simpa using (image_eq_zero_of_notMem_tsupport (f := (f : X → β)) hx)

end Cc

end

end ForMathlib
