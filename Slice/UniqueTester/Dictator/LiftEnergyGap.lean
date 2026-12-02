import Slice.Restrict
import Slice.Dictator.Defs

/-!
# Lemma 6.4: Lift energy gap back to the original slice

This file starts the formalization of Lemma 6.4 from `notes/archive/status-2026-01/UGC_outline.md`:

> (Informal) If `g` is the final-cylinder restriction of `f` and `h` is the aligned star
> comparator on that final cylinder, then the energy gap between `f` and the lifted
> comparator `tildeH` on the original slice is controlled (up to a `C_θ` factor) by the
> energy gap between `g` and `h`.

At this stage we provide:
- a proved bookkeeping lemma: energy-gap decomposition by a coordinate (`i ∈ S` / `i ∉ S`);
- a stub for the full lifting lemma, to be completed once the restriction-sequence
  infrastructure (Part V → Part VI glue) is in place.
-/

namespace Slice.UniqueTester

open BigOperators

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Energy-gap decomposition by conditioning on a coordinate. -/
lemma energy_gap_decomposition_by_coordinate
    (hr : 0 < r) (hrn : r < n)
    (f h : Slice n r → ℝ) (i : Fin n) :
    energy f - energy h
      =
        ((r : ℝ) / (n : ℝ))
            * (condEnergy f (fun S => i ∈ S.1) - condEnergy h (fun S => i ∈ S.1))
        + (1 - (r : ℝ) / (n : ℝ))
            * (condEnergy f (fun S => i ∉ S.1) - condEnergy h (fun S => i ∉ S.1)) := by
  classical
  have hf :
      energy f
        =
          ((r : ℝ) / (n : ℝ)) * condEnergy f (fun S => i ∈ S.1)
          + (1 - (r : ℝ) / (n : ℝ)) * condEnergy f (fun S => i ∉ S.1) := by
    simpa using (energy_decomposition_by_coordinate (hr := hr) (hrn := hrn) f i)
  have hh :
      energy h
        =
          ((r : ℝ) / (n : ℝ)) * condEnergy h (fun S => i ∈ S.1)
          + (1 - (r : ℝ) / (n : ℝ)) * condEnergy h (fun S => i ∉ S.1) := by
    simpa using (energy_decomposition_by_coordinate (hr := hr) (hrn := hrn) h i)
  -- Substitute and normalize by ring computation.
  simp [hf, hh]
  ring_nf

end Slice.UniqueTester
