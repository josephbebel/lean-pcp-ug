import Invariance.Mossel.GaussianThreshold.Defs
import Gaussian.Borell.J.Range

/-!
# Bounds for Mossel's recursive Gaussian thresholds

The recursive `StabThrmax` quantities of Definition 1.12 of Mossel, "Gaussian bounds for noise
correlation of functions", are probabilities. This file proves that the finite-list version
`stabThrMaxList` takes values in `[0,1]`, as needed in the iterative proof of Proposition 6.4.
-/

namespace Invariance.Mossel
open Gaussian

noncomputable section

/-- The two-function upper threshold value lies in `[0,1]`. -/
theorem stabThrMax₂_mem_Icc
    {ρ μ ν : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hν : 0 ≤ ν ∧ ν ≤ 1) :
    0 ≤ stabThrMax₂ ρ μ ν ∧ stabThrMax₂ ρ μ ν ≤ 1 := by
  have hJ := borellJ_range μ ν ρ hμ hν hρ
  constructor
  · simpa [stabThrMax₂] using hJ.1
  · calc
      stabThrMax₂ ρ μ ν ≤ min μ ν := by
        simpa [stabThrMax₂] using hJ.2
      _ ≤ μ := min_le_left μ ν
      _ ≤ 1 := hμ.2

/--
Range bound for the recursive list version of Mossel's `StabThrmax`.

The shape condition `ρs.length + 1 = μs.length` is the paper's `k - 1`
correlations for `k` means.
-/
theorem stabThrMaxList_mem_Icc :
    ∀ (ρs μs : List ℝ),
      ρs.length + 1 = μs.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      0 ≤ stabThrMaxList ρs μs ∧ stabThrMaxList ρs μs ≤ 1
  | [], μs, hlen, _hρ, hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          cases μs with
          | nil =>
              simpa using hμ μ (by simp)
          | cons ν μs =>
              simp at hlen
  | ρ :: ρs, μs, hlen, hρ, hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          have htail_len : ρs.length + 1 = μs.length := by
            simp at hlen
            exact hlen
          have htail :
              0 ≤ stabThrMaxList ρs μs ∧ stabThrMaxList ρs μs ≤ 1 :=
            stabThrMaxList_mem_Icc ρs μs htail_len
              (fun ρ' hρ' => hρ ρ' (by simp [hρ']))
              (fun μ' hμ' => hμ μ' (by simp [hμ']))
          exact stabThrMax₂_mem_Icc
            (hρ ρ (by simp))
            (hμ μ (by simp))
            htail

end

end Invariance.Mossel
