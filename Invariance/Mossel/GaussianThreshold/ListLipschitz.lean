import Invariance.Mossel.GaussianThreshold.Lipschitz

/-!
# Lipschitz control for recursive Gaussian threshold lists

Mossel's proof of Proposition 6.4 of *Gaussian bounds for noise correlation of functions* uses
that the recursive `StabThrmax` profile is `1`-Lipschitz in the mean coordinates, with respect to
the `ℓ¹` distance `meanListL1Dist`. This file proves that statement,
`stabThrMaxList_lipschitz`.
-/

namespace Invariance.Mossel

noncomputable section

namespace FiniteProbabilityMass

open Gaussian

/-- Coordinatewise `ℓ¹` distance between two finite mean lists. -/
def meanListL1Dist : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | μ :: μs, ν :: νs => |μ - ν| + meanListL1Dist μs νs

/-- `StabThrmax₂` is `1`-Lipschitz in its first mean coordinate on `[0,1]`. -/
theorem stabThrMax₂_lipschitz_first
    {ρ μ ν a : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) :
    |stabThrMax₂ ρ μ a - stabThrMax₂ ρ ν a| ≤ |μ - ν| := by
  have hρsq : ρ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hρ.1, hρ.2]
  have hμa : stabThrMax₂ ρ μ a = stabThrMax₂ ρ a μ := by
    simpa [stabThrMax₂] using borellJ_symmetric μ a ρ hρsq
  have hνa : stabThrMax₂ ρ ν a = stabThrMax₂ ρ a ν := by
    simpa [stabThrMax₂] using borellJ_symmetric ν a ρ hρsq
  calc
    |stabThrMax₂ ρ μ a - stabThrMax₂ ρ ν a|
        = |stabThrMax₂ ρ a μ - stabThrMax₂ ρ a ν| := by
          rw [hμa, hνa]
    _ ≤ |μ - ν| :=
        stabThrMax₂_lipschitz_second hρ ha hμ hν

/--
`StabThrmax₂` is jointly `1`-Lipschitz in the two mean coordinates with
respect to the coordinatewise `ℓ¹` metric.
-/
theorem stabThrMax₂_lipschitz
    {ρ μ ν a b : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |stabThrMax₂ ρ μ a - stabThrMax₂ ρ ν b| ≤ |μ - ν| + |a - b| := by
  let A := stabThrMax₂ ρ μ a
  let B := stabThrMax₂ ρ ν a
  let C := stabThrMax₂ ρ ν b
  have htri : |A - C| ≤ |A - B| + |B - C| := by
    exact abs_sub_le A B C
  have hfirst : |A - B| ≤ |μ - ν| := by
    exact stabThrMax₂_lipschitz_first hρ hμ hν ha
  have hsecond : |B - C| ≤ |a - b| := by
    exact stabThrMax₂_lipschitz_second hρ hν ha hb
  calc
    |stabThrMax₂ ρ μ a - stabThrMax₂ ρ ν b| = |A - C| := by rfl
    _ ≤ |A - B| + |B - C| := htri
    _ ≤ |μ - ν| + |a - b| := by
      exact add_le_add hfirst hsecond

/--
The recursive upper Gaussian threshold profile is `1`-Lipschitz in its mean
list, with the paper's shape condition `ρs.length + 1 = μs.length`.
-/
theorem stabThrMaxList_lipschitz :
    ∀ (ρs μs νs : List ℝ),
      ρs.length + 1 = μs.length →
      ρs.length + 1 = νs.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      (∀ ν ∈ νs, 0 ≤ ν ∧ ν ≤ 1) →
        |stabThrMaxList ρs μs - stabThrMaxList ρs νs|
          ≤ meanListL1Dist μs νs
  | [], μs, νs, hμlen, hνlen, _hρ, _hμ, _hν => by
      cases μs with
      | nil =>
          simp at hμlen
      | cons μ μs =>
          cases μs with
          | nil =>
              cases νs with
              | nil =>
                  simp at hνlen
              | cons ν νs =>
                  cases νs with
                  | nil =>
                      simp [meanListL1Dist]
                  | cons ξ νs =>
                      simp at hνlen
          | cons μ' μs =>
              simp at hμlen
  | ρ :: ρs, μs, νs, hμlen, hνlen, hρ, hμ, hν => by
      cases μs with
      | nil =>
          simp at hμlen
      | cons μ μs =>
          cases νs with
          | nil =>
              simp at hνlen
          | cons ν νs =>
              have hμtail_len : ρs.length + 1 = μs.length := by
                simp at hμlen
                exact hμlen
              have hνtail_len : ρs.length + 1 = νs.length := by
                simp at hνlen
                exact hνlen
              have hρtail : ∀ ρ' ∈ ρs, 0 < ρ' ∧ ρ' < 1 := by
                intro ρ' hρ'
                exact hρ ρ' (by simp [hρ'])
              have hμtail : ∀ μ' ∈ μs, 0 ≤ μ' ∧ μ' ≤ 1 := by
                intro μ' hμ'
                exact hμ μ' (by simp [hμ'])
              have hνtail : ∀ ν' ∈ νs, 0 ≤ ν' ∧ ν' ≤ 1 := by
                intro ν' hν'
                exact hν ν' (by simp [hν'])
              have htailμ_range :
                  0 ≤ stabThrMaxList ρs μs ∧ stabThrMaxList ρs μs ≤ 1 :=
                stabThrMaxList_mem_Icc ρs μs hμtail_len hρtail hμtail
              have htailν_range :
                  0 ≤ stabThrMaxList ρs νs ∧ stabThrMaxList ρs νs ≤ 1 :=
                stabThrMaxList_mem_Icc ρs νs hνtail_len hρtail hνtail
              have hrec :
                  |stabThrMaxList ρs μs - stabThrMaxList ρs νs|
                    ≤ meanListL1Dist μs νs :=
                stabThrMaxList_lipschitz ρs μs νs hμtail_len hνtail_len
                  hρtail hμtail hνtail
              have hstep :
                  |stabThrMax₂ ρ μ (stabThrMaxList ρs μs) -
                      stabThrMax₂ ρ ν (stabThrMaxList ρs νs)|
                    ≤
                  |μ - ν| +
                    |stabThrMaxList ρs μs - stabThrMaxList ρs νs| :=
                stabThrMax₂_lipschitz (hρ ρ (by simp))
                  (hμ μ (by simp)) (hν ν (by simp))
                  htailμ_range htailν_range
              calc
                |stabThrMaxList (ρ :: ρs) (μ :: μs) -
                    stabThrMaxList (ρ :: ρs) (ν :: νs)|
                    =
                  |stabThrMax₂ ρ μ (stabThrMaxList ρs μs) -
                    stabThrMax₂ ρ ν (stabThrMaxList ρs νs)| := by
                    simp [stabThrMaxList]
                _ ≤
                  |μ - ν| +
                    |stabThrMaxList ρs μs - stabThrMaxList ρs νs| := hstep
                _ ≤ |μ - ν| + meanListL1Dist μs νs := by
                    exact add_le_add_right hrec |μ - ν|
                _ = meanListL1Dist (μ :: μs) (ν :: νs) := by
                    rfl

end FiniteProbabilityMass

end

end Invariance.Mossel
