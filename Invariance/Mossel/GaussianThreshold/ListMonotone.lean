import Invariance.Mossel.GaussianThreshold.LowerListLipschitz

/-!
# Monotonicity of the recursive Gaussian threshold profiles

In the regularization argument of Mossel, *Gaussian bounds for noise correlation of functions*,
replacing functions by their upper fiber extrema can only increase the recursive benchmark
`StabThrmax` (Definition 1.12), and replacing them by lower fiber extrema can only decrease
`StabThrmin`. This file proves the underlying fact about the list functions: `stabThrMaxList`
and `stabThrMinList` are monotone in the list of means, for correlations in `(0, 1)` (and, for
`stabThrMinList`, means in `[0, 1]`).
-/

namespace Invariance.Mossel

noncomputable section

namespace FiniteProbabilityMass

/-- Coordinatewise order on lists of means: the lists have equal length and `μᵢ ≤ νᵢ` for every
`i`. -/
def meanListPointwiseLe : List ℝ → List ℝ → Prop
  | [], [] => True
  | μ :: μs, ν :: νs => μ ≤ ν ∧ meanListPointwiseLe μs νs
  | _, _ => False

/-- `StabThrmin₂` is monotone in its first mean coordinate on `[0,1]`. -/
theorem stabThrMin₂_monotone_first
    {ρ μ ν a : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hμν : μ ≤ ν) :
    stabThrMin₂ ρ μ a ≤ stabThrMin₂ ρ ν a := by
  have hcomp : 0 ≤ 1 - a ∧ 1 - a ≤ 1 := by
    constructor <;> linarith
  have hJmono :
      stabThrMax₂ ρ μ (1 - a) ≤ stabThrMax₂ ρ ν (1 - a) :=
    stabThrMax₂_monotone_first (ρ := ρ) (ν := 1 - a) hρ hμν
  have hJlip :=
    stabThrMax₂_lipschitz_first
      (ρ := ρ) (μ := μ) (ν := ν) (a := 1 - a)
      hρ hμ hν hcomp
  have hJdiff_nonneg :
      0 ≤ stabThrMax₂ ρ ν (1 - a) - stabThrMax₂ ρ μ (1 - a) := by
    linarith
  have hJdiff_le :
      stabThrMax₂ ρ ν (1 - a) - stabThrMax₂ ρ μ (1 - a) ≤ ν - μ := by
    have hleft :
        |stabThrMax₂ ρ μ (1 - a) - stabThrMax₂ ρ ν (1 - a)|
          =
        stabThrMax₂ ρ ν (1 - a) - stabThrMax₂ ρ μ (1 - a) := by
      rw [abs_of_nonpos (by linarith : stabThrMax₂ ρ μ (1 - a) -
        stabThrMax₂ ρ ν (1 - a) ≤ 0)]
      ring
    have hright : |μ - ν| = ν - μ := by
      rw [abs_of_nonpos (by linarith : μ - ν ≤ 0)]
      ring
    linarith
  simp only [stabThrMax₂] at hJdiff_le
  simp only [stabThrMin₂]
  linarith

/-- For correlations in `(0, 1)`, `stabThrMaxList ρs` is monotone in its list of means, for the
coordinatewise order. -/
theorem stabThrMaxList_monotone :
    ∀ (ρs μs νs : List ℝ),
      ρs.length + 1 = μs.length →
      ρs.length + 1 = νs.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      meanListPointwiseLe μs νs →
        stabThrMaxList ρs μs ≤ stabThrMaxList ρs νs
  | [], μs, νs, hμlen, hνlen, _hρ, hle => by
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
                      exact hle.1
                  | cons ξ νs =>
                      simp at hνlen
          | cons μ' μs =>
              simp at hμlen
  | ρ :: ρs, μs, νs, hμlen, hνlen, hρ, hle => by
      cases μs with
      | nil =>
          simp at hμlen
      | cons μ μs =>
          cases νs with
          | nil =>
              simp at hνlen
          | cons ν νs =>
              rcases hle with ⟨hμν, htail_le⟩
              have hμtail_len : ρs.length + 1 = μs.length := by
                simp at hμlen
                exact hμlen
              have hνtail_len : ρs.length + 1 = νs.length := by
                simp at hνlen
                exact hνlen
              have hρtail : ∀ ρ' ∈ ρs, 0 < ρ' ∧ ρ' < 1 := by
                intro ρ' hρ'
                exact hρ ρ' (by simp [hρ'])
              have hrec :
                  stabThrMaxList ρs μs ≤ stabThrMaxList ρs νs :=
                stabThrMaxList_monotone ρs μs νs hμtail_len hνtail_len
                  hρtail htail_le
              calc
                stabThrMaxList (ρ :: ρs) (μ :: μs)
                    =
                  stabThrMax₂ ρ μ (stabThrMaxList ρs μs) := by
                    simp [stabThrMaxList]
                _ ≤ stabThrMax₂ ρ ν (stabThrMaxList ρs μs) :=
                    stabThrMax₂_monotone_first (ρ := ρ)
                      (ν := stabThrMaxList ρs μs) (hρ ρ (by simp)) hμν
                _ ≤ stabThrMax₂ ρ ν (stabThrMaxList ρs νs) :=
                    stabThrMax₂_monotone_second (ρ := ρ) (μ := ν)
                      (hρ ρ (by simp)) hrec
                _ = stabThrMaxList (ρ :: ρs) (ν :: νs) := by
                    simp [stabThrMaxList]

/-- For correlations in `(0, 1)` and means in `[0, 1]`, `stabThrMinList ρs` is monotone in its list
of means, for the coordinatewise order. -/
theorem stabThrMinList_monotone :
    ∀ (ρs μs νs : List ℝ),
      ρs.length + 1 = μs.length →
      ρs.length + 1 = νs.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      (∀ ν ∈ νs, 0 ≤ ν ∧ ν ≤ 1) →
      meanListPointwiseLe μs νs →
        stabThrMinList ρs μs ≤ stabThrMinList ρs νs
  | [], μs, νs, hμlen, hνlen, _hρ, _hμ, _hν, hle => by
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
                      exact hle.1
                  | cons ξ νs =>
                      simp at hνlen
          | cons μ' μs =>
              simp at hμlen
  | ρ :: ρs, μs, νs, hμlen, hνlen, hρ, hμ, hν, hle => by
      cases μs with
      | nil =>
          simp at hμlen
      | cons μ μs =>
          cases νs with
          | nil =>
              simp at hνlen
          | cons ν νs =>
              rcases hle with ⟨hμν, htail_le⟩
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
                  0 ≤ stabThrMinList ρs μs ∧ stabThrMinList ρs μs ≤ 1 :=
                stabThrMinList_mem_Icc ρs μs hμtail_len hρtail hμtail
              have htailν_range :
                  0 ≤ stabThrMinList ρs νs ∧ stabThrMinList ρs νs ≤ 1 :=
                stabThrMinList_mem_Icc ρs νs hνtail_len hρtail hνtail
              have hrec :
                  stabThrMinList ρs μs ≤ stabThrMinList ρs νs :=
                stabThrMinList_monotone ρs μs νs hμtail_len hνtail_len
                  hρtail hμtail hνtail htail_le
              calc
                stabThrMinList (ρ :: ρs) (μ :: μs)
                    =
                  stabThrMin₂ ρ μ (stabThrMinList ρs μs) := by
                    simp [stabThrMinList]
                _ ≤ stabThrMin₂ ρ ν (stabThrMinList ρs μs) :=
                    stabThrMin₂_monotone_first (ρ := ρ)
                      (a := stabThrMinList ρs μs) (hρ ρ (by simp))
                      (hμ μ (by simp)) (hν ν (by simp)) htailμ_range hμν
                _ ≤ stabThrMin₂ ρ ν (stabThrMinList ρs νs) :=
                    stabThrMin₂_monotone_second (ρ := ρ) (μ := ν)
                      (hρ ρ (by simp)) hrec
                _ = stabThrMinList (ρ :: ρs) (ν :: νs) := by
                    simp [stabThrMinList]

end FiniteProbabilityMass

end

end Invariance.Mossel
