import Invariance.Mossel.GaussianThreshold.ListLipschitz
import Invariance.Mossel.MIST.Recursive.Bound

/-!
# Lipschitz control for recursive lower Gaussian threshold lists

This file proves that the recursive lower profile `StabThrmin` of Mossel, *Gaussian bounds for
noise correlation of functions* (Definition 1.12), is `1`-Lipschitz in its list of means for the
`ℓ¹` distance `meanListL1Dist`, when all correlations lie in `(0, 1)` and all means in `[0, 1]`
(`stabThrMinList_lipschitz`). The analogous statement for the upper profile `StabThrmax` is
`stabThrMaxList_lipschitz` in `Invariance.Mossel.GaussianThreshold.ListLipschitz`.
-/

namespace Invariance.Mossel

noncomputable section

namespace FiniteProbabilityMass
open Gaussian

/-- `StabThrmax₂` is monotone in its first mean coordinate. -/
theorem stabThrMax₂_monotone_first
    {ρ a b ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hab : a ≤ b) :
    stabThrMax₂ ρ a ν ≤ stabThrMax₂ ρ b ν := by
  have hρsq : ρ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hρ.1, hρ.2]
  have haν : stabThrMax₂ ρ a ν = stabThrMax₂ ρ ν a := by
    simpa [stabThrMax₂] using borellJ_symmetric a ν ρ hρsq
  have hbν : stabThrMax₂ ρ b ν = stabThrMax₂ ρ ν b := by
    simpa [stabThrMax₂] using borellJ_symmetric b ν ρ hρsq
  calc
    stabThrMax₂ ρ a ν = stabThrMax₂ ρ ν a := haν
    _ ≤ stabThrMax₂ ρ ν b :=
      stabThrMax₂_monotone_second (ρ := ρ) (μ := ν) hρ hab
    _ = stabThrMax₂ ρ b ν := hbν.symm

/-- `StabThrmin₂` is `1`-Lipschitz in its first mean coordinate on `[0,1]`. -/
theorem stabThrMin₂_lipschitz_first
    {ρ μ ν a : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) :
    |stabThrMin₂ ρ μ a - stabThrMin₂ ρ ν a| ≤ |μ - ν| := by
  have hcomp : 0 ≤ 1 - a ∧ 1 - a ≤ 1 := by
    constructor <;> linarith
  by_cases hle : μ ≤ ν
  · have hJmono :
        stabThrMax₂ ρ μ (1 - a) ≤ stabThrMax₂ ρ ν (1 - a) :=
      stabThrMax₂_monotone_first (ρ := ρ) (ν := 1 - a) hρ hle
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
    have hHmono : stabThrMin₂ ρ μ a ≤ stabThrMin₂ ρ ν a := by
      simp only [stabThrMin₂, stabThrMax₂] at *
      linarith
    calc
      |stabThrMin₂ ρ μ a - stabThrMin₂ ρ ν a|
          = stabThrMin₂ ρ ν a - stabThrMin₂ ρ μ a := by
            rw [abs_of_nonpos (sub_nonpos.mpr hHmono)]
            ring
      _ =
          (ν - μ) -
            (stabThrMax₂ ρ ν (1 - a) - stabThrMax₂ ρ μ (1 - a)) := by
            simp only [stabThrMin₂, stabThrMax₂]
            ring
      _ ≤ ν - μ := by
            linarith
      _ = |μ - ν| := by
            rw [abs_of_nonpos (by linarith : μ - ν ≤ 0)]
            ring
  · have hνμ : ν ≤ μ := le_of_not_ge hle
    have hJmono :
        stabThrMax₂ ρ ν (1 - a) ≤ stabThrMax₂ ρ μ (1 - a) :=
      stabThrMax₂_monotone_first (ρ := ρ) (ν := 1 - a) hρ hνμ
    have hJlip :=
      stabThrMax₂_lipschitz_first
        (ρ := ρ) (μ := ν) (ν := μ) (a := 1 - a)
        hρ hν hμ hcomp
    have hJdiff_nonneg :
        0 ≤ stabThrMax₂ ρ μ (1 - a) - stabThrMax₂ ρ ν (1 - a) := by
      linarith
    have hJdiff_le :
        stabThrMax₂ ρ μ (1 - a) - stabThrMax₂ ρ ν (1 - a) ≤ μ - ν := by
      have hleft :
          |stabThrMax₂ ρ ν (1 - a) - stabThrMax₂ ρ μ (1 - a)|
            =
          stabThrMax₂ ρ μ (1 - a) - stabThrMax₂ ρ ν (1 - a) := by
        rw [abs_of_nonpos (by linarith : stabThrMax₂ ρ ν (1 - a) -
          stabThrMax₂ ρ μ (1 - a) ≤ 0)]
        ring
      have hright : |ν - μ| = μ - ν := by
        rw [abs_of_nonpos (by linarith : ν - μ ≤ 0)]
        ring
      linarith
    have hHmono : stabThrMin₂ ρ ν a ≤ stabThrMin₂ ρ μ a := by
      simp only [stabThrMin₂, stabThrMax₂] at *
      linarith
    calc
      |stabThrMin₂ ρ μ a - stabThrMin₂ ρ ν a|
          = stabThrMin₂ ρ μ a - stabThrMin₂ ρ ν a := by
            rw [abs_of_nonneg (sub_nonneg.mpr hHmono)]
      _ =
          (μ - ν) -
            (stabThrMax₂ ρ μ (1 - a) - stabThrMax₂ ρ ν (1 - a)) := by
            simp only [stabThrMin₂, stabThrMax₂]
            ring
      _ ≤ μ - ν := by
            linarith
      _ = |μ - ν| := by
            rw [abs_of_nonneg (by linarith : 0 ≤ μ - ν)]

/--
`StabThrmin₂` is jointly `1`-Lipschitz in the two mean coordinates with
respect to the coordinatewise `ℓ¹` metric.
-/
theorem stabThrMin₂_lipschitz
    {ρ μ ν a b : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |stabThrMin₂ ρ μ a - stabThrMin₂ ρ ν b| ≤ |μ - ν| + |a - b| := by
  let A := stabThrMin₂ ρ μ a
  let B := stabThrMin₂ ρ ν a
  let C := stabThrMin₂ ρ ν b
  have htri : |A - C| ≤ |A - B| + |B - C| := by
    exact abs_sub_le A B C
  have hfirst : |A - B| ≤ |μ - ν| := by
    exact stabThrMin₂_lipschitz_first hρ hμ hν ha
  have hsecond : |B - C| ≤ |a - b| := by
    exact stabThrMin₂_lipschitz_second hρ hν ha hb
  calc
    |stabThrMin₂ ρ μ a - stabThrMin₂ ρ ν b| = |A - C| := by rfl
    _ ≤ |A - B| + |B - C| := htri
    _ ≤ |μ - ν| + |a - b| := by
      exact add_le_add hfirst hsecond

/--
For correlations in `(0, 1)`, means in `[0, 1]` and lists of length `ρs.length + 1`, the recursive
lower profile satisfies `|stabThrMinList ρs μs - stabThrMinList ρs νs| ≤ meanListL1Dist μs νs`.
-/
theorem stabThrMinList_lipschitz :
    ∀ (ρs μs νs : List ℝ),
      ρs.length + 1 = μs.length →
      ρs.length + 1 = νs.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      (∀ ν ∈ νs, 0 ≤ ν ∧ ν ≤ 1) →
        |stabThrMinList ρs μs - stabThrMinList ρs νs|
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
                  0 ≤ stabThrMinList ρs μs ∧ stabThrMinList ρs μs ≤ 1 :=
                stabThrMinList_mem_Icc ρs μs hμtail_len hρtail hμtail
              have htailν_range :
                  0 ≤ stabThrMinList ρs νs ∧ stabThrMinList ρs νs ≤ 1 :=
                stabThrMinList_mem_Icc ρs νs hνtail_len hρtail hνtail
              have hrec :
                  |stabThrMinList ρs μs - stabThrMinList ρs νs|
                    ≤ meanListL1Dist μs νs :=
                stabThrMinList_lipschitz ρs μs νs hμtail_len hνtail_len
                  hρtail hμtail hνtail
              have hstep :
                  |stabThrMin₂ ρ μ (stabThrMinList ρs μs) -
                      stabThrMin₂ ρ ν (stabThrMinList ρs νs)|
                    ≤
                  |μ - ν| +
                    |stabThrMinList ρs μs - stabThrMinList ρs νs| :=
                stabThrMin₂_lipschitz (hρ ρ (by simp))
                  (hμ μ (by simp)) (hν ν (by simp))
                  htailμ_range htailν_range
              calc
                |stabThrMinList (ρ :: ρs) (μ :: μs) -
                    stabThrMinList (ρ :: ρs) (ν :: νs)|
                    =
                  |stabThrMin₂ ρ μ (stabThrMinList ρs μs) -
                    stabThrMin₂ ρ ν (stabThrMinList ρs νs)| := by
                    simp [stabThrMinList]
                _ ≤
                  |μ - ν| +
                    |stabThrMinList ρs μs - stabThrMinList ρs νs| := hstep
                _ ≤ |μ - ν| + meanListL1Dist μs νs := by
                    exact add_le_add_right hrec |μ - ν|
                _ = meanListL1Dist (μ :: μs) (ν :: νs) := by
                    rfl

end FiniteProbabilityMass

end

end Invariance.Mossel
