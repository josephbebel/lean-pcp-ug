import UniqueGames.InfluenceList.Replacement.Algebra

/-!
# Scalar one-coordinate replacement algebra

`UniqueGames.InfluenceList.Replacement.Algebra` states the replacement algebra for the uniform
average `Probability.avg`. After the Taylor estimates, the argument uses only the real number
`E - base` (the expected value minus the value at the base point). This file proves that scalar
part: the comparable-variance case (`α ≤ 2β`, `β ≤ 2α`), the separated-variance cases (one
variance at most half the other), and the combined case split
`oneCoordinateReplacementValue_le_of_taylorAlternatives`, so that the same argument applies to
weighted finite distributions.
-/

namespace UniqueGames
section
open Probability

noncomputable section

/--
Comparable-variance case: if `α ≤ 2β`, `β ≤ 2α`, the covariance satisfies
`cov ≤ ρ √α √β`, the Borell matrix inequality `hmatrix` holds, and `E - base` is bounded by the
second-order Taylor expression plus `C · comparableVarianceRemainder α β`, then
`E ≤ base + 6 C · commonInfluenceError α β`.
-/
theorem oneCoordinateReplacementValue_le_of_comparableTaylorRemainder
    {E base Jxx Jxy Jyy ρ α β cov C : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hαβ : α ≤ 2 * β) (hβα : β ≤ 2 * α)
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      E - base ≤ (1 / 2) * Jxx * α + Jxy * cov +
        (1 / 2) * Jyy * β + C * comparableVarianceRemainder α β) :
    E ≤ base + 6 * C * commonInfluenceError α β := by
  have hquad :
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β ≤ 0 :=
    borellQuadraticContribution_nonpos hα hβ hJxy hcov hmatrix
  have hrem :
      comparableVarianceRemainder α β ≤ 6 * commonInfluenceError α β :=
    comparableVarianceRemainder_le_six_commonInfluenceError hα hβ hαβ hβα
  have hremC :
      C * comparableVarianceRemainder α β
        ≤ C * (6 * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left hrem hC
  have hinc :
      E - base ≤ 6 * C * commonInfluenceError α β := by
    calc
      E - base
          ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
              C * comparableVarianceRemainder α β := hTaylor
      _ ≤ 0 + C * (6 * commonInfluenceError α β) :=
            add_le_add hquad hremC
      _ = 6 * C * commonInfluenceError α β := by ring
  linarith

/--
Comparable-variance case with constant `L`: under `α ≤ L² β` and `β ≤ L² α` and the other
hypotheses of `oneCoordinateReplacementValue_le_of_comparableTaylorRemainder`,
`E ≤ base + 2 (L + 1) C · commonInfluenceError α β`.
-/
theorem oneCoordinateReplacementValue_le_of_sqComparableTaylorRemainder
    {E base Jxx Jxy Jyy ρ α β cov C L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hαβ : α ≤ L ^ (2 : ℕ) * β)
    (hβα : β ≤ L ^ (2 : ℕ) * α)
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      E - base ≤ (1 / 2) * Jxx * α + Jxy * cov +
        (1 / 2) * Jyy * β + C * comparableVarianceRemainder α β) :
    E ≤ base + 2 * (L + 1) * C * commonInfluenceError α β := by
  have hquad :
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β ≤ 0 :=
    borellQuadraticContribution_nonpos hα hβ hJxy hcov hmatrix
  have hrem :
      comparableVarianceRemainder α β ≤
        2 * (L + 1) * commonInfluenceError α β :=
    comparableVarianceRemainder_le_of_sqComparable hα hβ hL hαβ hβα
  have hremC :
      C * comparableVarianceRemainder α β
        ≤ C * (2 * (L + 1) * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left hrem hC
  have hinc :
      E - base ≤ 2 * (L + 1) * C * commonInfluenceError α β := by
    calc
      E - base
          ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
              C * comparableVarianceRemainder α β := hTaylor
      _ ≤ 0 + C * (2 * (L + 1) * commonInfluenceError α β) :=
            add_le_add hquad hremC
      _ = 2 * (L + 1) * C * commonInfluenceError α β := by ring
  linarith

/--
Left-separated case (`β ≤ α/2`) when the covariance term is not absorbed, that is
`(c₀/4) α < C₁ √α √β`: then `α` and `β` are comparable with constant `L`, and the
comparable-variance bound gives `E ≤ base + 2 (L + 1) C · commonInfluenceError α β`.
-/
theorem oneCoordinateReplacementValue_le_of_unabsorbedSeparatedTaylorRemainder
    {E base Jxx Jxy Jyy ρ α β cov C c₀ C₁ L : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : β ≤ (1 / 2) * α)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hunabsorbed :
      (c₀ / 4) * α < C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      E - base ≤ (1 / 2) * Jxx * α + Jxy * cov +
        (1 / 2) * Jyy * β + C * comparableVarianceRemainder α β) :
    E ≤ base + 2 * (L + 1) * C * commonInfluenceError α β := by
  have hcomp :
      α ≤ L ^ (2 : ℕ) * β ∧ β ≤ L ^ (2 : ℕ) * α :=
    sqComparable_of_covariance_not_absorbed
      hα hβ hc₀ hC₁ hsep hL_absorb hL_sep hunabsorbed
  exact oneCoordinateReplacementValue_le_of_sqComparableTaylorRemainder
    (hα := hα.le) (hβ := hβ) (hC := hC) (hL := hL)
    (hαβ := hcomp.1) (hβα := hcomp.2)
    hJxy hcov hmatrix hTaylor

/--
Right-separated case (`α ≤ β/2`) when the covariance term is not absorbed, symmetric to
`oneCoordinateReplacementValue_le_of_unabsorbedSeparatedTaylorRemainder`.
-/
theorem oneCoordinateReplacementValue_le_of_unabsorbedSeparatedTaylorRemainder_symm
    {E base Jxx Jxy Jyy ρ α β cov C c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : α ≤ (1 / 2) * β)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hunabsorbed :
      (c₀ / 4) * β < C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      E - base ≤ (1 / 2) * Jxx * α + Jxy * cov +
        (1 / 2) * Jyy * β + C * comparableVarianceRemainder α β) :
    E ≤ base + 2 * (L + 1) * C * commonInfluenceError α β := by
  have hcomp :
      α ≤ L ^ (2 : ℕ) * β ∧ β ≤ L ^ (2 : ℕ) * α :=
    sqComparable_of_covariance_not_absorbed_symm
      hα hβ hc₀ hC₁ hsep hL_absorb hL_sep hunabsorbed
  exact oneCoordinateReplacementValue_le_of_sqComparableTaylorRemainder
    (hα := hα) (hβ := hβ.le) (hC := hC) (hL := hL)
    (hαβ := hcomp.1) (hβα := hcomp.2)
    hJxy hcov hmatrix hTaylor

/--
Left-separated case `β ≤ α/2`: given both the strong-concavity increment bound
`E - base ≤ -(c₀/2) α + C₁ √α √β + Csep · mixedMomentError α β` and the comparable-variance
Taylor bound, `E ≤ base + max (2 Csep) (2 (L + 1) Ccomp) · commonInfluenceError α β`. The proof
splits on whether `C₁ √α √β ≤ (c₀/4) α`.
-/
theorem oneCoordinateReplacementValue_le_of_leftSeparatedTaylorAlternatives
    {E base Jxx Jxy Jyy ρ α β cov Csep Ccomp c₀ C₁ L : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hCsep : 0 ≤ Csep) (hCcomp : 0 ≤ Ccomp)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : β ≤ (1 / 2) * α)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (habsorbedIncrement :
      E - base ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
        Csep * mixedMomentError α β)
    (hcomparableTaylor :
      E - base ≤ (1 / 2) * Jxx * α + Jxy * cov +
        (1 / 2) * Jyy * β + Ccomp * comparableVarianceRemainder α β) :
    E ≤ base +
      max (2 * Csep) (2 * (L + 1) * Ccomp) *
        commonInfluenceError α β := by
  have hcommon :
      0 ≤ commonInfluenceError α β :=
    commonInfluenceError_nonneg hα.le hβ
  by_cases habsorb :
      C₁ * (Real.sqrt α * Real.sqrt β) ≤ (c₀ / 4) * α
  · have hbranch :
      E ≤ base + 2 * Csep * commonInfluenceError α β :=
      separatedAbsorbedIncrement_le_commonInfluenceError
        (E := E) (base := base) (α := α) (β := β)
        (c₀ := c₀) (C₁ := C₁) (C₂ := Csep)
        hα.le hβ hc₀.le hCsep habsorb habsorbedIncrement
    have hconst :
        2 * Csep ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_left _ _
    have hscale :
        2 * Csep * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith
  · have hunabsorbed :
        (c₀ / 4) * α < C₁ * (Real.sqrt α * Real.sqrt β) :=
      lt_of_not_ge habsorb
    have hbranch :
      E ≤ base + 2 * (L + 1) * Ccomp * commonInfluenceError α β :=
      oneCoordinateReplacementValue_le_of_unabsorbedSeparatedTaylorRemainder
        (hα := hα) (hβ := hβ) (hC := hCcomp) (hc₀ := hc₀)
        (hC₁ := hC₁) (hL := hL) (hsep := hsep)
        (hL_absorb := hL_absorb) (hL_sep := hL_sep)
        (hunabsorbed := hunabsorbed) hJxy hcov hmatrix hcomparableTaylor
    have hconst :
        2 * (L + 1) * Ccomp ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_right _ _
    have hscale :
        2 * (L + 1) * Ccomp * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith

/--
Right-separated case `α ≤ β/2`, symmetric to
`oneCoordinateReplacementValue_le_of_leftSeparatedTaylorAlternatives`.
-/
theorem oneCoordinateReplacementValue_le_of_rightSeparatedTaylorAlternatives
    {E base Jxx Jxy Jyy ρ α β cov Csep Ccomp c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hCsep : 0 ≤ Csep) (hCcomp : 0 ≤ Ccomp)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : α ≤ (1 / 2) * β)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (habsorbedIncrement :
      E - base ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
        Csep * mixedMomentError α β)
    (hcomparableTaylor :
      E - base ≤ (1 / 2) * Jxx * α + Jxy * cov +
        (1 / 2) * Jyy * β + Ccomp * comparableVarianceRemainder α β) :
    E ≤ base +
      max (2 * Csep) (2 * (L + 1) * Ccomp) *
        commonInfluenceError α β := by
  have hcommon :
      0 ≤ commonInfluenceError α β :=
    commonInfluenceError_nonneg hα hβ.le
  by_cases habsorb :
      C₁ * (Real.sqrt α * Real.sqrt β) ≤ (c₀ / 4) * β
  · have habsorbSwap :
        C₁ * (Real.sqrt β * Real.sqrt α) ≤ (c₀ / 4) * β := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using habsorb
    have hincSwap :
      E - base ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt β * Real.sqrt α) +
        Csep * mixedMomentError β α := by
      simpa [mixedMomentError_comm, mul_comm, mul_left_comm, mul_assoc] using
        habsorbedIncrement
    have hbranchSwap :
      E ≤ base + 2 * Csep * commonInfluenceError β α :=
      separatedAbsorbedIncrement_le_commonInfluenceError
        (E := E) (base := base) (α := β) (β := α)
        (c₀ := c₀) (C₁ := C₁) (C₂ := Csep)
        hβ.le hα hc₀.le hCsep habsorbSwap hincSwap
    have hbranch :
      E ≤ base + 2 * Csep * commonInfluenceError α β := by
      simpa [commonInfluenceError_comm] using hbranchSwap
    have hconst :
        2 * Csep ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_left _ _
    have hscale :
        2 * Csep * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith
  · have hunabsorbed :
        (c₀ / 4) * β < C₁ * (Real.sqrt α * Real.sqrt β) :=
      lt_of_not_ge habsorb
    have hbranch :
      E ≤ base + 2 * (L + 1) * Ccomp * commonInfluenceError α β :=
      oneCoordinateReplacementValue_le_of_unabsorbedSeparatedTaylorRemainder_symm
        (hα := hα) (hβ := hβ) (hC := hCcomp) (hc₀ := hc₀)
        (hC₁ := hC₁) (hL := hL) (hsep := hsep)
        (hL_absorb := hL_absorb) (hL_sep := hL_sep)
        (hunabsorbed := hunabsorbed) hJxy hcov hmatrix hcomparableTaylor
    have hconst :
        2 * (L + 1) * Ccomp ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_right _ _
    have hscale :
        2 * (L + 1) * Ccomp * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith

/--
Scalar one-coordinate replacement: under the comparable-variance Taylor bound and both
strong-concavity increment bounds,
`E ≤ base + max (6 Ccomp) (max (2 Csep) (2 (L + 1) Ccomp)) · commonInfluenceError α β`. The
proof splits into the comparable-variance and the two separated-variance cases.
-/
theorem oneCoordinateReplacementValue_le_of_taylorAlternatives
    {E base Jxx Jxy Jyy ρ α β cov Csep Ccomp c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCsep : 0 ≤ Csep) (hCcomp : 0 ≤ Ccomp)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hleftAbsorbedIncrement :
      E - base ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
        Csep * mixedMomentError α β)
    (hrightAbsorbedIncrement :
      E - base ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
        Csep * mixedMomentError α β)
    (hcomparableTaylor :
      E - base ≤ (1 / 2) * Jxx * α + Jxy * cov +
        (1 / 2) * Jyy * β + Ccomp * comparableVarianceRemainder α β) :
    E ≤ base +
      max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
        commonInfluenceError α β := by
  have hcommon :
      0 ≤ commonInfluenceError α β :=
    commonInfluenceError_nonneg hα hβ
  rcases variance_comparable_or_leftSeparated_or_rightSeparated hα hβ with
    hcomp | hsepCases
  · have hbranch :
      E ≤ base + 6 * Ccomp * commonInfluenceError α β :=
      oneCoordinateReplacementValue_le_of_comparableTaylorRemainder
        (hα := hα) (hβ := hβ) (hC := hCcomp)
        (hαβ := hcomp.1) (hβα := hcomp.2)
        hJxy hcov hmatrix hcomparableTaylor
    have hconst :
        6 * Ccomp ≤
          max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) :=
      le_max_left _ _
    have hscale :
        6 * Ccomp * commonInfluenceError α β
          ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith
  · rcases hsepCases with hleft | hright
    · have hbranch :
        E ≤ base +
          max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
        oneCoordinateReplacementValue_le_of_leftSeparatedTaylorAlternatives
          (hα := hleft.1) (hβ := hβ) (hCsep := hCsep)
          (hCcomp := hCcomp) (hc₀ := hc₀) (hC₁ := hC₁)
          (hL := hL) (hsep := hleft.2)
          (hL_absorb := hL_absorb) (hL_sep := hL_sep)
          hJxy hcov hmatrix hleftAbsorbedIncrement hcomparableTaylor
      have hconst :
          max (2 * Csep) (2 * (L + 1) * Ccomp) ≤
            max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) :=
        le_max_right _ _
      have hscale :
          max (2 * Csep) (2 * (L + 1) * Ccomp) *
              commonInfluenceError α β
            ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
              commonInfluenceError α β :=
        mul_le_mul_of_nonneg_right hconst hcommon
      linarith
    · have hbranch :
        E ≤ base +
          max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
        oneCoordinateReplacementValue_le_of_rightSeparatedTaylorAlternatives
          (hα := hα) (hβ := hright.1) (hCsep := hCsep)
          (hCcomp := hCcomp) (hc₀ := hc₀) (hC₁ := hC₁)
          (hL := hL) (hsep := hright.2)
          (hL_absorb := hL_absorb) (hL_sep := hL_sep)
          hJxy hcov hmatrix hrightAbsorbedIncrement hcomparableTaylor
      have hconst :
          max (2 * Csep) (2 * (L + 1) * Ccomp) ≤
            max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) :=
        le_max_right _ _
      have hscale :
          max (2 * Csep) (2 * (L + 1) * Ccomp) *
              commonInfluenceError α β
            ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
              commonInfluenceError α β :=
        mul_le_mul_of_nonneg_right hconst hcommon
      linarith

end

end
end UniqueGames
