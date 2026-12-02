import UniqueGames.LongCodeMOO.MixedPrefix.FutureSupportReduction

/-!
# One-coordinate Fourier support

This file defines the hypothesis `MooUniformQaryLowDegreeOneCoordSupport`, that every nonzero
Fourier coefficient of degree at most `d` sits on a character supported on one coordinate, and
derives two support conditions of the mixed-prefix chain from it:

* the smoothed last-coordinate blocks at coordinates `i > k` have no Fourier support on
  coordinate `k` (`mooUniformQaryFutureBlockNoBackSupport_of_lowDegreeOneCoordSupport`);
* hence those blocks do not depend on coordinate `k`
  (`mooUniformQaryFutureBlockFiberInvariant_of_lowDegreeOneCoordSupport`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The assertion that for every degree bound `d` and every `h : [q]^R → ℝ`, each character `β`
of degree at most `d` with `ĥ(β) ≠ 0` is supported on at most one coordinate.

This is a universal claim about all `d`, `R` and `h`. It holds for `q = 1` but is false for
every `q ≥ 2`: with `R = 2` and `d = 2`, the indicator of `x₀ = x₁ = 0` has a nonzero
coefficient on a character supported on both coordinates. Results assuming it are therefore
conditional on a false hypothesis when `q ≥ 2`. -/
def MooUniformQaryLowDegreeOneCoordSupport
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ,
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0

/-- A character supported on coordinate `i` takes equal values at points that agree at `i`. -/
theorem longCodeChar_eq_of_same_coord_of_zero_off
    {q R : ℕ} [NeZero q] (i : Fin R)
    {α x y : LongCodePoint q R}
    (hα : ∀ j : Fin R, j ≠ i → α j = 0)
    (hxy : x i = y i) :
    longCodeChar (q := q) α x = longCodeChar (q := q) α y := by
  rw [longCodeChar_eq_stdAddChar_sum, longCodeChar_eq_stdAddChar_sum]
  apply congrArg
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases hji : j = i
  · subst hji
    simp [hxy]
  · simp [hα j hji]

/-- Under one-coordinate support, the complex smoothed last-coordinate block at `i` takes
equal values at points that agree at coordinate `i`. -/
theorem longCodeSmoothedLowDegreeLastCoordBlockC_eq_of_same_coord_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    {x y : LongCodePoint q R}
    (hxy : x i = y i) :
    longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x =
      longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h y := by
  simp_rw [longCodeSmoothedLowDegreeLastCoordBlockC, longCodeNoiseC_fourierExpansion]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  rw [longCodeFourierCoeff_lowDegreeLastCoordBlockC]
  by_cases hcoeff :
      longCodeFourierCoeff (q := q) (R := R)
        (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) β = 0
  · have hcoeff' :
        ((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) β) *
            (if longCodeLastCoordBlockPred (q := q) d i β then
              longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) β
            else 0)
          = 0 := by
      simpa [longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC, longCodeFourierCoeffReal]
        using hcoeff
    calc
      (if longCodeLastCoordBlockPred (q := q) d i β then
          longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) β
        else 0) *
          (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x)
          =
        (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) β) *
            (if longCodeLastCoordBlockPred (q := q) d i β then
              longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) β
            else 0)) * longCodeChar (q := q) β x := by
              ring
      _ = 0 := by rw [hcoeff']; simp
      _ = (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) β) *
            (if longCodeLastCoordBlockPred (q := q) d i β then
              longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) β
            else 0)) * longCodeChar (q := q) β y := by
              rw [hcoeff']
              simp
      _ =
        (if longCodeLastCoordBlockPred (q := q) d i β then
            longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) β
          else 0) *
            (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β y) := by
              ring
  · have hβi : β i ≠ 0 := by
      have hsmoothed := longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
        (q := q) (R := R) γ d i h β
      rw [hsmoothed] at hcoeff
      by_cases hcond : longCodeLastCoordBlockPred (q := q) d i β
      · exact hcond.1
      · simp [hcond] at hcoeff
    have hreal :
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 := by
      have hsmoothed := longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
        (q := q) (R := R) γ d i h β
      rw [hsmoothed] at hcoeff
      by_cases hcond : longCodeLastCoordBlockPred (q := q) d i β
      · have hprod :
            (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) ≠ 0 := by
          simpa [hcond] using hcoeff
        intro hzero
        apply hprod
        simp [hzero]
      · simp [hcond] at hcoeff
    have hdeg : longCodeDegree (q := q) β ≤ d := by
      have hsmoothed := longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
        (q := q) (R := R) γ d i h β
      rw [hsmoothed] at hcoeff
      by_cases hcond : longCodeLastCoordBlockPred (q := q) d i β
      · exact hcond.2.1
      · simp [hcond] at hcoeff
    have hzero : ∀ j : Fin R, j ≠ i → β j = 0 := by
      intro j hji
      exact hsupp β hreal hdeg i j hβi hji.symm
    rw [longCodeChar_eq_of_same_coord_of_zero_off (q := q) i hzero hxy]

/-- Under one-coordinate support, the smoothed last-coordinate block at `i` depends only on the
value at coordinate `i`. -/
theorem longCodeSmoothedLowDegreeLastCoordBlock_eq_of_same_coord_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    {x y : LongCodePoint q R}
    (hxy : x i = y i) :
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x =
      longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h y := by
  unfold longCodeSmoothedLowDegreeLastCoordBlock
  rw [longCodeSmoothedLowDegreeLastCoordBlockC_eq_of_same_coord_of_lowDegreeOneCoordSupport
    (q := q) (R := R) γ d i h hsupp hxy]

/-- One-coordinate support implies `MooUniformQaryFutureBlockNoBackSupport`. -/
theorem mooUniformQaryFutureBlockNoBackSupport_of_lowDegreeOneCoordSupport
    {q : ℕ} [NeZero q]
    (hsupp : MooUniformQaryLowDegreeOneCoordSupport q) :
    MooUniformQaryFutureBlockNoBackSupport q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf k hk i hki β hβ
  have hcoeff :
      longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 := by
    have hsmoothed := longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) γ d i h β
    rw [hsmoothed] at hβ
    by_cases hcond : longCodeLastCoordBlockPred (q := q) d i β
    · have hprod :
          (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) ≠ 0 := by
        simpa [hcond] using hβ
      intro hzero
      apply hprod
      simp [hzero]
    · simp [hcond] at hβ
  have hi : β i ≠ 0 := by
    have hsmoothed := longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) γ d i h β
    rw [hsmoothed] at hβ
    by_cases hcond : longCodeLastCoordBlockPred (q := q) d i β
    · exact hcond.1
    · simp [hcond] at hβ
  exact hsupp d h β hcoeff
    (by
      have hsmoothed := longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
        (q := q) (R := R) γ d i h β
      rw [hsmoothed] at hβ
      by_cases hcond : longCodeLastCoordBlockPred (q := q) d i β
      · exact hcond.2.1
      · simp [hcond] at hβ)
    i ⟨k, hk⟩ hi (by
      intro hEq
      apply Nat.lt_irrefl k
      simp [hEq] at hki)

/-- One-coordinate support implies `MooUniformQaryFutureBlockFiberInvariant`. -/
theorem mooUniformQaryFutureBlockFiberInvariant_of_lowDegreeOneCoordSupport
    {q : ℕ} [NeZero q]
    (hsupp : MooUniformQaryLowDegreeOneCoordSupport q) :
    MooUniformQaryFutureBlockFiberInvariant q := by
  exact mooUniformQaryFutureBlockFiberInvariant_of_noBackSupport
    (q := q)
    (mooUniformQaryFutureBlockNoBackSupport_of_lowDegreeOneCoordSupport (q := q) hsupp)

end

end
end UniqueGames
