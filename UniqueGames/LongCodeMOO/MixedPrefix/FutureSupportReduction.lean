import UniqueGames.LongCodeMOO.MixedPrefix.BaseReduction
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Basic

/-!
# Future-block fiber invariance from a Fourier support condition

For a block indexed by `i > k`, invariance under updating coordinate `k` follows if every Fourier
frequency in that block has zero `k`-coordinate. This file proves that implication, pointwise
(`longCodeSmoothedLowDegreeLastCoordBlockC_update_of_noBackSupport`) and for the uniform
propositions (`mooUniformQaryFutureBlockFiberInvariant_of_noBackSupport`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, every Fourier frequency
`β` in the support of the smoothed last-support block at an index `i > k` has `β k = 0`.

This is a strong universal claim used as a hypothesis, and it fails in general: for `q = R = 2`
and `d = 2`, `h = 1/2 + c χ_{(1,1)}` with small `c > 0` satisfies the hypotheses, and the frequency
`(1, 1)` lies in the block at `i = 1` with nonzero `0`-coordinate. -/
def MooUniformQaryFutureBlockNoBackSupport
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ k : ℕ, ∀ hk : k < R,
        ∀ i : Fin R,
          k < i.1 →
          ∀ β : LongCodePoint q R,
            longCodeFourierCoeff (q := q) (R := R)
              (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) β ≠ 0 →
            β ⟨k, hk⟩ = 0

/-- If no Fourier frequency of the smoothed block at `i` involves coordinate `active`, the block
takes equal values at points that agree off `active`. -/
theorem longCodeSmoothedLowDegreeLastCoordBlockC_eq_of_eq_off_activeCoord
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (i active : Fin R)
    (hsupport :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeff (q := q) (R := R)
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) β ≠ 0 →
        β active = 0)
    {x y : LongCodePoint q R}
    (hxy : ∀ j : Fin R, j ≠ active → x j = y j) :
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
  · have hactive : β active = 0 := hsupport β hcoeff
    rw [longCodeChar_eq_of_eq_off_coord (q := q) active hactive hxy]

theorem longCodeSmoothedLowDegreeLastCoordBlockC_update_of_noBackSupport
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (i : Fin R)
    (hsupport :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeff (q := q) (R := R)
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) β ≠ 0 →
        β ⟨k, hk⟩ = 0)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h
      (Function.update x ⟨k, hk⟩ a)
      =
    longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x := by
  apply longCodeSmoothedLowDegreeLastCoordBlockC_eq_of_eq_off_activeCoord
    (q := q) (R := R) γ d h i ⟨k, hk⟩ hsupport
  intro j hj
  simp [Function.update, hj]

/-- `MooUniformQaryFutureBlockNoBackSupport` implies `MooUniformQaryFutureBlockFiberInvariant`. -/
theorem mooUniformQaryFutureBlockFiberInvariant_of_noBackSupport
    {q : ℕ} [NeZero q]
    (hsupport : MooUniformQaryFutureBlockNoBackSupport q) :
    MooUniformQaryFutureBlockFiberInvariant q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf k hk i hki x a
  have hsup_i :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeff (q := q) (R := R)
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) β ≠ 0 →
        β ⟨k, hk⟩ = 0 :=
    hsupport γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk i hki
  rw [longCodeSmoothedLowDegreeLastCoordBlockC_update_of_noBackSupport
    (q := q) (R := R) γ d h hk i hsup_i x a]

end

end
end UniqueGames
