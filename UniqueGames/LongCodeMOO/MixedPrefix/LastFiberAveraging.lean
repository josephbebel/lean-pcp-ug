import UniqueGames.LongCodeMOO.Coordinates.Fiber.Factorization
import UniqueGames.LongCodeMOO.Smoothed.LastCoordBlock

/-!
# Fiber averages of the smoothed last-coordinate block

The mixed-prefix chain replaces, one coordinate `i` at a time, the smoothed low-degree
last-coordinate block `T_{1-γ} h_{=i}` (the part of `h` of degree at most `d` on characters
whose last nonzero coordinate is `i`). This file proves the fiber-averaging identities for that
block: its average over the value at coordinate `i` is zero, so it is orthogonal to every
function that does not depend on coordinate `i`, and the average of `A · (block)²` against such
an `A` can be computed fiberwise.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Summing the complex smoothed last-coordinate block at `i` over the value at coordinate `i`
gives zero. -/
theorem sum_longCodeSmoothedLowDegreeLastCoordBlockC_update_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    ∑ a : LongCodeValue q,
      longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h
        (Function.update x i a) = 0 := by
  simp_rw [longCodeSmoothedLowDegreeLastCoordBlockC, longCodeNoiseC_fourierExpansion]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro α hα
  by_cases hblock : longCodeLastCoordBlockPred (q := q) d i α
  · have hsum :
        (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
            ∑ a : LongCodeValue q,
              longCodeChar (q := q) α (Function.update x i a)) = 0 :=
      avg_longCodeChar_update_eq_zero_of_coord_ne_zero (q := q) (R := R) i hblock.1
    have hcard_ne : ((Fintype.card (LongCodeValue q) : ℂ)) ≠ 0 := by
      have hcard_nat : Fintype.card (LongCodeValue q) ≠ 0 := by
        simpa [LongCodeValue] using (NeZero.ne q)
      exact_mod_cast hcard_nat
    have hchar :
        ∑ a : LongCodeValue q, longCodeChar (q := q) α (Function.update x i a) = 0 := by
      apply mul_left_cancel₀ hcard_ne
      simpa [mul_assoc] using hsum
    let c : ℂ :=
      longCodeFourierCoeff (q := q) (R := R)
        (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
        ((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) α)
    calc
      (∑ x_1 : LongCodeValue q,
          longCodeFourierCoeff (q := q) (R := R)
              (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
            (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeChar (q := q) α (Function.update x i x_1)))
        =
      ∑ x_1 : LongCodeValue q,
        c * longCodeChar (q := q) α (Function.update x i x_1) := by
          refine Finset.sum_congr rfl ?_
          intro x_1 hx
          simp [c, mul_assoc]
      _ = c * ∑ x_1 : LongCodeValue q,
            longCodeChar (q := q) α (Function.update x i x_1) := by
              rw [Finset.mul_sum]
      _ = 0 := by
            rw [hchar]
            simp [c]
  · rw [longCodeFourierCoeff_lowDegreeLastCoordBlockC]
    simp [hblock]

/-- The smoothed last-coordinate block at `i` has zero average over the value at coordinate
`i`. -/
theorem avg_longCodeSmoothedLowDegreeLastCoordBlock_update_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) = 0 := by
  unfold Probability.avg longCodeSmoothedLowDegreeLastCoordBlock
  have hsum :
      ∑ a : LongCodeValue q,
        longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h
          (Function.update x i a) = 0 :=
    sum_longCodeSmoothedLowDegreeLastCoordBlockC_update_eq_zero
      (q := q) (R := R) γ d i h x
  have hre :
      ∑ a : LongCodeValue q,
        Complex.re
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h
            (Function.update x i a)) = 0 := by
    simpa using congrArg Complex.re hsum
  rw [hre]
  simp

/-- If `A` does not depend on coordinate `i`, then `A` is orthogonal to the smoothed
last-coordinate block at `i`. -/
theorem avg_mul_longCodeSmoothedLowDegreeLastCoordBlock_eq_zero_of_fiberInvariant
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (A : LongCodePoint q R → ℝ)
    (hA : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      A (Function.update x i a) = A x) :
    Probability.avg (fun x : LongCodePoint q R =>
      A x * longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) = 0 := by
  rw [avg_mul_eq_avg_mul_fiberAvg_of_fiberInvariant
    (q := q) (R := R) i A
    (fun x : LongCodePoint q R =>
      longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) hA]
  simpa [Probability.avg] using
    (Probability.avg_eq_of_const
      (f := fun x : LongCodePoint q R =>
        A x *
          Probability.avg (fun a : LongCodeValue q =>
            longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
              (Function.update x i a)))
      (g := fun _ : LongCodePoint q R => 0)
      (by
        intro x
        simp [avg_longCodeSmoothedLowDegreeLastCoordBlock_update_eq_zero]))

/-- If `A` does not depend on coordinate `i`, the average of `A · (block)²` equals the average
of `A` times the fiber average of `(block)²` over coordinate `i`. -/
theorem avg_mul_longCodeSmoothedLowDegreeLastCoordBlock_sq_eq_avg_mul_fiberAvgSq_of_fiberInvariant
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (A : LongCodePoint q R → ℝ)
    (hA : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      A (Function.update x i a) = A x) :
    Probability.avg (fun x : LongCodePoint q R =>
      A x * (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      A x * Probability.avg (fun a : LongCodeValue q =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
          (Function.update x i a)) ^ 2)) := by
  exact avg_mul_eq_avg_mul_fiberAvg_of_fiberInvariant
    (q := q) (R := R) i
    A
    (fun x : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
    hA

end

end
end UniqueGames
