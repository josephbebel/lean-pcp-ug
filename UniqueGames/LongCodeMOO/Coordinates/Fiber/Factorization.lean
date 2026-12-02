import UniqueGames.LongCodeMOO.Coordinates.Fiber.Averaging

/-!
# Factorization through the coordinate fiber

When a weight `A` does not depend on coordinate `i`, global averages factor through the
`i`-fiber. On the discrete side of the one-coordinate replacement step this gives:

* a fiber-invariant coefficient may be pulled out of the `i`-fiber average;
* the linear block term then vanishes because the block has fiber mean `0`;
* the quadratic block term reduces to a fiberwise second moment.
-/

namespace UniqueGames
section

noncomputable section

/-- If `A` does not depend on coordinate `i`, then `E[A · B] = E[A · E_i B]`, where `E_i B` is the
average of `B` along the `i`-fiber. -/
theorem avg_mul_eq_avg_mul_fiberAvg_of_fiberInvariant
    {q R : ℕ} [NeZero q] (i : Fin R)
    (A B : LongCodePoint q R → ℝ)
    (hA : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      A (Function.update x i a) = A x) :
    Probability.avg (fun x : LongCodePoint q R => A x * B x)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      A x * Probability.avg (fun a : LongCodeValue q => B (Function.update x i a))) := by
  rw [← avg_avg_update_eq_avg (q := q) (R := R) i (f := fun x : LongCodePoint q R => A x * B x)]
  have houter :
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          A (Function.update x i a) * B (Function.update x i a))) =
        Probability.avg (fun x : LongCodePoint q R =>
          A x * Probability.avg (fun a : LongCodeValue q => B (Function.update x i a))) := by
    refine Probability.avg_eq_of_const ?_
    intro x
    calc
      Probability.avg (fun a : LongCodeValue q =>
        A (Function.update x i a) * B (Function.update x i a))
          =
        Probability.avg (fun a : LongCodeValue q =>
          A x * B (Function.update x i a)) := by
            refine Probability.avg_eq_of_const ?_
            intro a
            simp [hA]
      _ = A x * Probability.avg (fun a : LongCodeValue q => B (Function.update x i a)) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (Probability.avg_const_mul
                (f := fun a : LongCodeValue q => B (Function.update x i a))
                (c := A x))
  exact houter

theorem avg_mul_longCodeSmoothedLowDegreeCoordBlock_eq_zero_of_fiberInvariant'
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (A : LongCodePoint q R → ℝ)
    (hA : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      A (Function.update x i a) = A x) :
    Probability.avg (fun x : LongCodePoint q R =>
      A x * longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) = 0 := by
  exact avg_mul_longCodeSmoothedLowDegreeCoordBlock_eq_zero_of_fiberInvariant
    (q := q) (R := R) γ d i h A hA

/-- If `A` does not depend on coordinate `i`, then `E[A · block_i²]` equals the average of `A`
times the fiberwise second moment of `block_i`. -/
theorem avg_mul_longCodeSmoothedLowDegreeCoordBlock_sq_eq_avg_mul_fiberAvgSq_of_fiberInvariant
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (A : LongCodePoint q R → ℝ)
    (hA : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      A (Function.update x i a) = A x) :
    Probability.avg (fun x : LongCodePoint q R =>
      A x * (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      A x * Probability.avg (fun a : LongCodeValue q =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
          (Function.update x i a)) ^ 2)) := by
  exact avg_mul_eq_avg_mul_fiberAvg_of_fiberInvariant
    (q := q) (R := R) i
    A
    (fun x : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
    hA
