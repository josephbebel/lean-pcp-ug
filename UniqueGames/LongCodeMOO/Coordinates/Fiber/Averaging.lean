import UniqueGames.LongCodeMOO.Coordinates.Fiber.Mean
import UniqueGames.LongCode.Verifier

/-!
# Averaging over coordinate fibers

Averaging a function over the cube equals averaging it first along each `i`-fiber
(`avg_avg_update_eq_avg`). Combined with the fiberwise identities of
`UniqueGames.LongCodeMOO.Coordinates.Fiber.Mean`, this gives the cancellation
`E[A · block_i] = 0` on the whole cube for every weight `A` that does not depend on coordinate `i`.
-/

namespace UniqueGames
section

noncomputable section

/-- The involution `(x, a) ↦ (x[i ↦ a], x i)` of `LongCodePoint q R × LongCodeValue q`, which
replaces coordinate `i` of `x` by `a` and records the old value. -/
def longCodeCoordUpdateEquiv
    {q R : ℕ} [NeZero q] (i : Fin R) :
    LongCodePoint q R × LongCodeValue q ≃ LongCodePoint q R × LongCodeValue q where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    rcases p with ⟨x, a⟩
    refine Prod.ext ?_ ?_
    · funext j
      by_cases hji : j = i
      · subst hji
        simp [Function.update]
      · simp [Function.update, hji]
    · simp [Function.update]
  right_inv p := by
    rcases p with ⟨x, a⟩
    refine Prod.ext ?_ ?_
    · funext j
      by_cases hji : j = i
      · subst hji
        simp [Function.update]
      · simp [Function.update, hji]
    · simp [Function.update]

/-- Averaging `f` along the `i`-fiber of each point and then over the cube gives the average of
`f`. -/
theorem avg_avg_update_eq_avg
    {q R : ℕ} [NeZero q] (i : Fin R) (f : LongCodePoint q R → ℝ) :
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q => f (Function.update x i a)))
      =
    Probability.avg f := by
  rw [avg_avg_eq_avg_prod]
  have hsum :
      ∑ p : LongCodePoint q R × LongCodeValue q, f (Function.update p.1 i p.2) =
        ∑ p : LongCodePoint q R × LongCodeValue q, f p.1 := by
    exact Fintype.sum_equiv
      (longCodeCoordUpdateEquiv (q := q) (R := R) i)
      (fun p : LongCodePoint q R × LongCodeValue q => f (Function.update p.1 i p.2))
      (fun p : LongCodePoint q R × LongCodeValue q => f p.1)
      (fun p => by
        rcases p with ⟨x, a⟩
        simp [longCodeCoordUpdateEquiv])
  calc
    Probability.avg (fun p : LongCodePoint q R × LongCodeValue q => f (Function.update p.1 i p.2))
      =
        Probability.avg (fun p : LongCodePoint q R × LongCodeValue q => f p.1) := by
          unfold Probability.avg
          simp [Fintype.card_prod, hsum]
    _ = Probability.avg f := by
          calc
            Probability.avg (fun p : LongCodePoint q R × LongCodeValue q => f p.1)
              =
            Probability.avg (fun x : LongCodePoint q R =>
                  Probability.avg (fun _a : LongCodeValue q => f x)) := by
                    symm
                    exact avg_avg_eq_avg_prod
                      (f := fun x : LongCodePoint q R => fun _a : LongCodeValue q => f x)
            _ = Probability.avg f := by
                  apply Probability.avg_eq_of_const
                  intro x
                  simpa using (avg_const (α := LongCodeValue q) (c := f x))

/-- If `A` does not depend on coordinate `i`, then `E[A · block_i] = 0`, where `block_i` is the
smoothed low-degree part of `h` on the characters that use coordinate `i`. -/
theorem avg_mul_longCodeSmoothedLowDegreeCoordBlock_eq_zero_of_fiberInvariant
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (A : LongCodePoint q R → ℝ)
    (hA : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      A (Function.update x i a) = A x) :
    Probability.avg (fun x : LongCodePoint q R =>
      A x * longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) = 0 := by
  rw [← avg_avg_update_eq_avg (q := q) (R := R) i
    (f := fun x : LongCodePoint q R =>
      A x * longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x)]
  have houter :
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          A (Function.update x i a) *
            longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
              (Function.update x i a))) =
        Probability.avg (fun _ : LongCodePoint q R => 0) := by
    apply Probability.avg_eq_of_const
    intro x
    calc
      Probability.avg (fun a : LongCodeValue q =>
        A (Function.update x i a) *
          longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a))
        =
      Probability.avg (fun a : LongCodeValue q =>
        A x *
          longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) := by
              apply Probability.avg_eq_of_const
              intro a
              simp [hA]
      _ = A x *
          Probability.avg (fun a : LongCodeValue q =>
            longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
              (Function.update x i a)) := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  (Probability.avg_const_mul
                    (α := LongCodeValue q)
                    (f := fun a : LongCodeValue q =>
                      longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
                        (Function.update x i a))
                    (c := A x))
      _ = 0 := by
        rw [avg_longCodeSmoothedLowDegreeCoordBlock_update_eq_zero]
        ring
  simpa [Probability.avg] using houter
