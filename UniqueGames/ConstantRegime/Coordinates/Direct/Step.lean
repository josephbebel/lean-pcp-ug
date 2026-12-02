import UniqueGames.LongCodeMOO.Coordinates.Fiber.Factorization

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.Step

Paper-style discrete one-coordinate step for the MOO argument.

Fix a coordinate `i` and a base function `Qtilde` which is invariant on `i`-fibers.  The
linear and quadratic Taylor terms involving the smoothed `i`-block then satisfy the exact
local identities used in the one-coordinate replacement proof.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

def longCodeDirectCoordLinearDiscreteTerm
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (Qtilde : LongCodePoint q R → ℝ) :
    LongCodePoint q R → ℝ :=
  fun x =>
    deriv Ψ (Qtilde x) *
      longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x

def longCodeDirectCoordQuadraticDiscreteTerm
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (Qtilde : LongCodePoint q R → ℝ) :
    LongCodePoint q R → ℝ :=
  fun x =>
    (iteratedDeriv 2 Ψ (Qtilde x) / 2) *
      (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2

theorem avg_longCodeDirectCoordLinearDiscreteTerm_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (Qtilde : LongCodePoint q R → ℝ)
    (hQ : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      Qtilde (Function.update x i a) = Qtilde x) :
    Probability.avg (longCodeDirectCoordLinearDiscreteTerm
      (q := q) (R := R) γ d i h Ψ Qtilde) = 0 := by
  unfold longCodeDirectCoordLinearDiscreteTerm
  apply avg_mul_longCodeSmoothedLowDegreeCoordBlock_eq_zero_of_fiberInvariant'
    (q := q) (R := R) γ d i h
  intro x a
  simp [hQ]
theorem avg_longCodeDirectCoordQuadraticDiscreteTerm_eq_avg_fiberSecondMoment
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (Qtilde : LongCodePoint q R → ℝ)
    (hQ : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      Qtilde (Function.update x i a) = Qtilde x) :
    Probability.avg (longCodeDirectCoordQuadraticDiscreteTerm
      (q := q) (R := R) γ d i h Ψ Qtilde)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      (iteratedDeriv 2 Ψ (Qtilde x) / 2) *
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2)) := by
  unfold longCodeDirectCoordQuadraticDiscreteTerm
  apply avg_mul_longCodeSmoothedLowDegreeCoordBlock_sq_eq_avg_mul_fiberAvgSq_of_fiberInvariant
    (q := q) (R := R) γ d i h
  intro x a
  simp [hQ]
