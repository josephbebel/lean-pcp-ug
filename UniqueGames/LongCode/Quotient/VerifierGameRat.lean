import UniqueGames.LongCode.Quotient.VerifierGame
import Mathlib.Algebra.Algebra.Rat

/-!
# Rational weights for the quotient verifier game

Rational weights for the quotient-level long-code verifier game.

This file defines the verifier kernel and triple-sample weights directly in `ℚ` and proves that
their real casts recover the real-valued quotient-game weights, so that the quotient-game value
is a sum of rational weights times integer constraint counts
(`longCodeQuotientGameValue_eq_ratWeightedTripleSum`). This is the form needed to clear
denominators and turn the weighted verifier into a finite multigraph instance.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Rational version of the one-coordinate `ρ`-noise kernel. -/
def longCodeCoordKernelRat
    {q : ℕ} [NeZero q] (ρ : ℚ) (x y : LongCodeValue q) : ℚ :=
  if y = x then ρ + (1 - ρ) / q else (1 - ρ) / q

theorem longCodeCoordKernelRat_cast
    {q : ℕ} [NeZero q] (ρ : ℚ) (x y : LongCodeValue q) :
    ((longCodeCoordKernelRat (q := q) ρ x y : ℚ) : ℝ)
      =
    longCodeCoordKernel (q := q) (ρ : ℝ) x y := by
  by_cases h : y = x
  · simp [longCodeCoordKernelRat, longCodeCoordKernel, h]
  · simp [longCodeCoordKernelRat, longCodeCoordKernel, h]

/-- Rational version of the product kernel on the `q`-ary cube. -/
def longCodeKernelRat
    {q R : ℕ} [NeZero q] (ρ : ℚ) (x y : LongCodePoint q R) : ℚ :=
  ∏ i, longCodeCoordKernelRat (q := q) ρ (x i) (y i)

theorem longCodeKernelRat_cast
    {q R : ℕ} [NeZero q] (ρ : ℚ) (x y : LongCodePoint q R) :
    ((longCodeKernelRat (q := q) (R := R) ρ x y : ℚ) : ℝ)
      =
    longCodeKernel (q := q) (R := R) (ρ : ℝ) x y := by
  simp [longCodeKernelRat, longCodeKernel, longCodeCoordKernelRat_cast]

/-- The rational weight of a triple `(u, x, y)` in the quotient game: the noise kernel `K_ρ(x, y)`
divided by `|U| · q^R · D²`. It does not depend on `u`. -/
def longCodeVerifierTripleWeightRat
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (ρ : ℚ) (x y : LongCodePoint q R) : ℚ :=
  longCodeKernelRat (q := q) (R := R) ρ x y *
    ((Fintype.card G.U : ℚ)⁻¹) *
    ((Fintype.card (LongCodePoint q R) : ℚ)⁻¹) *
    ((Fintype.card (Fin D × Fin D) : ℚ)⁻¹)

theorem longCodeVerifierTripleWeightRat_cast
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (ρ : ℚ) (x y : LongCodePoint q R) :
    ((longCodeVerifierTripleWeightRat (q := q) (R := R) G ρ x y : ℚ) : ℝ)
      =
    longCodeKernel (q := q) (R := R) (ρ : ℝ) x y *
      ((Fintype.card G.U : ℝ)⁻¹) *
      ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹) *
      ((Fintype.card (Fin D × Fin D) : ℝ)⁻¹) := by
  simp [longCodeVerifierTripleWeightRat, longCodeKernelRat_cast, mul_assoc, mul_left_comm, mul_comm]

/-- For rational `ρ`, the quotient-game value is the sum over `(u, x, y)` of the rational triple
weight times the number of accepted edge pairs `(k₁, k₂)`. -/
theorem longCodeQuotientGameValue_eq_ratWeightedTripleSum
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℚ) (L : LongCodeQuotientLabelFamily (q := q) G) :
    longCodeQuotientGameValue (q := q) (R := R) G (ρ : ℝ) L
      =
    ∑ u : G.U,
      ∑ x : LongCodePoint q R,
        ∑ y : LongCodePoint q R,
          ((longCodeVerifierTripleWeightRat (q := q) (R := R) G ρ x y *
            longCodeVerifierConstraintCount (q := q) (R := R) G L u x y : ℚ) : ℝ) := by
  rw [longCodeQuotientGameValue_eq_weightedTripleSum (q := q) (R := R) (D := D) G (ρ : ℝ) L]
  refine Finset.sum_congr rfl ?_
  intro u hu
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.sum_congr rfl ?_
  intro y hy
  rw [Rat.cast_mul, Rat.cast_natCast]
  rw [longCodeVerifierTripleWeightRat_cast]
  ring

end

end
end UniqueGames
