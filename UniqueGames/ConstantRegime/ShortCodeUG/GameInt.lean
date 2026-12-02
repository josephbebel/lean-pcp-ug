import UniqueGames.ConstantRegime.ShortCodeUG.GameRat
import Mathlib.Data.Rat.Lemmas

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.GameInt

Denominator-clearing for the shortcode-level verifier game.

This file packages a single common denominator for all shortcode sample weights and turns the
rational weighted game into an integer-weighted finite sum.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Pair sample space for the shortcode verifier weights. -/
abbrev LongCodeVerifierTriplePointSample
    (q n : ℕ) [NeZero q] :=
  LongCodePoint q (n + 1) × LongCodePoint q (n + 1)

/-- A common denominator for all shortcode verifier triple weights. -/
def longCodeVerifierShortCodeCommonDen
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) : ℕ :=
  ∏ s : LongCodeVerifierTriplePointSample q n,
    (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ s.1 s.2).den

theorem longCodeVerifierTripleWeightRat_den_dvd_commonDen
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) (x y : LongCodePoint q (n + 1)) :
    (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y).den
      ∣
    longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ := by
  classical
  unfold longCodeVerifierShortCodeCommonDen
  simpa using
    (Finset.dvd_prod_of_mem
      (fun s : LongCodeVerifierTriplePointSample q n =>
        (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ s.1 s.2).den)
      (by simp : (x, y) ∈ (Finset.univ : Finset (LongCodeVerifierTriplePointSample q n))))

/-- Integer coefficient obtained by clearing all shortcode sample denominators at once. -/
def longCodeVerifierTripleMultiplicityInt
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) (x y : LongCodePoint q (n + 1)) : ℤ :=
  (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y).num *
    (((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ) /
      (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y).den : ℕ) : ℤ)

theorem longCodeVerifierTripleMultiplicityInt_cast
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) (x y : LongCodePoint q (n + 1)) :
    ((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y : ℤ) : ℚ)
      =
    (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) *
      longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y := by
  let w := longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y
  let M := longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ
  have hdiv : w.den ∣ M := by
    simpa [w, M] using
      (longCodeVerifierTripleWeightRat_den_dvd_commonDen (q := q) (n := n) G ρ x y)
  rcases hdiv with ⟨k, hk⟩
  have hquot : M / w.den = k := by
    rw [hk]
    simp [Nat.mul_comm]
  unfold longCodeVerifierTripleMultiplicityInt
  calc
    (((w.num * ((M / w.den : ℕ) : ℤ) : ℤ) : ℤ) : ℚ)
      = ((w.num : ℚ) * (k : ℚ)) := by
          rw [hquot]
          norm_num
    _ = (k : ℚ) * ((w.den : ℚ) * w) := by
          rw [Rat.den_mul_eq_num]
          ring
    _ = ((w.den * k : ℕ) : ℚ) * w := by
          norm_num [mul_assoc, mul_left_comm, mul_comm]
    _ = (M : ℚ) * w := by
          rw [hk]
    _ =
        (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) *
          longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y := by
          rfl

theorem longCodeVerifierTripleMultiplicityInt_count_cast
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) (x y : LongCodePoint q (n + 1)) (c : ℕ) :
    (((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y * c : ℤ) : ℤ) : ℚ)
      =
    (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) *
      (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y * c) := by
  calc
    (((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y * c : ℤ) : ℤ) : ℚ)
      =
        ((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y : ℤ) : ℚ) * (c : ℚ) := by
          norm_num
    _ =
        (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) *
          longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y * c := by
          rw [longCodeVerifierTripleMultiplicityInt_cast]
    _ =
        (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) *
          (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y * c) := by
          ring

theorem longCodeShortCodeCommonDen_mul_gameValue_eq_intWeightedTripleSum
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    (ρ : ℚ) (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
        longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ) L
      =
    ∑ u : G.U,
      ∑ x : LongCodePoint q (n + 1),
        ∑ y : LongCodePoint q (n + 1),
          ((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y *
            longCodeVerifierConstraintCount (q := q) (R := n + 1) G
              (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L)
              u x y : ℤ) : ℝ) := by
  rw [longCodeShortCodeGameValue_eq_ratWeightedTripleSum (q := q) (n := n) (D := D) G ρ L]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u hu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y hy
  calc
    ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
        ↑(longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
          ↑(longCodeVerifierConstraintCount (q := q) (R := n + 1) G
            (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L) u x y))
      =
        (((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) *
          (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
            longCodeVerifierConstraintCount (q := q) (R := n + 1) G
              (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L) u x y) : ℚ) : ℝ) := by
          norm_num [Rat.cast_mul, Rat.cast_natCast]
    _ =
        ((((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y *
          longCodeVerifierConstraintCount (q := q) (R := n + 1) G
            (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L) u x y : ℤ) : ℤ) : ℚ) : ℝ) := by
          rw [← longCodeVerifierTripleMultiplicityInt_count_cast]
    _ =
        ((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y *
          longCodeVerifierConstraintCount (q := q) (R := n + 1) G
            (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L) u x y : ℤ) : ℝ) := by
          norm_num

end

end UniqueGames.ConstantRegime
