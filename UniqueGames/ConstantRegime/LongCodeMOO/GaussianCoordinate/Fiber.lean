import UniqueGames.ConstantRegime.Coordinates.Direct.GaussianStep

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.GaussianCoordinate.Fiber

Invariance of the Gaussian `i`-free part under updates of `i`-block coordinates.

This is the Gaussian analogue of `UniqueGames.LongCodeMOO.Coordinates.Fiber.Basic`.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators
open MeasureTheory
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

theorem longCodeCanonicalGaussianCoordFreePart_update_of_blockCoord
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (v : longCodeCanonicalGaussianIndex (q := q) (R := R) d)
    (hvi : ((v.1.1.1 : LongCodePoint q R) i) ≠ 0)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) (t : ℝ) :
    longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h
      (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t)
      =
    longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z := by
  unfold longCodeCanonicalGaussianCoordFreePart
  refine Finset.sum_congr rfl ?_
  intro u hu
  cases u with
  | none =>
      have hherm :
          hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d none)
              (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t)
            =
          hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d none) z := by
        simp [longCodeCanonicalGaussianMultiIndex, hermiteNormalizedMulti, hermiteMulti]
      rw [hherm]
  | some u =>
      have hui : ((u.1.1.1 : LongCodePoint q R) i) = 0 := by
        simpa using (Finset.mem_filter.mp hu).2
      have huv : u ≠ v := by
        intro hEq
        subst hEq
        exact hvi hui
      have hcoord :
          longCodeCanonicalGaussianEquiv (q := q) (R := R) d u
            ≠ longCodeCanonicalGaussianEquiv (q := q) (R := R) d v := by
        exact fun hEq => huv ((longCodeCanonicalGaussianEquiv (q := q) (R := R) d).injective hEq)
      have hherm :
          hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u))
              (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t)
            =
          hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u)) z := by
        unfold longCodeCanonicalGaussianMultiIndex
        unfold hermiteNormalizedMulti hermiteMulti mooSingleCoordMultiIndex
        refine congrArg (fun r =>
          r / ∏ x : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d),
            Real.sqrt
              (((if x = longCodeCanonicalGaussianEquiv (q := q) (R := R) d u then
                  longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R)
                else 0)).factorial : ℝ)) ?_
        refine Finset.prod_congr rfl ?_
        intro x hx
        by_cases hxu : x = longCodeCanonicalGaussianEquiv (q := q) (R := R) d u
        · subst hxu
          simp [Function.update, hcoord]
        · simp [hxu, Function.update]
      rw [hherm]

theorem gaussianMean_longCodeDirectCoordLinearGaussianTerm_freePart_eq_zero
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (hQ_meas :
      Measurable
        (fun z =>
          deriv Ψ (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z)))
    (hprod_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0 →
        Integrable
          (fun z =>
            deriv Ψ (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) *
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (longCodeDirectCoordLinearGaussianTerm
        (q := q) (R := R) d i h Ψ
        (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h)) = 0 := by
  apply gaussianMean_longCodeDirectCoordLinearGaussianTerm_eq_zero
    (q := q) (R := R) d i h Ψ
    (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h)
  · exact hQ_meas
  · intro v hvi z t
    exact longCodeCanonicalGaussianCoordFreePart_update_of_blockCoord
      (q := q) (R := R) d i h v hvi z t
  · intro v hvi
    exact hprod_int v hvi
