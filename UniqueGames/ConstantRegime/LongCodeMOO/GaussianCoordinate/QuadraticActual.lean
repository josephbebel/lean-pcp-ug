import UniqueGames.ConstantRegime.LongCodeMOO.GaussianCoordinate.BlockSquare
import UniqueGames.ConstantRegime.LongCodeMOO.GaussianCoordinate.Fiber

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.GaussianCoordinate.QuadraticActual

Actual Gaussian quadratic factorization for the canonical free/block decomposition.

This is the quadratic analogue of
`ConstantRegime.LongCodeMOO.Gaussian.CoordinateFiber.lean`: the coefficient is the real
Taylor factor coming from the Gaussian free part, and the quadratic block term factors
through the low-degree influence at the chosen coordinate.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open MeasureTheory

noncomputable section

theorem gaussianMean_longCodeDirectCoordQuadraticGaussianTerm_freePart_eq_mean_mul_influence
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (hA_meas :
      Measurable
        (fun z =>
          iteratedDeriv 2 Ψ
            (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) / 2))
    (hA_int :
      Integrable
        (fun z =>
          iteratedDeriv 2 Ψ
            (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) / 2)
        (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)))
    (hdiag_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        (v.1.1.1 : LongCodePoint q R) i ≠ 0 →
        Integrable
          (fun z =>
            (iteratedDeriv 2 Ψ
                (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) / 2) *
              (hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R)
                    (v.1.1.1 : LongCodePoint q R))) z) ^ 2)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1)))
    (hoff_int :
      ∀ v w : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        (v.1.1.1 : LongCodePoint q R) i ≠ 0 →
        (w.1.1.1 : LongCodePoint q R) i ≠ 0 →
        v ≠ w →
        Integrable
          (fun z =>
            (iteratedDeriv 2 Ψ
                (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) / 2) *
              (hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R)
                    (v.1.1.1 : LongCodePoint q R))) z) *
              (hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d w)
                  (longCodeDegree (q := q) (R := R)
                    (w.1.1.1 : LongCodePoint q R))) z))
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        (iteratedDeriv 2 Ψ
            (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) / 2) *
          (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h z) ^ 2)
      =
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        iteratedDeriv 2 Ψ
          (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) / 2) *
      longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  exact gaussianMean_mul_sq_longCodeCanonicalGaussianCoordBlock_eq_gaussianMean_mul_influence
    (q := q) (R := R) d i h
    (fun z =>
      iteratedDeriv 2 Ψ
        (longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z) / 2)
    hA_meas hA_int
    (by
      intro v hvi z t
      simp
      rw [longCodeCanonicalGaussianCoordFreePart_update_of_blockCoord
        (q := q) (R := R) d i h v hvi z t])
    hdiag_int hoff_int

end

end UniqueGames.ConstantRegime
