import UniqueGames.LongCodeMOO.GaussianCoordinate.BlockMean

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.GaussianStep

Paper-style Gaussian one-coordinate step for the MOO argument.

This is the Gaussian counterpart of `LongCodeMOODirectCoordinateStep.lean`: given a base
function `Qtilde` which is invariant under updates of every Gaussian coordinate belonging to
the `i`-block, the linear Gaussian Taylor term has mean `0`.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open MeasureTheory

noncomputable section

def longCodeDirectCoordLinearGaussianTerm
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (Qtilde :
      (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ) :
    (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
  fun z =>
    deriv Ψ (Qtilde z) *
      longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h z

theorem gaussianMean_longCodeDirectCoordLinearGaussianTerm_eq_zero
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (Qtilde :
      (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (hQ_meas : Measurable (fun z => deriv Ψ (Qtilde z)))
    (hQ_upd :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0 →
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ, ∀ t : ℝ,
          Qtilde (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t) =
            Qtilde z)
    (hprod_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0 →
        Integrable
          (fun z =>
            deriv Ψ (Qtilde z) *
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (longCodeDirectCoordLinearGaussianTerm (q := q) (R := R) d i h Ψ Qtilde) = 0 := by
  unfold longCodeDirectCoordLinearGaussianTerm
  apply gaussianMean_mul_longCodeCanonicalGaussianCoordBlock_eq_zero_of_update_invariant
    (q := q) (R := R) d i h (fun z => deriv Ψ (Qtilde z))
  · exact hQ_meas
  · intro v hvi z t
    simp [hQ_upd v hvi z t]
  · intro v hvi
    exact hprod_int v hvi
