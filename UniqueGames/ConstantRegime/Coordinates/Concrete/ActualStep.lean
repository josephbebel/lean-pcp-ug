import UniqueGames.ConstantRegime.Coordinates.Direct.ActualStep
import UniqueGames.ConstantRegime.LongCodeMOO.GaussianCoordinate.QuadraticActual

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.ActualStep

Actual paper-style local identities for a mixed base `Qtilde`.

The paper local step is expressed around a quantity `Qtilde` that is independent of the active
coordinate block.  In the current development, the right way to state this is to let `Qtilde`
depend on both the discrete point `x` and the Gaussian point `z`, and require:

* discrete fiber invariance in `x` at the active coordinate `i`;
* Gaussian update invariance in `z` for every Gaussian coordinate belonging to the `i`-block.

This file turns those invariance hypotheses into the exact linear/quadratic cancellation
identities needed for the direct paper-style Taylor argument.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open MeasureTheory

noncomputable section

theorem avg_longCodeCanonicalCoordinateLinearDiscrete_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (Qtilde :
      LongCodePoint q R →
        (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (hQ :
      ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ,
          Qtilde (Function.update x i a) z = Qtilde x z)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    Probability.avg (fun x : LongCodePoint q R =>
      deriv Ψ (Qtilde x z) *
        longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) = 0 := by
  change Probability.avg
    (longCodeDirectCoordLinearDiscreteTerm
      (q := q) (R := R) γ d i h Ψ (fun x => Qtilde x z)) = 0
  exact avg_longCodeDirectCoordLinearDiscreteTerm_eq_zero
    (q := q) (R := R) γ d i h Ψ (fun x => Qtilde x z)
    (by
      intro x a
      exact hQ x a z)

theorem avg_longCodeCanonicalCoordinateQuadraticDiscrete_eq_avg_fiberSecondMoment
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (Qtilde :
      LongCodePoint q R →
        (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (hQ :
      ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ,
          Qtilde (Function.update x i a) z = Qtilde x z)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    Probability.avg (fun x : LongCodePoint q R =>
      (iteratedDeriv 2 Ψ (Qtilde x z) / 2) *
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      (iteratedDeriv 2 Ψ (Qtilde x z) / 2) *
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2)) := by
  change Probability.avg
      (longCodeDirectCoordQuadraticDiscreteTerm
        (q := q) (R := R) γ d i h Ψ (fun x => Qtilde x z))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      (iteratedDeriv 2 Ψ (Qtilde x z) / 2) *
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2))
  exact avg_longCodeDirectCoordQuadraticDiscreteTerm_eq_avg_fiberSecondMoment
    (q := q) (R := R) γ d i h Ψ (fun x => Qtilde x z)
    (by
      intro x a
      exact hQ x a z)

theorem gaussianMean_longCodeCanonicalCoordinateLinearGaussian_eq_zero
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (Qtilde :
      LongCodePoint q R →
        (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (x : LongCodePoint q R)
    (hQ_meas :
      Measurable (fun z => deriv Ψ (Qtilde x z)))
    (hQ_upd :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        (v.1.1.1 : LongCodePoint q R) i ≠ 0 →
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ, ∀ t : ℝ,
          Qtilde x (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t) =
            Qtilde x z)
    (hprod_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        (v.1.1.1 : LongCodePoint q R) i ≠ 0 →
        Integrable
          (fun z =>
            deriv Ψ (Qtilde x z) *
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R)
                    (v.1.1.1 : LongCodePoint q R))) z)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        deriv Ψ (Qtilde x z) *
          longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h z) = 0 := by
  change Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (longCodeDirectCoordLinearGaussianTerm
      (q := q) (R := R) d i h Ψ (fun z => Qtilde x z)) = 0
  exact gaussianMean_longCodeDirectCoordLinearGaussianTerm_eq_zero
    (q := q) (R := R) d i h Ψ (fun z => Qtilde x z)
    hQ_meas
    (by
      intro v hvi z t
      exact hQ_upd v hvi z t)
    hprod_int

theorem gaussianMean_longCodeCanonicalCoordinateQuadraticGaussian_eq_mean_mul_influence
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (Qtilde :
      LongCodePoint q R →
        (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (x : LongCodePoint q R)
    (hA_meas :
      Measurable (fun z => iteratedDeriv 2 Ψ (Qtilde x z) / 2))
    (hA_int :
      Integrable
        (fun z => iteratedDeriv 2 Ψ (Qtilde x z) / 2)
        (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)))
    (hA_upd :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        (v.1.1.1 : LongCodePoint q R) i ≠ 0 →
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ, ∀ t : ℝ,
          Qtilde x (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t) =
            Qtilde x z)
    (hdiag_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        (v.1.1.1 : LongCodePoint q R) i ≠ 0 →
        Integrable
          (fun z =>
            (iteratedDeriv 2 Ψ (Qtilde x z) / 2) *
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
            (iteratedDeriv 2 Ψ (Qtilde x z) / 2) *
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
        (iteratedDeriv 2 Ψ (Qtilde x z) / 2) *
          (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h z) ^ 2)
      =
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z => iteratedDeriv 2 Ψ (Qtilde x z) / 2) *
      longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  exact gaussianMean_mul_sq_longCodeCanonicalGaussianCoordBlock_eq_gaussianMean_mul_influence
    (q := q) (R := R) d i h
    (fun z => iteratedDeriv 2 Ψ (Qtilde x z) / 2)
    hA_meas hA_int
    (by
      intro v hvi z t
      simp [hA_upd v hvi z t])
    hdiag_int hoff_int

end

end UniqueGames.ConstantRegime
