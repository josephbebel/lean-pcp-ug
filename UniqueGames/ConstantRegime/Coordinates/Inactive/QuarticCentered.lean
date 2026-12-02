import UniqueGames.ConstantRegime.Coordinates.Inactive.Quartic
import UniqueGames.ConstantRegime.Coordinates.Inactive.DiscreteImMass

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.QuarticCentered

Sharper pointwise reduction for the `q`-linked weighted base-deviation mass.

The uncentered quartic reduction bounds the weighted real second moment by the full quartic discrete
evaluation. Averaged over the inactive slice, that is too coarse: it retains the pure base term
`((B - 1 / q)^4) / 6`, which is not tied to the active coordinate `i`.

This file isolates the centered quartic increment

`QuarticEval - QuarticBase`,

and bounds the weighted real second moment by three times this increment. Adding the exact
weighted discrete imaginary-mass term gives the upper integrand

`3 * (QuarticEval - QuarticBase) + DiscreteImMass`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The inactive-slice pure base quartic term `((B - 1 / q)^4) / 6`. -/
def longCodePaperCoordinateInactiveBaseDeviationQuarticBaseIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  longCodePaperCoordinateBaseDeviationQuarticTest q
    (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0)

/-- The quartic increment after subtracting the pure base term. -/
def longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
      (q := q) (R := R) γ d k h x yr -
    longCodePaperCoordinateInactiveBaseDeviationQuarticBaseIntegrand
      (q := q) (R := R) γ d k h x yr

lemma abs_two_thirds_mul_longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    |(2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          (q := q) (R := R) γ d k h x yr|
      ≤
    (2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          (q := q) (R := R) γ d k h x yr +
      ((1 : ℝ) / 6) *
        longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
          (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  have hpoint :
      ∀ a : LongCodeValue q,
        |(2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (3 : ℕ))|
          ≤
        (2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) ^ (2 : ℕ) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (2 : ℕ)) +
          ((1 : ℝ) / 6) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (4 : ℕ) := by
    intro a
    let δ :=
      longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z0
    let u : ℝ := |B - 1 / (q : ℝ)|
    let v : ℝ := |δ|
    have hpoly :
        (2 / 3 : ℝ) * u * v ^ (3 : ℕ)
          ≤
        (2 / 3 : ℝ) * u ^ (2 : ℕ) * v ^ (2 : ℕ) +
          ((1 : ℝ) / 6) * v ^ (4 : ℕ) := by
      have hsquare : 0 ≤ (2 * u * v - v ^ (2 : ℕ)) ^ (2 : ℕ) := by positivity
      nlinarith
    have hleft :
        |(2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) * δ ^ (3 : ℕ))|
          =
        (2 / 3 : ℝ) * u * v ^ (3 : ℕ) := by
      unfold u v
      rw [abs_mul, abs_mul, abs_pow]
      norm_num
      ring
    have hright :
        (2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) ^ (2 : ℕ) * δ ^ (2 : ℕ)) +
            ((1 : ℝ) / 6) * δ ^ (4 : ℕ)
          =
        (2 / 3 : ℝ) * u ^ (2 : ℕ) * v ^ (2 : ℕ) +
          ((1 : ℝ) / 6) * v ^ (4 : ℕ) := by
      unfold u v
      have hB2 : (B - 1 / (q : ℝ)) ^ (2 : ℕ) = |B - 1 / (q : ℝ)| ^ (2 : ℕ) := by
        rw [← sq_abs]
      have hδ2 : δ ^ (2 : ℕ) = |δ| ^ (2 : ℕ) := by
        rw [← sq_abs]
      have hδ4 : δ ^ (4 : ℕ) = |δ| ^ (4 : ℕ) := by
        calc
          δ ^ (4 : ℕ) = (δ ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
          _ = (|δ| ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [hδ2]
          _ = |δ| ^ (4 : ℕ) := by ring
      rw [hB2, hδ2, hδ4]
      ring
    rw [hleft, hright]
    exact hpoly
  have havg_bound :
      Probability.avg (fun a : LongCodeValue q =>
        |(2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) *
          (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (3 : ℕ))|)
        ≤
      (2 / 3 : ℝ) *
          longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
            (q := q) (R := R) γ d k h x yr +
        ((1 : ℝ) / 6) *
          longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
            (q := q) (R := R) γ d k h x yr := by
    calc
      Probability.avg (fun a : LongCodeValue q =>
        |(2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) *
          (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (3 : ℕ))|)
        ≤
      Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) ^ (2 : ℕ) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (2 : ℕ)) +
          ((1 : ℝ) / 6) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (4 : ℕ)) := by
          exact Probability.avg_le_avg hpoint
    _ =
      (2 / 3 : ℝ) *
          longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
            (q := q) (R := R) γ d k h x yr +
        ((1 : ℝ) / 6) *
          longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
            (q := q) (R := R) γ d k h x yr := by
          let blockSq : LongCodeValue q → ℝ := fun a =>
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (2 : ℕ)
          let blockFourth : LongCodeValue q → ℝ := fun a =>
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (4 : ℕ)
          have hreal_avg :
              Probability.avg (fun a : LongCodeValue q =>
                (B - 1 / (q : ℝ)) ^ (2 : ℕ) * blockSq a)
                =
              (B - 1 / (q : ℝ)) ^ (2 : ℕ) * Probability.avg blockSq := by
            simpa [blockSq] using
              (Probability.avg_const_mul
                (f := blockSq) (c := (B - 1 / (q : ℝ)) ^ (2 : ℕ)))
          have hfourth_avg :
              Probability.avg (fun a : LongCodeValue q =>
                ((1 : ℝ) / 6) * blockFourth a)
                =
              Probability.avg blockFourth * ((1 : ℝ) / 6) := by
            calc
              Probability.avg (fun a : LongCodeValue q =>
                  ((1 : ℝ) / 6) * blockFourth a)
                =
              Probability.avg (fun a : LongCodeValue q =>
                  blockFourth a * ((1 : ℝ) / 6)) := by
                    refine avg_congr ?_
                    intro a
                    ring
              _ = Probability.avg blockFourth * ((1 : ℝ) / 6) := by
                    simpa using
                      (Probability.avg_mul_const (f := blockFourth)
                        (c := (1 : ℝ) / 6)).symm
          rw [Probability.avg_add, Probability.avg_const_mul, hreal_avg, hfourth_avg]
          unfold longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          unfold longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
          dsimp [z0, B]
          ring
  calc
    |(2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          (q := q) (R := R) γ d k h x yr|
      =
    |Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) *
          (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (3 : ℕ)))| := by
          unfold longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          dsimp [z0, B]
          rw [Probability.avg_const_mul, Probability.avg_const_mul]
    _ ≤
    Probability.avg (fun a : LongCodeValue q =>
      |(2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) *
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z0) ^ (3 : ℕ))|) := by
          exact Probability.abs_avg_le_avg_abs _
    _ ≤
    (2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          (q := q) (R := R) γ d k h x yr +
      ((1 : ℝ) / 6) *
        longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
          (q := q) (R := R) γ d k h x yr := havg_bound

theorem longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand_le_three_mul_quarticCentered
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr
      ≤
    3 *
      longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredIntegrand
        (q := q) (R := R) γ d k h x yr := by
  let realTerm :=
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
      (q := q) (R := R) γ d k h x yr
  let centeredTerm :=
    longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredIntegrand
      (q := q) (R := R) γ d k h x yr
  let cubicCross :=
    longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
      (q := q) (R := R) γ d k h x yr
  let fourthTerm :=
    longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
      (q := q) (R := R) γ d k h x yr
  have hfourth_nonneg : 0 ≤ fourthTerm := by
    unfold fourthTerm longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
    exact Probability.avg_nonneg fun a => by positivity
  have hcross_step :
      -((2 / 3 : ℝ) * cubicCross)
        ≤
      (2 / 3 : ℝ) * realTerm + ((1 : ℝ) / 6) * fourthTerm := by
    have habs :=
      abs_two_thirds_mul_longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand_le
        (q := q) (R := R) γ d k h x yr
    have hneg_le : -((2 / 3 : ℝ) * cubicCross) ≤ |(2 / 3 : ℝ) * cubicCross| := by
      exact neg_le_abs _
    exact le_trans hneg_le habs
  have hcentered :
      centeredTerm = realTerm + (2 / 3 : ℝ) * cubicCross + ((1 : ℝ) / 6) * fourthTerm := by
    unfold centeredTerm longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredIntegrand
    rw [longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand_eq_base_add_realSecondMoment_add_cubicCross_add_fourth
      (q := q) (R := R) γ d k h x yr]
    unfold longCodePaperCoordinateInactiveBaseDeviationQuarticBaseIntegrand
    ring
  linarith

theorem longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_three_mul_quarticCentered_add_discreteImMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr
      ≤
    3 *
      longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredIntegrand
        (q := q) (R := R) γ d k h x yr +
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr := by
  calc
    longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr
      =
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr +
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr := by
          exact
            longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_eq_realSecondMoment_add_discreteImMass
              (q := q) (R := R) γ d k h x yr
    _ ≤
    3 *
      longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredIntegrand
        (q := q) (R := R) γ d k h x yr +
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr := by
          gcongr
          exact
            longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand_le_three_mul_quarticCentered
              (q := q) (R := R) γ d k h x yr

end

end UniqueGames.ConstantRegime
