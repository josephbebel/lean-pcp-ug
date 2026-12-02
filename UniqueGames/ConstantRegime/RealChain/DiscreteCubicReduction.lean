import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.LongCodeMOO.RealChain.AveragedCore
import UniqueGames.LongCodeMOO.RealChain.Gaussian.CubicIntegrable
import UniqueGames.ConstantRegime.RealChain.CoeffSqMass
import UniqueGames.ConstantRegime.MixedPrefix.OneCoord.ThirdMoment

/-!
# UniqueGames.ConstantRegime.RealChain.DiscreteCubicReduction

Discrete cubic reduction for the corrected real-basis replacement chain.

For fixed outer data `(x,y)`, the active discrete block is a function on `LongCodeValue q`, so
the one-dimensional estimate

`E |g|^3 ≤ sqrt(q) * (E g^2)^(3/2)`

applies. Using the exact second-moment identity for the corrected real-basis chain, this reduces
the discrete cubic bound to an averaged `3/2`-moment bound for the coefficient
square mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

lemma measurable_longCodePaperRealChainCoeffSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable (fun y => longCodePaperRealChainCoeffSqMass
      (q := q) (R := R) γ d k h x y) := by
  classical
  unfold longCodePaperRealChainCoeffSqMass
  refine Finset.measurable_sum _ ?_
  intro u hu
  exact (measurable_longCodePaperRealChainCoordCoeff
    (q := q) (R := R) γ d k h x u).pow_const 2

theorem longCodePaperRealChainDiscreteCubicMajorant_le_sqrt_q_mul_coeffSqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y
      ≤
    Real.sqrt q *
      (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^ (3 / 2 : ℝ) := by
  calc
    longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y
      ≤
    Real.sqrt q *
      (Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
          simpa [longCodePaperRealChainDiscreteCubicMajorant] using
            avg_abs_cube_le_sqrt_q_mul_avg_sq_rpow_threeHalves
              (q := q)
              (fun a : LongCodeValue q =>
                longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
                  (Function.update x k a) y)
    _ =
      Real.sqrt q *
        (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^ (3 / 2 : ℝ) := by
          rw [avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
            (q := q) (R := R) γ d k h x y]
          rfl

lemma integrable_longCodePaperRealChainCoeffSqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Integrable
      (fun y =>
        (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^ (3 / 2 : ℝ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  have hsq_meas :=
    measurable_longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x
  refine
    (integrable_longCodePaperRealChainDiscreteCubicMajorant
      (q := q) (R := R) γ d k h x).mono' ?_ ?_
  · exact
      ((Real.continuous_rpow_const (show 0 ≤ (3 / 2 : ℝ) by positivity)).measurable.comp
        hsq_meas).aestronglyMeasurable
  · refine ae_of_all _ ?_
    intro y
    have hsq_nonneg :
        0 ≤ longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y := by
      unfold longCodePaperRealChainCoeffSqMass
      exact Finset.sum_nonneg fun u _ => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hsq_nonneg _)]
    rw [longCodePaperRealChainCoeffSqMass]
    rw [← avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
      (q := q) (R := R) γ d k h x y]
    simpa [longCodePaperRealChainDiscreteCubicMajorant] using
      avg_sq_rpow_threeHalves_le_avg_abs_cube
        (fun a : LongCodeValue q =>
          longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) y)

theorem avg_gaussianMean_longCodePaperRealChainDiscreteCubicMajorant_le_sqrt_q_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y))
      ≤
    Real.sqrt q *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^ (3 / 2 : ℝ))) := by
  have hmono :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x y))
      ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Real.sqrt q *
              (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^
                (3 / 2 : ℝ))) := by
    exact Slice.avg_le_avg_of_mono (fun x _ => by
      have hdisc_int :=
        integrable_longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x
      have hsq_int :=
        (integrable_longCodePaperRealChainCoeffSqMass_rpow_threeHalves
          (q := q) (R := R) γ d k h x).const_mul (Real.sqrt q)
      have hpoint :
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealChainDiscreteCubicMajorant
              (q := q) (R := R) γ d k h x y)
          ≤
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Real.sqrt q *
                (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^
                  (3 / 2 : ℝ)) := by
        refine gaussianMean_mono_of_integrable _ hdisc_int hsq_int ?_
        intro y
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          longCodePaperRealChainDiscreteCubicMajorant_le_sqrt_q_mul_coeffSqMass_rpow_threeHalves
          (q := q) (R := R) γ d k h x y
      exact hpoint)
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x y))
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Real.sqrt q *
            (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^
              (3 / 2 : ℝ))) := hmono
    _ =
      Real.sqrt q *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^
                (3 / 2 : ℝ))) := by
          rw [show
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y =>
                  Real.sqrt q *
                    (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^
                      (3 / 2 : ℝ)))
            =
            Probability.avg (fun x : LongCodePoint q R =>
              Real.sqrt q *
                Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d k h x y) ^
                      (3 / 2 : ℝ))) by
            refine avg_congr ?_
            intro x
            unfold Gaussian.gaussianMean gaussianMean
            rw [MeasureTheory.integral_const_mul]]
          rw [Probability.avg_const_mul]

/-- Exact remaining discrete-hypercontractive target for the corrected real-basis chain. -/
def MooUniformQaryPaperRealChainCoeffMassBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d i h x y) ^ (3 / 2 : ℝ)))
          ≤
        ((8 * Real.sqrt q) ^ d / Real.sqrt q) *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperRealChainDiscreteCubicBound_of_coeffMass
    {q : ℕ} [NeZero q]
    (hmass : MooUniformQaryPaperRealChainCoeffMassBound q) :
    MooUniformQaryPaperRealChainDiscreteCubicBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d i h x y))
      ≤
    Real.sqrt q *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainCoeffSqMass (q := q) (R := R) γ d i h x y) ^ (3 / 2 : ℝ))) := by
          exact avg_gaussianMean_longCodePaperRealChainDiscreteCubicMajorant_le_sqrt_q_mul
            (q := q) (R := R) γ d i h
    _ ≤
      Real.sqrt q *
        (((8 * Real.sqrt q) ^ d / Real.sqrt q) *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
            gcongr
            exact hmass γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
    _ = (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          have hq_pos : 0 < (q : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have hsqrt_pos : 0 < Real.sqrt q := by
            exact Real.sqrt_pos.2 hq_pos
          field_simp [Real.sqrt_ne_zero'.2 hsqrt_pos]

end

end UniqueGames.ConstantRegime
