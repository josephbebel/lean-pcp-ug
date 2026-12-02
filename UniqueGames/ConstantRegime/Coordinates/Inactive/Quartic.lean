import UniqueGames.ConstantRegime.Coordinates.Inactive.BaseDeviationDecomposition

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.Quartic

Quartic actual-step reduction for the real-second-moment part of the inactive-slice weighted
base-deviation mass.

The decomposition file shows that the weighted base-deviation mass splits into:

* a weighted real second moment of the discrete active block;
* a weighted discrete imaginary-mass term.

This file attacks the first term with the special quartic test

`Ψ₄(t) = (t - 1 / q)^4 / 6`.

For this test, the quadratic coefficient is exactly `(t - 1 / q)^2`, so the real-second-moment
term becomes the quadratic piece of the paper-coordinate actual step. We also record the exact
quartic expansion and the resulting pointwise upper bound by:

* the quartic discrete eval, and
* the existing discrete cubic majorant.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Centered quartic test around the baseline `1 / q`. -/
def longCodePaperCoordinateBaseDeviationQuarticTest
    (q : ℕ) [NeZero q] (t : ℝ) : ℝ :=
  (t - 1 / (q : ℝ)) ^ (4 : ℕ) / 6

/-- Inactive-slice quartic discrete eval for the centered quartic test. -/
def longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h
    (longCodePaperCoordinateBaseDeviationQuarticTest q) x z0

/-- Inactive-slice centered cubic cross term appearing in the exact quartic expansion. -/
def longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  (B - 1 / (q : ℝ)) *
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z0) ^ (3 : ℕ))

/-- Inactive-slice fourth moment of the discrete active block. -/
def longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  Probability.avg (fun a : LongCodeValue q =>
    (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z0) ^ (4 : ℕ))

lemma iteratedDeriv_two_longCodePaperCoordinateBaseDeviationQuarticTest
    {q : ℕ} [NeZero q]
    (t : ℝ) :
    iteratedDeriv 2 (longCodePaperCoordinateBaseDeviationQuarticTest q) t / 2
      =
    (t - 1 / (q : ℝ)) ^ (2 : ℕ) := by
  let c : ℝ := 1 / (q : ℝ)
  have hpow :
      iteratedDeriv 2 (fun s : ℝ => (s - c) ^ (4 : ℕ)) t
        =
      12 * (t - c) ^ (2 : ℕ) := by
    calc
      iteratedDeriv 2 (fun s : ℝ => (s - c) ^ (4 : ℕ)) t
        =
      iteratedDeriv 2 (fun s : ℝ => s ^ (4 : ℕ)) (t - c) := by
          simpa [c] using
            congrFun
              (iteratedDeriv_comp_sub_const
                (𝕜 := ℝ) (n := 2) (f := fun s : ℝ => s ^ (4 : ℕ)) c) t
      _ = 12 * (t - c) ^ (2 : ℕ) := by
          norm_num [iteratedDeriv_pow]
  calc
    iteratedDeriv 2 (longCodePaperCoordinateBaseDeviationQuarticTest q) t / 2
      =
    (iteratedDeriv 2 (fun s : ℝ => (s - c) ^ (4 : ℕ)) t / 6) / 2 := by
        change (iteratedDeriv 2 (fun s : ℝ => (s - c) ^ (4 : ℕ) / 6) t) / 2 =
          (iteratedDeriv 2 (fun s : ℝ => (s - c) ^ (4 : ℕ)) t / 6) / 2
        rw [iteratedDeriv_div_const]
    _ = ((12 * (t - c) ^ (2 : ℕ)) / 6) / 2 := by rw [hpow]
    _ = (t - c) ^ (2 : ℕ) := by ring

theorem longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand_eq_quarticQuadraticCorrection
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr
      =
    longCodePaperCoordinateDiscreteQuadraticApprox
        (q := q) (R := R) γ d k h
        (longCodePaperCoordinateBaseDeviationQuarticTest q)
        x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) -
      longCodePaperCoordinateBaseDeviationQuarticTest q
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  unfold longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
  unfold longCodePaperCoordinateDiscreteQuadraticApprox
  dsimp [z0, B]
  rw [iteratedDeriv_two_longCodePaperCoordinateBaseDeviationQuarticTest (q := q) B]
  ring

theorem longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand_eq_base_add_realSecondMoment_add_cubicCross_add_fourth
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
        (q := q) (R := R) γ d k h x yr
      =
    longCodePaperCoordinateBaseDeviationQuarticTest q
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) +
      longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr +
      (2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          (q := q) (R := R) γ d k h x yr +
      ((1 : ℝ) / 6) *
        longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
          (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let u : ℝ := B - 1 / (q : ℝ)
  let Δ : LongCodeValue q → ℝ := fun a =>
    longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z0
  have hpoly :
      ∀ a : LongCodeValue q,
        longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h
          (Function.update x k a) z0
          =
        B + Δ a := by
    intro a
    dsimp [Δ, B]
    rw [longCodePaperCoordinateDiscretePoly_eq_base_add_block]
    simp [longCodePaperCoordinateBase_update_discrete_active]
  have hzero :
      Probability.avg Δ = 0 := by
    simpa [Δ] using
      avg_longCodePaperCoordinateDiscreteBlock_update_eq_zero
        (q := q) (R := R) γ d k h x z0
  have hlin :
      Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * (u ^ (3 : ℕ) * Δ a)) = 0 := by
    rw [Probability.avg_const_mul, Probability.avg_const_mul]
    simp [hzero]
  have hreal :
      Probability.avg (fun a : LongCodeValue q =>
        u ^ (2 : ℕ) * (Δ a) ^ (2 : ℕ))
        =
      longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr := by
    rw [Probability.avg_const_mul]
    unfold longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
    dsimp [z0, B, u, Δ]
  have hcubic :
      Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * (u * (Δ a) ^ (3 : ℕ)))
        =
      (2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          (q := q) (R := R) γ d k h x yr := by
    unfold longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
    dsimp [z0, B, u, Δ]
    rw [Probability.avg_const_mul, Probability.avg_const_mul]
  have hfourth_avg :
      Probability.avg (fun a : LongCodeValue q =>
        ((1 : ℝ) / 6) * (Δ a) ^ (4 : ℕ))
        =
      ((1 : ℝ) / 6) *
        longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
          (q := q) (R := R) γ d k h x yr := by
    unfold longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
    dsimp [z0, Δ]
    rw [Probability.avg_const_mul]
  unfold longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
  unfold longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
  unfold longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
  dsimp [z0, B, u, Δ]
  calc
    longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h
        (longCodePaperCoordinateBaseDeviationQuarticTest q) x z0
      =
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperCoordinateBaseDeviationQuarticTest q (B + Δ a)) := by
        unfold longCodePaperCoordinateDiscreteEval
        refine Probability.avg_eq_of_const ?_
        intro a
        simp [hpoly a]
    _ =
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperCoordinateBaseDeviationQuarticTest q B +
        (2 / 3 : ℝ) * (u ^ (3 : ℕ) * Δ a) +
        u ^ (2 : ℕ) * (Δ a) ^ (2 : ℕ) +
        (2 / 3 : ℝ) * (u * (Δ a) ^ (3 : ℕ)) +
        ((1 : ℝ) / 6) * (Δ a) ^ (4 : ℕ)) := by
        refine Probability.avg_eq_of_const ?_
        intro a
        simp [longCodePaperCoordinateBaseDeviationQuarticTest, u]
        ring
    _ =
    Probability.avg (fun _ : LongCodeValue q =>
      longCodePaperCoordinateBaseDeviationQuarticTest q B) +
      Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * (u ^ (3 : ℕ) * Δ a)) +
      Probability.avg (fun a : LongCodeValue q =>
        u ^ (2 : ℕ) * (Δ a) ^ (2 : ℕ)) +
      Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * (u * (Δ a) ^ (3 : ℕ))) +
      Probability.avg (fun a : LongCodeValue q =>
        ((1 : ℝ) / 6) * (Δ a) ^ (4 : ℕ)) := by
        repeat rw [Probability.avg_add]
    _ =
    longCodePaperCoordinateBaseDeviationQuarticTest q B +
      Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * (u ^ (3 : ℕ) * Δ a)) +
      Probability.avg (fun a : LongCodeValue q =>
        u ^ (2 : ℕ) * (Δ a) ^ (2 : ℕ)) +
      Probability.avg (fun a : LongCodeValue q =>
        (2 / 3 : ℝ) * (u * (Δ a) ^ (3 : ℕ))) +
      Probability.avg (fun a : LongCodeValue q =>
        ((1 : ℝ) / 6) * (Δ a) ^ (4 : ℕ)) := by
        rw [Probability.avg_const]
    _ =
    longCodePaperCoordinateBaseDeviationQuarticTest q B +
      0 +
      longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr +
      (2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          (q := q) (R := R) γ d k h x yr +
      ((1 : ℝ) / 6) *
        longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
          (q := q) (R := R) γ d k h x yr := by
        rw [hlin, hreal, hcubic, hfourth_avg]
    _ =
    longCodePaperCoordinateBaseDeviationQuarticTest q B +
      longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr +
      (2 / 3 : ℝ) *
        longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          (q := q) (R := R) γ d k h x yr +
      ((1 : ℝ) / 6) *
        longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
          (q := q) (R := R) γ d k h x yr := by
        ring

theorem longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand_le_quarticEval_add_weightedCubic
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr
      ≤
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
        (q := q) (R := R) γ d k h x yr +
      (2 / 3 : ℝ) *
        |longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) -
          1 / (q : ℝ)| *
        longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let cubicCross :=
    longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
      (q := q) (R := R) γ d k h x yr
  have hquartic :
      0 ≤ longCodePaperCoordinateBaseDeviationQuarticTest q B := by
    unfold longCodePaperCoordinateBaseDeviationQuarticTest
    positivity
  have hfourth :
      0 ≤ longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
        (q := q) (R := R) γ d k h x yr := by
    unfold longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
    exact Probability.avg_nonneg fun a => by positivity
  have hcross_abs :
      |cubicCross|
        ≤
      |B - 1 / (q : ℝ)| *
        longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z0 := by
    unfold cubicCross
    unfold longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
    have havg :
        |Probability.avg (fun a : LongCodeValue q =>
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (3 : ℕ))|
          ≤
        Probability.avg (fun a : LongCodeValue q =>
          |(longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (3 : ℕ)|) := by
      exact Probability.abs_avg_le_avg_abs _
    calc
      |(B - 1 / (q : ℝ)) *
          Probability.avg (fun a : LongCodeValue q =>
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (3 : ℕ))|
        =
      |B - 1 / (q : ℝ)| *
        |Probability.avg (fun a : LongCodeValue q =>
          (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (3 : ℕ))| := by
          rw [abs_mul]
      _ ≤
      |B - 1 / (q : ℝ)| *
        Probability.avg (fun a : LongCodeValue q =>
          |(longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (3 : ℕ)|) := by
          gcongr
      _ =
      |B - 1 / (q : ℝ)| *
        longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z0 := by
          congr 2
          funext a
          rw [abs_pow]
  have hEq :=
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand_eq_base_add_realSecondMoment_add_cubicCross_add_fourth
      (q := q) (R := R) γ d k h x yr
  have hstep :
      longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          (q := q) (R := R) γ d k h x yr
        ≤
      longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
          (q := q) (R := R) γ d k h x yr +
        (2 / 3 : ℝ) * |cubicCross| := by
    have hfourth_term :
        0 ≤ ((1 : ℝ) / 6) *
          longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
            (q := q) (R := R) γ d k h x yr := by
      positivity
    have hcross_bound :
        -(2 / 3 : ℝ) * cubicCross ≤ (2 / 3 : ℝ) * |cubicCross| := by
      have hnonneg : 0 ≤ (2 / 3 : ℝ) := by norm_num
      calc
        -(2 / 3 : ℝ) * cubicCross = (2 / 3 : ℝ) * (-cubicCross) := by ring
        _ ≤ (2 / 3 : ℝ) * |cubicCross| := by
            gcongr
            exact neg_le_abs cubicCross
    linarith [hEq, hquartic, hfourth_term, hcross_bound]
  calc
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr
      ≤
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
        (q := q) (R := R) γ d k h x yr +
      (2 / 3 : ℝ) * |cubicCross| := hstep
    _ ≤
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
        (q := q) (R := R) γ d k h x yr +
      (2 / 3 : ℝ) *
        (|B - 1 / (q : ℝ)| *
          longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x z0) := by
          gcongr
    _ = _ := by ring

theorem longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand_le_three_mul_quarticEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr
      ≤
    3 *
      longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
        (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let realTerm :=
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
      (q := q) (R := R) γ d k h x yr
  let quarticEval :=
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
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
  have hcross_young :
      |(2 / 3 : ℝ) * cubicCross|
        ≤
      (2 / 3 : ℝ) * realTerm + ((1 : ℝ) / 6) * fourthTerm := by
    unfold cubicCross realTerm fourthTerm
    unfold longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
    unfold longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
    unfold longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
    dsimp [z0, B]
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
        (2 / 3 : ℝ) * realTerm + ((1 : ℝ) / 6) * fourthTerm := by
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
        (2 / 3 : ℝ) * realTerm + ((1 : ℝ) / 6) * fourthTerm := by
            unfold realTerm fourthTerm
            dsimp [z0, B]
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
            rw [Probability.avg_add, Probability.avg_const_mul]
            have hfourth_avg :
                Probability.avg (fun a : LongCodeValue q =>
                  ((1 : ℝ) / 6) * blockFourth a)
                  =
                Probability.avg blockFourth *
                  ((1 : ℝ) / 6) := by
              calc
                Probability.avg (fun a : LongCodeValue q =>
                    ((1 : ℝ) / 6) * blockFourth a)
                  =
                Probability.avg (fun a : LongCodeValue q =>
                    blockFourth a * ((1 : ℝ) / 6)) := by
                      refine avg_congr ?_
                      intro a
                      ring
                _ =
                Probability.avg blockFourth *
                  ((1 : ℝ) / 6) := by
                      simpa using
                        (Probability.avg_mul_const (f := blockFourth)
                          (c := (1 : ℝ) / 6)).symm
            rw [hreal_avg, hfourth_avg]
            unfold longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
            unfold longCodePaperCoordinateInactiveBaseDeviationFourthMomentIntegrand
            dsimp [z0, B]
            ring
    calc
      |(2 / 3 : ℝ) * cubicCross|
        =
      |Probability.avg (fun a : LongCodeValue q =>
          (2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z0) ^ (3 : ℕ)))| := by
          unfold cubicCross longCodePaperCoordinateInactiveBaseDeviationCubicCrossIntegrand
          dsimp [z0, B]
          rw [Probability.avg_const_mul, Probability.avg_const_mul]
      _ ≤
      Probability.avg (fun a : LongCodeValue q =>
        |(2 / 3 : ℝ) * ((B - 1 / (q : ℝ)) *
          (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (3 : ℕ))|) := by
          exact Probability.abs_avg_le_avg_abs _
      _ ≤ (2 / 3 : ℝ) * realTerm + ((1 : ℝ) / 6) * fourthTerm := havg_bound
  have hEq :=
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand_eq_base_add_realSecondMoment_add_cubicCross_add_fourth
      (q := q) (R := R) γ d k h x yr
  have hquartic_nonneg :
      0 ≤ longCodePaperCoordinateBaseDeviationQuarticTest q B := by
    unfold longCodePaperCoordinateBaseDeviationQuarticTest
    positivity
  have hmain :
      realTerm ≤ quarticEval + (2 / 3 : ℝ) * realTerm := by
    have hcross_step :
        -((2 / 3 : ℝ) * cubicCross)
          ≤
        (2 / 3 : ℝ) * realTerm + ((1 : ℝ) / 6) * fourthTerm := by
      have habs := hcross_young
      have hneg_le : -((2 / 3 : ℝ) * cubicCross) ≤ |(2 / 3 : ℝ) * cubicCross| := by
        exact neg_le_abs _
      exact le_trans hneg_le habs
    linarith [hEq, hquartic_nonneg, hfourth_nonneg, hcross_step]
  linarith

end

end UniqueGames.ConstantRegime
