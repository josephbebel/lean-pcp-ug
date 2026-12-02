import UniqueGames.LongCodeMOO.RealChain.Endpoint.Measurable
import UniqueGames.LongCodeMOO.RealChain.Gaussian.CubicIntegrable
import UniqueGames.LongCodeMOO.Gaussian.Witness

/-!
# UniqueGames.ConstantRegime.RealChain.Endpoint.Domination

Low-level endpoint domination and integrability lemmas for the corrected real-basis chain.

This layer is shared by the endpoint witness packaging and the finite-basis Gaussian domination
arguments, so it lives below both of those consumers.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

def longCodePaperRealChainEndpointMaxDom
    {q R : ℕ} [NeZero q]
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  longCodePaperRealChainOuterMaxDom (q := q) (R := R) y

lemma one_le_longCodePaperRealChainEndpointMaxDom
    {q R : ℕ} [NeZero q]
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    1 ≤ longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y := by
  simpa [longCodePaperRealChainEndpointMaxDom] using
    one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y

lemma norm_longCodePaperRealGaussianFactor_le_two_mul_dom
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖ ≤
      2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y := by
  simpa [longCodePaperRealChainEndpointMaxDom, longCodePaperRealChainOuterMaxDom] using
    norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
      (q := q) (R := R) β j y

def longCodePaperRealChainEndpointCoeffBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  Finset.sum (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    fun β =>
    ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β)‖

lemma abs_longCodePaperRealChainEndpointPoly_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    |longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y|
      ≤
    longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
      (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
  classical
  unfold longCodePaperRealChainEndpointPoly
    longCodePaperRealChainEndpointPolyC
    longCodePaperRealChainEndpointCoeffBound
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d)
  let T : ℂ :=
    Finset.sum s fun β =>
      (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β) *
        ∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j y
  change
    |Complex.re T|
      ≤
    (Finset.sum s fun β =>
      ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β)‖) *
      (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R
  calc
    |Complex.re T|
      ≤
    ‖T‖ := by
        exact Complex.abs_re_le_norm _
  _ ≤
    Finset.sum s fun β =>
      ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β) *
        ∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖ := by
        simpa [T] using norm_sum_le (s := s)
          (f := fun β =>
            (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                longCodeFourierCoeffReal (q := q) (R := R) h β) *
              ∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j y)
  _ ≤
    Finset.sum s fun β =>
      ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
        (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
        refine Finset.sum_le_sum ?_
        intro β hβ
        rw [norm_mul]
        have hprod :
            ‖∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖
              ≤
            ∏ j : Fin R, ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖ := by
          simp
        have hdom :
            ∏ j : Fin R, ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖
              ≤
            ∏ j : Fin R, (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) := by
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun j _ => norm_longCodePaperRealGaussianFactor_le_two_mul_dom
              (q := q) (R := R) β j y)
        have hpow :
            ∏ j : Fin R, (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y)
              =
            (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
          simp
        calc
          ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              ‖∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖
            ≤
          ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              ∏ j : Fin R, ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖ := by
                gcongr
          _ ≤
          ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              ∏ j : Fin R, (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) := by
                gcongr
          _ =
          ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
                rw [hpow]
  _ =
    (Finset.sum s fun β =>
      ‖(((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β)‖) *
      (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
      rw [Finset.sum_mul]

lemma integrable_longCodePaperRealChainEndpointMaxDom_pow
    {q R : ℕ} [NeZero q]
    (m : ℕ) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y ^ m)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  simpa [longCodePaperRealChainEndpointMaxDom] using
    integrable_longCodePaperRealChainOuterMaxDom_pow (q := q) (R := R) m

lemma integrable_longCodePaperRealChainEndpointPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Integrable
      (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let C : ℝ :=
    longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h * (2 : ℝ) ^ R
  have hdom :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          C * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y ^ R)
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact (integrable_longCodePaperRealChainEndpointMaxDom_pow (q := q) (R := R) R).const_mul C
  refine hdom.mono' ?_ ?_
  · exact
      (measurable_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h).aestronglyMeasurable
  · refine ae_of_all _ ?_
    intro y
    have hmain := abs_longCodePaperRealChainEndpointPoly_le (q := q) (R := R) γ d h y
    have hsplit :
        longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
            (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R
          =
        C * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y ^ R := by
      unfold C
      rw [mul_pow]
      ring
    rw [Real.norm_eq_abs]
    exact hmain.trans_eq hsplit

lemma integrable_sq_longCodePaperRealChainEndpointPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Integrable
      (fun y => (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y) ^ 2)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let C : ℝ :=
    (longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h * (2 : ℝ) ^ R) ^ 2
  have hdom :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          C * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y ^ (2 * R))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact (integrable_longCodePaperRealChainEndpointMaxDom_pow (q := q) (R := R) (2 * R)).const_mul C
  have hmeas :
      Measurable (fun y => (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y) ^ 2) := by
    exact (measurable_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h).pow_const 2
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hmain := abs_longCodePaperRealChainEndpointPoly_le (q := q) (R := R) γ d h y
  have hsquare : (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y) ^ 2 ≤
      (longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
        (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R) ^ 2 := by
    have habs : |longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y| ≤
        longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
          (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := hmain
    have hcoeff_nonneg :
        0 ≤ longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h := by
      unfold longCodePaperRealChainEndpointCoeffBound
      exact Finset.sum_nonneg fun β hβ => norm_nonneg _
    have hnonneg :
        0 ≤ longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
          (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
      have hdom_nonneg :
          0 ≤ 2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y := by
        have hone :
            1 ≤ longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y :=
          one_le_longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y
        positivity
      exact mul_nonneg hcoeff_nonneg (pow_nonneg hdom_nonneg _)
    have hleft : -(longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
        (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R)
        ≤ longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y := by
      linarith [abs_le.mp habs |>.1]
    have hright : longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y ≤
        longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
          (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R := by
      linarith [abs_le.mp habs |>.2]
    nlinarith
  have hsplit :
      (longCodePaperRealChainEndpointCoeffBound (q := q) (R := R) γ d h *
          (2 * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y) ^ R) ^ 2
        =
      C * longCodePaperRealChainEndpointMaxDom (q := q) (R := R) y ^ (2 * R) := by
    unfold C
    rw [mul_pow, mul_pow]
    ring
  exact hsquare.trans_eq hsplit

lemma integrable_sub_clamp_longCodePaperRealChainEndpointPoly
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Integrable
      (fun x =>
        longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h x -
          Gaussian.clampFunction (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h) x)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  exact (integrable_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h).sub
    (integrable_clampFunction_pi
      (measurable_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h))

lemma integrable_sq_sub_clamp_longCodePaperRealChainEndpointPoly
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Integrable
      (fun x =>
        (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h x -
          Gaussian.clampFunction (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h) x) ^ 2)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let f := longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h
  let μ := Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)
  have hf_meas : Measurable f :=
    measurable_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h
  have hf_sq_int : Integrable (fun x => (f x) ^ 2) μ :=
    integrable_sq_longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h
  have hmeas : Measurable (fun x => (f x - Gaussian.clampFunction f x) ^ 2) := by
    exact (hf_meas.sub (measurable_clampFunction_pi hf_meas)).pow_const 2
  have hdom : Integrable (fun x => 2 * ((f x) ^ 2 + 1)) μ := by
    exact (hf_sq_int.add (integrable_const 1)).const_mul 2
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro x
  have hclamp := Gaussian.clampFunction_bounded f x
  have habs_clamp : |Gaussian.clampFunction f x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [hclamp.1]
    · exact hclamp.2
  have hsub :
      |f x - Gaussian.clampFunction f x| ≤ |f x| + 1 := by
    calc
      |f x - Gaussian.clampFunction f x|
          = |f x + (-Gaussian.clampFunction f x)| := by ring_nf
      _ ≤ |f x| + |-Gaussian.clampFunction f x| := by
        simpa using abs_add_le (f x) (-Gaussian.clampFunction f x)
      _ = |f x| + |Gaussian.clampFunction f x| := by rw [abs_neg]
      _ ≤ |f x| + 1 := by linarith
  have hsquare :
      (f x - Gaussian.clampFunction f x) ^ 2 ≤ 2 * ((f x) ^ 2 + 1) := by
    have hsq1 : (f x - Gaussian.clampFunction f x) ^ 2 = |f x - Gaussian.clampFunction f x| ^ 2 := by
      rw [sq_abs]
    have hsq2 : |f x - Gaussian.clampFunction f x| ^ 2 ≤ (|f x| + 1) ^ 2 := by
      gcongr
    rw [hsq1]
    calc
      |f x - Gaussian.clampFunction f x| ^ 2 ≤ (|f x| + 1) ^ 2 := hsq2
      _ ≤ 2 * ((f x) ^ 2 + 1) := by
        rw [← sq_abs (f x)]
        have hsq_nonneg : 0 ≤ (|f x| - 1) ^ 2 := sq_nonneg (|f x| - 1)
        nlinarith
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsquare

end

end UniqueGames.ConstantRegime
