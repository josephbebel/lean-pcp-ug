import Mathlib.MeasureTheory.Integral.Prod
import UniqueGames.LongCodeMOO.RealChain.CommonApprox
import UniqueGames.LongCodeMOO.RealChain.Endpoint.Measurable
import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianCubicReduction
import Gaussian.Integrability.Basic

/-!
# Integrability of the cubic majorants of the real-basis chain

The step-`k` error of the replacement chain is controlled by the cubic majorants
`longCodePaperRealChainDiscreteCubicMajorant` (the average over the active coordinate of
`|discrete block|^3`) and `longCodePaperRealChainGaussianCubicMajorant` (the Gaussian mean over
the active Gaussians of `|Gaussian block|^3`). Both are functions of the discrete point `x` and
of the Gaussian vector `y`. This file proves, for use in
`UniqueGames.LongCodeMOO.RealChain.AveragedBasic`:

* a polynomial majorant `longCodePaperRealChainOuterMaxDom y = ∏ i, max 1 |y i|` of the
  Gaussian factors, with all powers Gaussian-integrable;
* measurability and Gaussian integrability in `y` of the discrete cubic majorant;
* measurability and Gaussian integrability in `y` of the Gaussian cubic majorant, which is at
  most twice the discrete one.
-/

namespace UniqueGames
section
open Gaussian

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The polynomial majorant `∏ i, max 1 |y i|` of a Gaussian vector `y`. It dominates each
`|y i|` and, up to a factor `2`, the norm of every real-basis Gaussian factor. -/
def longCodePaperRealChainOuterMaxDom
    {q R : ℕ} [NeZero q]
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  ∏ i : Fin (longCodePaperRealGaussianDim q R), max (1 : ℝ) |y i|

lemma one_le_longCodePaperRealChainOuterMaxDom
    {q R : ℕ} [NeZero q]
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    1 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
  unfold longCodePaperRealChainOuterMaxDom
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ => zero_le_one) fun i _ => le_max_left 1 |y i|)

lemma abs_apply_le_longCodePaperRealChainOuterMaxDom
    {q R : ℕ} [NeZero q]
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (i : Fin (longCodePaperRealGaussianDim q R)) :
    |y i| ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
  have hone :
      1 ≤
        ∏ j : {j : Fin (longCodePaperRealGaussianDim q R) // j ≠ i},
          max (1 : ℝ) |y j.1| := by
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => zero_le_one)
      fun (j : {j : Fin (longCodePaperRealGaussianDim q R) // j ≠ i}) _ =>
        le_max_left 1 |y j.1|)
  have hmax : |y i| ≤ max (1 : ℝ) |y i| := by
    exact le_max_right 1 |y i|
  have hsplit :
      longCodePaperRealChainOuterMaxDom (q := q) (R := R) y =
        max (1 : ℝ) |y i| *
          ∏ j : {j : Fin (longCodePaperRealGaussianDim q R) // j ≠ i},
            max (1 : ℝ) |y j.1| := by
    simpa [longCodePaperRealChainOuterMaxDom] using
      (Fintype.prod_eq_mul_prod_subtype_ne
        (fun j : Fin (longCodePaperRealGaussianDim q R) => max (1 : ℝ) |y j|) i)
  rw [hsplit]
  have hnonneg : 0 ≤ max (1 : ℝ) |y i| := by positivity
  nlinarith

lemma norm_complex_re_add_im_le
    (a b : ℝ) :
    ‖((a : ℂ) + Complex.I * (b : ℂ))‖ ≤ |a| + |b| := by
  calc
    ‖((a : ℂ) + Complex.I * (b : ℂ))‖ ≤ ‖(a : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ :=
      norm_add_le _ _
    _ = |a| + |b| := by simp

lemma norm_complex_re_sub_im_le
    (a b : ℝ) :
    ‖((a : ℂ) - Complex.I * (b : ℂ))‖ ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (norm_add_le ((a : ℂ)) (-Complex.I * (b : ℂ)))

lemma norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖ ≤
      2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
  classical
  by_cases hβ : β j = 0
  · rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ y]
    have hdom : 1 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y :=
      one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    have hnonneg : 0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact le_trans (by norm_num) hdom
    norm_num
    nlinarith
  · let r := longCodePaperRealRep (q := q) hβ
    let reIdx := (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r)
    have h_re : |y reIdx| ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact abs_apply_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y reIdx
    by_cases hself : (r : ZMod q) = -(r : ZMod q)
    · rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself y]
      have hnonneg : 0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
        exact le_trans (by norm_num) <|
          one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
      simpa using (le_trans h_re (by nlinarith))
    · let imIdx :=
        (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩)
      have h_im : |y imIdx| ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
        exact abs_apply_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y imIdx
      have hs : ‖(((1 / Real.sqrt 2 : ℝ) : ℂ))‖ ≤ 1 := by
        have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
        have hsqrt_ge_one : 1 ≤ Real.sqrt 2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        have hinv : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
          field_simp [hsqrt_pos.ne']
          nlinarith
        simpa [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (1 / Real.sqrt 2 : ℝ))] using hinv
      have hnonneg : 0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
        exact le_trans (by norm_num) <|
          one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
      by_cases hrep : β j = (r : ZMod q)
      · rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep (q := q) (R := R) hβ hself hrep y]
        calc
          ‖(((1 / Real.sqrt 2 : ℝ) : ℂ) * (((y reIdx : ℝ) : ℂ) + Complex.I * ((y imIdx : ℝ) : ℂ)))‖
            ≤ ‖(((y reIdx : ℝ) : ℂ) + Complex.I * ((y imIdx : ℝ) : ℂ))‖ := by
                rw [norm_mul]
                have hz :
                    0 ≤ ‖(((y reIdx : ℝ) : ℂ) + Complex.I * ((y imIdx : ℝ) : ℂ))‖ := by
                  exact norm_nonneg _
                simpa [mul_comm] using mul_le_of_le_one_right hz hs
          _ ≤ |y reIdx| + |y imIdx| := norm_complex_re_add_im_le (y reIdx) (y imIdx)
          _ ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y +
                longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
                gcongr
          _ = 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by ring
      · rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep (q := q) (R := R) hβ hself hrep y]
        calc
          ‖(((1 / Real.sqrt 2 : ℝ) : ℂ) * (((y reIdx : ℝ) : ℂ) - Complex.I * ((y imIdx : ℝ) : ℂ)))‖
            ≤ ‖(((y reIdx : ℝ) : ℂ) - Complex.I * ((y imIdx : ℝ) : ℂ))‖ := by
                rw [norm_mul]
                have hz :
                    0 ≤ ‖(((y reIdx : ℝ) : ℂ) - Complex.I * ((y imIdx : ℝ) : ℂ))‖ := by
                  exact norm_nonneg _
                simpa [mul_comm] using mul_le_of_le_one_right hz hs
          _ ≤ |y reIdx| + |y imIdx| := norm_complex_re_sub_im_le (y reIdx) (y imIdx)
          _ ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y +
                longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
                gcongr
          _ = 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by ring

lemma integrable_longCodePaperRealChainOuterMaxDom_pow
    {q R : ℕ} [NeZero q]
    (m : ℕ) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ m)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let n := longCodePaperRealGaussianDim q R
  have hbase :
      Integrable
        (fun y : Fin n → ℝ => ∏ i : Fin n, (1 + |(1 : ℝ) * y i| ^ m))
        (Gaussian.gaussianPi n) :=
    integrable_prod_one_add_pow (n := n) (β := fun _ : Fin n => m) (ρ := 1)
  refine hbase.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold longCodePaperRealChainOuterMaxDom
    exact (Finset.measurable_prod _ fun i _ =>
      (measurable_const.max ((measurable_pi_apply i).norm))).pow_const m
  · refine ae_of_all _ ?_
    intro y
    have hbase_nonneg :
        0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact le_trans (by norm_num) <|
        one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hbase_nonneg _)]
    unfold longCodePaperRealChainOuterMaxDom
    rw [← Finset.prod_pow]
    have hterm :
        ∀ i : Fin n, max (1 : ℝ) |y i| ^ m ≤ 1 + |(1 : ℝ) * y i| ^ m := by
      intro i
      by_cases h : |y i| ≤ 1
      · rw [max_eq_left h]
        have hnn : 0 ≤ |(1 : ℝ) * y i| ^ m := by positivity
        simp
      · rw [max_eq_right (le_of_not_ge h)]
        simp [add_comm]
    refine (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hterm i).trans ?_
    simp [one_mul]

/-- The coefficient mass `∑_β ‖(1 - γ)^{|β|} ĥ(β)‖` of the active block at step `k`, the sum
running over characters `β` with `β k ≠ 0` and `|β| ≤ d`. -/
def longCodePaperRealChainStepCoeffBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R) : ℝ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
      ‖((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β‖)

lemma measurable_longCodePaperRealChainRestCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R) :
    Measurable (fun y => longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) := by
  have hprod :
      Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) := by
    exact Finset.measurable_prod _ fun j _ =>
      measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β j
  have hconst :
      Measurable (fun _ : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)) := by
    exact measurable_const
  unfold longCodePaperRealChainRestCoeffC
  fun_prop

lemma measurable_longCodePaperRealCoordCoeffOfChar_apply
    {q : ℕ} [NeZero q]
    (b : LongCodeValue q) (hb : b ≠ 0)
    (u : LongCodePaperRealCoord q)
    {α : Type*} [MeasurableSpace α]
    (C : α → ℂ)
    (hC : Measurable C) :
    Measurable (fun a : α => longCodePaperRealCoordCoeffOfChar (q := q) b hb (C a) u) := by
  classical
  cases u with
  | re r =>
      by_cases hrep : r = longCodePaperRealRep (q := q) hb
      · subst hrep
        by_cases hself :
            ((longCodePaperRealRep (q := q) hb : LongCodePaperRealLabel q) : ZMod q) =
              -((longCodePaperRealRep (q := q) hb : LongCodePaperRealLabel q) : ZMod q)
        · have hEq :
              (fun a : α =>
                longCodePaperRealCoordCoeffOfChar (q := q) b hb (C a)
                  (.re (longCodePaperRealRep (q := q) hb))) =
                fun a : α => (C a).re := by
            funext a
            unfold longCodePaperRealCoordCoeffOfChar
            dsimp
            rw [ite_eq_left rfl, ite_eq_left hself]
          rw [hEq]
          exact hC.re
        · have hEq :
              (fun a : α =>
                longCodePaperRealCoordCoeffOfChar (q := q) b hb (C a)
                  (.re (longCodePaperRealRep (q := q) hb))) =
                fun a : α => (C a).re / Real.sqrt 2 := by
            funext a
            unfold longCodePaperRealCoordCoeffOfChar
            dsimp
            rw [ite_eq_left rfl, ite_eq_right hself]
          rw [hEq]
          exact hC.re.div_const (Real.sqrt 2)
      · have hEq :
            (fun a : α => longCodePaperRealCoordCoeffOfChar (q := q) b hb (C a) (.re r)) =
              fun _ : α => 0 := by
          funext a
          unfold longCodePaperRealCoordCoeffOfChar
          dsimp
          rw [ite_eq_right hrep]
        rw [hEq]
        exact measurable_const
  | im r =>
      by_cases hrep : (r : LongCodePaperRealLabel q) = longCodePaperRealRep (q := q) hb
      · by_cases hbEq : b = (longCodePaperRealRep (q := q) hb : ZMod q)
        · have hEq :
              (fun a : α => longCodePaperRealCoordCoeffOfChar (q := q) b hb (C a) (.im r)) =
                fun a : α => -((C a).im / Real.sqrt 2) := by
            funext a
            unfold longCodePaperRealCoordCoeffOfChar
            dsimp
            rw [ite_eq_left hrep, ite_eq_left hbEq]
          rw [hEq]
          exact (hC.im.div_const (Real.sqrt 2)).neg
        · have hEq :
              (fun a : α => longCodePaperRealCoordCoeffOfChar (q := q) b hb (C a) (.im r)) =
                fun a : α => (C a).im / Real.sqrt 2 := by
            funext a
            unfold longCodePaperRealCoordCoeffOfChar
            dsimp
            rw [ite_eq_left hrep, ite_eq_right hbEq]
          rw [hEq]
          exact hC.im.div_const (Real.sqrt 2)
      · have hEq :
            (fun a : α => longCodePaperRealCoordCoeffOfChar (q := q) b hb (C a) (.im r)) =
              fun _ : α => 0 := by
          funext a
          unfold longCodePaperRealCoordCoeffOfChar
          dsimp
          rw [ite_eq_right hrep]
        rw [hEq]
        exact measurable_const

lemma measurable_longCodePaperRealChainCoordCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (u : LongCodePaperRealCoord q) :
    Measurable (fun y => longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) := by
  classical
  unfold longCodePaperRealChainCoordCoeff
  refine Finset.measurable_sum _ ?_
  intro β hβ
  by_cases hβ0 : β k = 0
  · simp [hβ0]
  · simpa [hβ0] using
      measurable_longCodePaperRealCoordCoeffOfChar_apply
        (q := q) (b := β k) (hb := hβ0) (u := u)
        (C := fun y => longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y)
        (measurable_longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x)

lemma measurable_longCodePaperRealChainDiscreteBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x) := by
  classical
  unfold longCodePaperRealChainDiscreteBlock
  refine Complex.continuous_re.measurable.comp ?_
  refine Finset.measurable_sum _ ?_
  intro β hβ
  have hrest :=
    measurable_longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x
  have hdisc :
      Measurable
        (fun _ : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperDiscreteFactor (q := q) (R := R) β k x) := by
    exact measurable_const
  exact hrest.mul hdisc

lemma abs_longCodePaperRealChainDiscreteBlock_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x y|
      ≤
    longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h *
      (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
  classical
  unfold longCodePaperRealChainDiscreteBlock longCodePaperRealChainStepCoeffBound
  calc
    |Complex.re
        (Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
              longCodePaperDiscreteFactor (q := q) (R := R) β k x))|
      ≤
    ‖Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
        (fun β =>
          longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
            longCodePaperDiscreteFactor (q := q) (R := R) β k x)‖ := by
        simpa using Complex.abs_re_le_norm
          (Finset.sum
            (Finset.univ.filter
              (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
            (fun β =>
              longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
                longCodePaperDiscreteFactor (q := q) (R := R) β k x))
    _ ≤
    Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        ‖longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
            longCodePaperDiscreteFactor (q := q) (R := R) β k x‖) := by
        exact norm_sum_le _ _
    _ ≤
    Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        ‖((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β‖ *
          (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) := by
        refine Finset.sum_le_sum ?_
        intro β hβ
        rw [longCodePaperRealChainRestCoeffC, norm_mul, norm_mul, norm_mul]
        have hprod_le :
            ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖
              ≤
            (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
          have hnorm :
              ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                  (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖
                ≤
              Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                (fun j => ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖) := by
            simp
          have hdom :
              Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                (fun j => ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖)
                ≤
              Finset.prod Finset.univ
                (fun _j : Fin R => (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
            have hconst_ge_one :
                1 ≤ 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
              have hone := one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
              nlinarith
            calc
              Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                  (fun j => ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖)
                ≤
              Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                  (fun j => (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
                    refine Finset.prod_le_prod₀ ?_ ?_
                    · intro _ _
                      positivity
                    · intro j hj
                      exact norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
                        (q := q) (R := R) β j y
              _ ≤ Finset.prod Finset.univ
                    (fun _j : Fin R => (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
                    exact Finset.prod_le_prod_of_subset_of_one_le₀
                      (by
                        intro j hj
                        simp at hj
                        simp)
                      (fun _ _ => by positivity)
                      (fun _ _ _ => hconst_ge_one)
          calc
            ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖
              ≤
            Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
              (fun j => ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖) := hnorm
            _ ≤ Finset.prod Finset.univ
                  (fun _j : Fin R => (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := hdom
            _ = (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by simp
        have hdisc_norm :
            ‖longCodePaperDiscreteFactor (q := q) (R := R) β k x‖ = 1 := by
          simp [longCodePaperDiscreteFactor]
        have htail_norm :
            ‖Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
                (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)‖ = 1 := by
          rw [norm_prod]
          simp [longCodePaperDiscreteFactor]
        calc
          ‖((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                  (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ *
              ‖Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
                  (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)‖ *
              ‖longCodePaperDiscreteFactor (q := q) (R := R) β k x‖
            ≤
          ‖((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R *
              ‖Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
                  (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)‖ *
              ‖longCodePaperDiscreteFactor (q := q) (R := R) β k x‖ := by
                gcongr
          _ =
          ‖((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R *
              ‖Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
                  (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)‖ := by
                simp [hdisc_norm, mul_assoc]
          _ =
          ‖((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
              longCodeFourierCoeffReal (q := q) (R := R) h β)‖ *
              (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
                rw [htail_norm, mul_assoc, mul_one]
    _ =
    (Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        ‖((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β‖)) *
      (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
        rw [Finset.sum_mul]

lemma measurable_longCodePaperRealChainDiscreteCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable (fun y => longCodePaperRealChainDiscreteCubicMajorant
      (q := q) (R := R) γ d k h x y) := by
  classical
  unfold longCodePaperRealChainDiscreteCubicMajorant Probability.avg
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (Finset.measurable_sum (s := Finset.univ) fun a _ =>
      (measurable_longCodePaperRealChainDiscreteBlock
        (q := q) (R := R) γ d k h (Function.update x k a)).norm.pow_const 3).mul_const
      ((Fintype.card (LongCodeValue q) : ℝ)⁻¹)

lemma integrable_longCodePaperRealChainDiscreteCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Integrable
      (fun y => longCodePaperRealChainDiscreteCubicMajorant
        (q := q) (R := R) γ d k h x y)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let C : ℝ :=
    (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h) ^ 3 * (2 : ℝ) ^ (3 * R)
  have hdom :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          C * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (3 * R))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact (integrable_longCodePaperRealChainOuterMaxDom_pow (q := q) (R := R) (3 * R)).const_mul C
  refine hdom.mono' ?_ ?_
  · exact (measurable_longCodePaperRealChainDiscreteCubicMajorant
      (q := q) (R := R) γ d k h x).aestronglyMeasurable
  · refine ae_of_all _ ?_
    intro y
    rw [Real.norm_eq_abs]
    have hnonneg :
        0 ≤ longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x y := by
      unfold longCodePaperRealChainDiscreteCubicMajorant Probability.avg
      refine div_nonneg ?_ ?_
      · exact Finset.sum_nonneg fun a _ => by positivity
      · positivity
    rw [abs_of_nonneg hnonneg]
    have hpoint :
        ∀ a : LongCodeValue q,
          |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) y| ^ 3
            ≤
          (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h *
            (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 3 := by
      intro a
      gcongr
      exact abs_longCodePaperRealChainDiscreteBlock_le
        (q := q) (R := R) γ d k h (Function.update x k a) y
    have havg' :
        Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) y| ^ 3)
          ≤
        Probability.avg (fun _ : LongCodeValue q =>
          (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h *
            (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 3) := by
      exact Slice.avg_le_avg_of_mono (α := LongCodeValue q) (fun a _ => hpoint a)
    have hconst_avg :
        Probability.avg (fun _ : LongCodeValue q =>
          (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h *
            (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 3)
          =
        (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h *
          (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 3 := by
      have hcard_ne : (Fintype.card (LongCodeValue q) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      unfold Probability.avg
      rw [Finset.sum_const, Finset.card_univ]
      field_simp [hcard_ne]
      ring
    have havg :
        Probability.avg (fun a : LongCodeValue q =>
          |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) y| ^ 3)
          ≤
        (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h *
          (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 3 := by
      exact havg'.trans_eq hconst_avg
    have hsplit :
        (longCodePaperRealChainStepCoeffBound (q := q) (R := R) γ d k h *
          (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ 3
          =
        C * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (3 * R) := by
      unfold C
      rw [mul_pow, mul_pow]
      ring
    exact havg.trans_eq hsplit

lemma longCodePaperRealChainGaussianCubicMajorant_le_two_mul_sqMass_rpow_threeHalves_core
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y
      ≤
    2 *
      (∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) := by
  let a : Fin (longCodePaperRealActiveGaussianDim q) → ℝ :=
    fun j =>
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y
        ((longCodePaperRealActiveGaussianEquiv q).symm j)
  have hlin :
      longCodePaperRealGaussianBlock (q := q)
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y)
        =
      Gaussian.linearFunctional a := by
    ext yk
    unfold longCodePaperRealGaussianBlock Gaussian.linearFunctional a
    exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
      (fun u : LongCodePaperRealCoord q =>
        longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u *
          yk ((longCodePaperRealActiveGaussianEquiv q) u))
      (fun j : Fin (longCodePaperRealActiveGaussianDim q) => a j * yk j)
      (by
        intro u
        simp [a])
  calc
    longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => |Gaussian.linearFunctional a yk| ^ (3 : ℕ)) := by
        unfold longCodePaperRealChainGaussianCubicMajorant
        congr with yk
        rw [hlin]
    _ ≤ 2 * (∑ j : Fin (longCodePaperRealActiveGaussianDim q), (a j) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
        exact Gaussian.gaussianMean_abs_linearFunctional_pow_three_le_two_mul a
    _ =
    2 *
      (∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) := by
        have hsum_eq :
            (∑ j : Fin (longCodePaperRealActiveGaussianDim q), (a j) ^ (2 : ℕ))
              =
            ∑ u : LongCodePaperRealCoord q,
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ) := by
          symm
          exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
            (fun u : LongCodePaperRealCoord q =>
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
            (fun j : Fin (longCodePaperRealActiveGaussianDim q) => (a j) ^ (2 : ℕ))
            (by
              intro u
              simp [a])
        rw [hsum_eq]

lemma longCodePaperRealChainGaussianCubicMajorant_le_two_mul_discreteCubicMajorant_core
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y
      ≤
    2 * longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y := by
  have hgauss :=
    longCodePaperRealChainGaussianCubicMajorant_le_two_mul_sqMass_rpow_threeHalves_core
      (q := q) (R := R) γ d k h x y
  have hdisc :
      (∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ)
        ≤
      longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y := by
    rw [← avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
      (q := q) (R := R) γ d k h x y]
    simpa [longCodePaperRealChainDiscreteCubicMajorant] using
      avg_sq_rpow_threeHalves_le_avg_abs_cube
        (fun a : LongCodeValue q =>
          longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) y)
  exact le_trans hgauss (mul_le_mul_of_nonneg_left hdisc (by positivity))

lemma measurable_longCodePaperRealChainGaussianCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable (fun y => longCodePaperRealChainGaussianCubicMajorant
      (q := q) (R := R) γ d k h x y) := by
  let g : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ :=
    fun yk y =>
      |longCodePaperRealGaussianBlock (q := q)
        (fun u => longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) yk| ^ 3
  have hg_meas : Measurable (Function.uncurry g) := by
    have hblock :
        Measurable (fun z : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
            (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
          longCodePaperRealGaussianBlock (q := q)
            (fun u => longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x z.2 u) z.1) := by
      simpa [longCodePaperRealGaussianBlock] using
        (Finset.measurable_sum (s := Finset.univ) fun u _ =>
          by
            have hcoeff :
                Measurable
                  (fun z : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
                      (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
                    longCodePaperRealChainCoordCoeff
                      (q := q) (R := R) γ d k h x z.2 u) := by
              change Measurable
                ((fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                    longCodePaperRealChainCoordCoeff
                      (q := q) (R := R) γ d k h x y u) ∘ Prod.snd)
              exact
                (measurable_longCodePaperRealChainCoordCoeff
                  (q := q) (R := R) γ d k h x u).comp measurable_snd
            have hactive :
                Measurable
                  (fun z : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
                      (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
                    z.1 ((longCodePaperRealActiveGaussianEquiv q) u)) := by
              change Measurable
                ((fun f : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
                    f ((longCodePaperRealActiveGaussianEquiv q) u)) ∘ Prod.fst)
              exact
                (measurable_pi_apply ((longCodePaperRealActiveGaussianEquiv q) u)).comp
                  measurable_fst
            exact hcoeff.mul hactive)
    change Measurable
      (fun z : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
          (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
        |longCodePaperRealGaussianBlock (q := q)
          (fun u => longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x z.2 u)
          z.1| ^ 3)
    simpa [Real.norm_eq_abs] using hblock.norm.pow_const 3
  unfold longCodePaperRealChainGaussianCubicMajorant Gaussian.gaussianMean
  have hg_swap :
      Measurable
        (fun z : (Fin (longCodePaperRealGaussianDim q R) → ℝ) ×
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) =>
          g z.2 z.1) := by
    change Measurable ((Function.uncurry g) ∘ Prod.swap)
    exact hg_meas.comp measurable_swap
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
    hg_swap.stronglyMeasurable).measurable

lemma integrable_longCodePaperRealChainGaussianCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Integrable
      (fun y => longCodePaperRealChainGaussianCubicMajorant
        (q := q) (R := R) γ d k h x y)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  have hdisc := integrable_longCodePaperRealChainDiscreteCubicMajorant
    (q := q) (R := R) γ d k h x
  refine (hdisc.const_mul 2).mono' ?_ ?_
  · exact (measurable_longCodePaperRealChainGaussianCubicMajorant
      (q := q) (R := R) γ d k h x).aestronglyMeasurable
  · refine ae_of_all _ ?_
    intro y
    rw [Real.norm_eq_abs]
    have hnonneg :
        0 ≤ longCodePaperRealChainGaussianCubicMajorant
          (q := q) (R := R) γ d k h x y := by
      unfold longCodePaperRealChainGaussianCubicMajorant Gaussian.gaussianMean
      have hnonneg_fun :
          ∀ yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ,
            0 ≤
              |longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3 := by
        intro yk
        positivity
      exact MeasureTheory.integral_nonneg hnonneg_fun
    rw [abs_of_nonneg hnonneg]
    exact longCodePaperRealChainGaussianCubicMajorant_le_two_mul_discreteCubicMajorant_core
      (q := q) (R := R) γ d k h x y

end

end
end UniqueGames
