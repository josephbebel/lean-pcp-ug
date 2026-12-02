import UniqueGames.LongCodeMOO.RealChain.Gaussian.CubicIntegrable
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# Gaussian integrability of the real-basis chain polynomials

The hybrid polynomial `longCodePaperRealChainPoly γ d h k x y` at step `k` has Gaussian factors
in the coordinates `j < k` and discrete characters in the coordinates `j ≥ k`. This file proves
that it is measurable in `y`, that its first, second and third absolute powers are integrable
against the standard Gaussian measure, and that `Ψ ∘ P_k` is integrable for every test function
`Ψ` with bounded third derivative. These facts justify exchanging the finite average over the
active coordinate with the Gaussian integral in the comparison of consecutive steps.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The monomial of the character `β` at step `k` of the chain: the product of the Gaussian
factors of the coordinates `j < k` and the discrete characters of the coordinates `j ≥ k`. -/
def longCodePaperRealChainBasisCoreC
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
      (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

/-- A linear combination `∑_{β ∈ s} c β · (monomial of β at step k)` of the chain monomials
`longCodePaperRealChainBasisCoreC`. -/
def longCodePaperRealChainBasisCoreSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : ℕ)
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum s (fun β => c β * longCodePaperRealChainBasisCoreC (q := q) (R := R) k β x y)

lemma abs_le_one_add_abs_cube (t : ℝ) : |t| ≤ 1 + |t| ^ (3 : ℕ) := by
  by_cases ht : |t| ≤ 1
  · nlinarith [pow_nonneg (abs_nonneg t) 3]
  · have h1 : 1 ≤ |t| := by
      exact le_of_not_ge ht
    have hcube : |t| ≤ |t| ^ (3 : ℕ) := by
      nlinarith [h1, sq_nonneg (|t| - 1), abs_nonneg t]
    linarith

lemma sq_le_one_add_abs_cube (t : ℝ) : t ^ (2 : ℕ) ≤ 1 + |t| ^ (3 : ℕ) := by
  have hsq_abs : t ^ (2 : ℕ) = |t| ^ (2 : ℕ) := by
    rw [sq_abs]
  rw [hsq_abs]
  by_cases ht : |t| ≤ 1
  · nlinarith [pow_nonneg (abs_nonneg t) 3]
  · have h1 : 1 ≤ |t| := by
      exact le_of_not_ge ht
    have hcube : |t| ^ (2 : ℕ) ≤ |t| ^ (3 : ℕ) := by
      nlinarith [h1, sq_nonneg (|t| - 1), abs_nonneg t]
    linarith

lemma measurable_longCodePaperRealChainBasisCoreC
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R) :
    Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
      longCodePaperRealChainBasisCoreC (q := q) (R := R) k β x y) := by
  convert ((Finset.measurable_prod _ fun j _ =>
    measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β j).mul measurable_const) using 1 <;>
    rfl

lemma norm_longCodePaperRealChainBasisCoreC_le_two_mul_outerMaxDom_pow
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    ‖longCodePaperRealChainBasisCoreC (q := q) (R := R) k β x y‖
      ≤
    (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
  classical
  unfold longCodePaperRealChainBasisCoreC
  have hfac :
      ∀ j : Fin R,
        ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖
          ≤
        2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    intro j
    exact norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
      (q := q) (R := R) β j y
  have hdisc :
      ∀ j : Fin R,
        ‖longCodePaperDiscreteFactor (q := q) (R := R) β j x‖
          ≤
        2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    intro j
    have hone : ‖longCodePaperDiscreteFactor (q := q) (R := R) β j x‖ = 1 := by
      simp [longCodePaperDiscreteFactor]
    rw [hone]
    have hdom : 1 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    nlinarith
  have hnonneg :
      0 ≤ 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    have hdom :
        0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact le_trans (by norm_num) <|
        one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    positivity
  calc
    ‖(Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))‖
      =
    ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ *
      ‖Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)‖ := by
      rw [norm_mul]
    _ ≤
    ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ *
      Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun j => ‖longCodePaperDiscreteFactor (q := q) (R := R) β j x‖) := by
      gcongr
      exact Finset.norm_prod_le _ _
    _ ≤
    ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
      have hleft_nonneg :
          0 ≤
            ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
              (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ := by
        exact norm_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ hleft_nonneg
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hdisc j)
    _ ≤
    (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
      (fun j => ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
      have hright_nonneg :
          0 ≤
            Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
              (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) := by
        positivity
      refine mul_le_mul_of_nonneg_right ?_ hright_nonneg
      exact Finset.norm_prod_le _ _
    _ ≤
    (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
      (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
      have hright_nonneg :
          0 ≤
            Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
              (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) := by
        positivity
      refine mul_le_mul_of_nonneg_right ?_ hright_nonneg
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hfac j)
    _ =
    ∏ j : Fin R, (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) := by
      have hset :
          Finset.univ.filter (fun j : Fin R => k ≤ j.1) =
            Finset.univ.filter (fun j : Fin R => ¬ j.1 < k) := by
        ext j
        simp [not_lt]
      rw [hset, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (f := fun _ : Fin R => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)
        (p := fun j : Fin R => j.1 < k)]
    _ = (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
      simp

lemma norm_longCodePaperRealChainBasisCoreSumC_le
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : ℕ)
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    ‖longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y‖
      ≤
    (Finset.sum s fun β => ‖c β‖) *
      (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
  classical
  unfold longCodePaperRealChainBasisCoreSumC
  calc
    ‖Finset.sum s (fun β => c β * longCodePaperRealChainBasisCoreC (q := q) (R := R) k β x y)‖
      ≤
    Finset.sum s (fun β => ‖c β * longCodePaperRealChainBasisCoreC (q := q) (R := R) k β x y‖) := by
      exact norm_sum_le _ _
    _ ≤
    Finset.sum s (fun β => ‖c β‖ * (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) := by
      refine Finset.sum_le_sum ?_
      intro β hβ
      rw [norm_mul]
      gcongr
      exact norm_longCodePaperRealChainBasisCoreC_le_two_mul_outerMaxDom_pow
        (q := q) (R := R) k β x y
    _ = (Finset.sum s fun β => ‖c β‖) *
          (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
      rw [Finset.sum_mul]

lemma integrable_norm_cube_longCodePaperRealChainBasisCoreSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : ℕ)
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        ‖longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y‖ ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let C : ℝ :=
    (Finset.sum s fun β => ‖c β‖) ^ (3 : ℕ) * (2 : ℝ) ^ (3 * R)
  have hdom :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          C * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (3 * R))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact
      (integrable_longCodePaperRealChainOuterMaxDom_pow (q := q) (R := R) (3 * R)).const_mul C
  have hmeas :
      Measurable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          ‖longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y‖ ^ (3 : ℕ)) := by
    have hsum :
        Measurable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y) := by
      unfold longCodePaperRealChainBasisCoreSumC
      exact Finset.measurable_sum _ fun β _ =>
        measurable_const.mul
          (measurable_longCodePaperRealChainBasisCoreC (q := q) (R := R) k β x)
    exact hsum.norm.pow_const 3
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hmain :=
    norm_longCodePaperRealChainBasisCoreSumC_le (q := q) (R := R) s k c x y
  have hpow :
      ‖longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y‖ ^ (3 : ℕ)
        ≤
      ((Finset.sum s fun β => ‖c β‖) *
        (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ (3 : ℕ) := by
    exact pow_le_pow_left₀ (norm_nonneg _) hmain 3
  have hsplit :
      (((Finset.sum s fun β => ‖c β‖) *
        (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R) ^ (3 : ℕ))
        =
      C * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (3 * R) := by
    unfold C
    rw [mul_pow, mul_pow, mul_assoc]
    ring
  exact hpow.trans_eq hsplit

theorem longCodePaperRealChainPolyC_eq_sum_basisCore
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y
      =
    longCodePaperRealChainBasisCoreSumC (q := q) (R := R)
      (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
      k
      (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β))
      x y := by
  unfold longCodePaperRealChainPolyC longCodePaperRealChainBasisCoreSumC
    longCodePaperRealChainBasisCoreC
  refine Finset.sum_congr rfl ?_
  intro β hβ
  ring

lemma measurable_longCodePaperRealChainPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R) :
    Measurable (fun y => longCodePaperRealChainPoly
      (q := q) (R := R) γ d h k x y) := by
  have hsum :
      Measurable
        (fun y =>
          longCodePaperRealChainBasisCoreSumC (q := q) (R := R)
            (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
            k
            (fun β =>
              ((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
                longCodeFourierCoeffReal (q := q) (R := R) h β))
            x y) := by
    unfold longCodePaperRealChainBasisCoreSumC
    exact Finset.measurable_sum _ fun β _ =>
      measurable_const.mul
        (measurable_longCodePaperRealChainBasisCoreC (q := q) (R := R) k β x)
  have hre :
      Measurable
        (fun y =>
          (longCodePaperRealChainBasisCoreSumC (q := q) (R := R)
            (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
            k
            (fun β =>
              ((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
                longCodeFourierCoeffReal (q := q) (R := R) h β))
            x y).re) := by
    change Measurable
      (Complex.re ∘ fun y =>
        longCodePaperRealChainBasisCoreSumC (q := q) (R := R)
          (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
          k
          (fun β =>
            ((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
              longCodeFourierCoeffReal (q := q) (R := R) h β))
          x y)
    exact Complex.continuous_re.measurable.comp hsum
  simpa [longCodePaperRealChainPoly,
      longCodePaperRealChainPolyC_eq_sum_basisCore (q := q) (R := R) γ d h k x] using
    hre

lemma integrable_abs_cube_longCodePaperRealChainPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        |longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y| ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d)
  let c : LongCodePoint q R → ℂ := fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β)
  have hcube :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          ‖longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y‖ ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact integrable_norm_cube_longCodePaperRealChainBasisCoreSumC
      (q := q) (R := R) s k c x
  have hmeas :
      Measurable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          |longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y| ^ (3 : ℕ)) := by
    simpa [Real.norm_eq_abs] using
      ((measurable_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x).norm.pow_const 3)
  refine hcube.mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  have hpoint :
      |longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y|
        ≤
      ‖longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y‖ := by
    rw [longCodePaperRealChainPoly, longCodePaperRealChainPolyC_eq_sum_basisCore
      (q := q) (R := R) γ d h k x y]
    simpa using Complex.abs_re_le_norm
      (longCodePaperRealChainBasisCoreSumC (q := q) (R := R) s k c x y)
  exact pow_le_pow_left₀ (abs_nonneg _) hpoint 3

lemma integrable_longCodePaperRealChainPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  have hcube :=
    integrable_abs_cube_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x
  have hmeas := measurable_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x
  have hdom :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          1 + |longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y| ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact (integrable_const (c := (1 : ℝ))).add hcube
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro y
  rw [Real.norm_eq_abs]
  exact abs_le_one_add_abs_cube
    (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y)

lemma integrable_sq_longCodePaperRealChainPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y) ^ (2 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  have hcube :=
    integrable_abs_cube_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x
  have hmeas :=
    (measurable_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x).pow_const 2
  have hdom :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          1 + |longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y| ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact (integrable_const (c := (1 : ℝ))).add hcube
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro y
  have hsq_nonneg :
      0 ≤ (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y) ^ (2 : ℕ) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hsq_nonneg]
  exact sq_le_one_add_abs_cube
    (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y)

lemma integrable_comp_longCodePaperRealChainPoly_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Ψ (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let polyFun := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
    longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y
  have hP_meas : Measurable polyFun := by
    simpa [polyFun] using
      measurable_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x
  have hP_int : Integrable polyFun (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    simpa [polyFun] using
      integrable_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x
  have hP_sq_int :
      Integrable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ => (polyFun y) ^ (2 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    simpa [polyFun] using
      integrable_sq_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x
  have hP_cube_int :
      Integrable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ => |polyFun y| ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    simpa [polyFun] using
      integrable_abs_cube_longCodePaperRealChainPoly (q := q) (R := R) γ d h k x
  let T : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun y =>
    Ψ 0 + deriv Ψ 0 * polyFun y + (polyFun y) ^ (2 : ℕ) * (iteratedDeriv 2 Ψ 0 / 2)
  have hT_int : Integrable T (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    have hconst_int :
        Integrable
          (fun _ : Fin (longCodePaperRealGaussianDim q R) → ℝ => Ψ 0)
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      exact integrable_const (c := Ψ 0)
    have hlin_int :
        Integrable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ => deriv Ψ 0 * polyFun y)
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) :=
      hP_int.const_mul (deriv Ψ 0)
    have hsq_int :
        Integrable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            (polyFun y) ^ (2 : ℕ) * (iteratedDeriv 2 Ψ 0 / 2))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      refine (hP_sq_int.const_mul (iteratedDeriv 2 Ψ 0 / 2)).congr ?_
      filter_upwards with y
      ring
    refine (hconst_int.add (hlin_int.add hsq_int)).congr ?_
    filter_upwards with y
    dsimp [T]
    ring
  have hrem_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ => Ψ (polyFun y) - T y)
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    have hmeas :
        AEStronglyMeasurable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ => Ψ (polyFun y) - T y)
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      have hEval_meas :
          Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ => Ψ (polyFun y)) := by
        exact hΨ.1.continuous.measurable.comp hP_meas
      exact hEval_meas.aestronglyMeasurable.sub hT_int.aestronglyMeasurable
    refine ((hP_cube_int.const_mul (M * ((1 : ℝ) / 6))).mono' hmeas ?_)
    refine ae_of_all _ ?_
    intro y
    have hfac_nonneg : 0 ≤ M * ((1 : ℝ) / 6) := by
      have hM_nonneg : 0 ≤ M := mooUniformThirdDerivBound_nonneg hΨ
      positivity
    have hrem :=
      abs_sub_explicit_taylor_two_le_sixth (x := 0) (δ := polyFun y) (M := M) hΨ
    simpa [polyFun, T, abs_mul, abs_of_nonneg hfac_nonneg, mul_assoc, mul_left_comm, mul_comm] using hrem
  refine (hrem_int.add hT_int).congr ?_
  filter_upwards with y
  dsimp [T]
  ring

end

end
end UniqueGames
