import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Basics

/-!
# Plackett's formula and rectangle-probability lower bounds

Estimates on bivariate Gaussian upper-quadrant probabilities used in the norm/noise-sensitivity
lemma (Lemma 5.4) of Mossel–Neeman, *Robust optimality of Gaussian noise stability*. Plackett's formula gives the derivative of `ρ ↦ P_ρ[X ≥ a, Y ≥ b]` as the
bivariate PDF; along `ρ = e^{-t}` this gives an integral formula for
`F_{uv}(t) - F_{uv}(t+s)`, where `F_{uv}(t) = rectProbExpNeg u v t`. The main result,
`rectProbExpNeg_sub_ge_min_mul_k_t_exp`, is the lower bound
`F_{uv}(t) - F_{uv}(t+s) ≥ min(s,1) · k_{t+1}/(2π) · exp(-(u²+v²)/(1-e^{-2t}))`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace NormNoiseSensPaper

/-- Plackett's formula for the upper quadrant: for `0 < ρ < 1`, the derivative of
`ρ ↦ P_ρ[X ≥ a, Y ≥ b]` is the bivariate Gaussian PDF at `(a, b)`. -/
lemma deriv_bivariateGaussian_real_Ici_prod_Ici (ρ a b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (fun t => (bivariateGaussian t).real (Set.Ici a ×ˢ Set.Ici b)) ρ =
      bivariateGaussianPDF ρ a b := by
  -- Rewrite the CDF using the `negBoth` symmetry, then apply Plackett's formula.
  have hEq :
      (fun t => (bivariateGaussian t).real (Set.Ici (a, b))) =
        fun t => (bivariateGaussian t).real (Set.Iic (-a, -b)) := by
    funext t
    simpa using (bivariateGaussian_real_Ici_prod_Ici_eq_Iic_prod_Iic (ρ := t) (a := a) (b := b))
  have hpl :
      deriv (fun t => (bivariateGaussian t).real (Set.Iic (-a, -b))) ρ =
        bivariateGaussianPDF ρ (-a) (-b) := by
    simpa using (plackett_formula (ρ := ρ) (a := -a) (b := -b) hρ hρ1)
  -- Symmetry of the PDF under `(a, b) ↦ (-a, -b)`.
  simpa [hEq, bivariateGaussianPDF_negate_both] using hpl

/-! ### Fundamental theorem of calculus for the rectangle probability -/

/--
`HasDerivAt` version of `deriv_bivariateGaussian_real_Ici_prod_Ici`.

This is the form needed to apply the interval integral fundamental theorem of calculus.
-/
lemma hasDerivAt_bivariateGaussian_real_Ici_prod_Ici (ρ a b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun t => (bivariateGaussian t).real (Set.Ici (a, b)))
      (bivariateGaussianPDF ρ a b) ρ := by
  -- Transport Plackett's `HasDerivAt` statement for `Iic` using the quadrant symmetry.
  have hEq :
      (fun t => (bivariateGaussian t).real (Set.Ici (a, b))) =
        fun t => (bivariateGaussian t).real (Set.Iic (-a, -b)) := by
    funext t
    simpa using (bivariateGaussian_real_Ici_prod_Ici_eq_Iic_prod_Iic (ρ := t) (a := a) (b := b))
  have hpl :
      HasDerivAt (fun t => (bivariateGaussian t).real (Set.Iic (-a, -b)))
        (bivariateGaussianPDF ρ (-a) (-b)) ρ :=
    plackett_hasDerivAt (ρ := ρ) (a := -a) (b := -b) hρ hρ1
  simpa [hEq, bivariateGaussianPDF_negate_both] using hpl

/--
On any compact interval `[ρ₀, ρ₁]` with `0 < ρ₀` and `ρ₁ < 1`, the bivariate Gaussian PDF at
`(a, b)` is continuous in the correlation parameter.
-/
lemma continuousOn_bivariateGaussianPDF_Icc (a b ρ₀ ρ₁ : ℝ) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₁ < 1) :
    ContinuousOn (fun ρ => bivariateGaussianPDF ρ a b) (Set.Icc ρ₀ ρ₁) := by
  intro ρ hρ
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ.2 hρ₁
  have hneg1 : (-1 : ℝ) < ρ := by
    have : (-1 : ℝ) < ρ₀ := by linarith [hρ₀]
    exact lt_of_lt_of_le this hρ.1
  have habs : |ρ| < 1 := abs_lt.2 ⟨hneg1, hρ_lt1⟩
  have hσsq_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one ρ habs
  have hσ_ne : Real.sqrt (1 - ρ ^ 2) ≠ 0 :=
    (Real.sqrt_ne_zero').2 hσsq_pos
  have hden_ne : (2 * Real.pi * Real.sqrt (1 - ρ ^ 2)) ≠ 0 := by
    have : (2 * Real.pi) ≠ (0 : ℝ) := by
      have : (0 : ℝ) < 2 * Real.pi := by nlinarith [Real.pi_pos]
      exact ne_of_gt this
    exact mul_ne_zero this hσ_ne
  have hcont_den :
      ContinuousAt (fun t : ℝ => (2 * Real.pi * Real.sqrt (1 - t ^ 2))⁻¹) ρ := by
    let base : ℝ → ℝ := fun t : ℝ => (2 * Real.pi) * Real.sqrt (1 - t ^ 2)
    have hcont_base : ContinuousAt base ρ := by
      have hpow : ContinuousAt (fun t : ℝ => t ^ 2) ρ :=
        (continuousAt_id.pow 2)
      have hinner : ContinuousAt (fun t : ℝ => 1 - t ^ 2) ρ :=
        continuousAt_const.sub hpow
      have hsqrt1 : ContinuousAt (fun u : ℝ => Real.sqrt u) (1 - ρ ^ 2) :=
        Real.continuous_sqrt.continuousAt
      have hsqrt : ContinuousAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) ρ :=
        (ContinuousAt.comp (x := ρ) (f := fun t : ℝ => 1 - t ^ 2) (g := fun u : ℝ => Real.sqrt u)
          hsqrt1 hinner)
      have hconst : ContinuousAt (fun _t : ℝ => (2 * Real.pi : ℝ)) ρ := continuousAt_const
      unfold base
      change ContinuousAt
        ((fun _t : ℝ => (2 * Real.pi : ℝ)) *
          fun t : ℝ => Real.sqrt (1 - t ^ 2)) ρ
      exact hconst.mul hsqrt
    have hinv : ContinuousAt Inv.inv (base ρ) :=
      (NormedField.continuousAt_inv (x := base ρ)).2 (by
        simpa [base, mul_assoc] using hden_ne)
    have hcomp : ContinuousAt (fun t : ℝ => (base t)⁻¹) ρ := ContinuousAt.comp hinv hcont_base
    simpa [base, mul_assoc] using hcomp
  have hcont_exp :
      ContinuousAt
          (fun t : ℝ =>
            Real.exp (-(a ^ 2 - 2 * t * a * b + b ^ 2) / (2 * (1 - t ^ 2)))) ρ := by
    -- Continuity of the exponent, using `1 - ρ² ≠ 0` for `|ρ| < 1`.
    have hden_ne' : (2 * (1 - ρ ^ 2)) ≠ 0 := by
      nlinarith [hσsq_pos]
    have hterm : ContinuousAt (fun t : ℝ => 2 * t * a * b) ρ := by
      have h2t : ContinuousAt (fun t : ℝ => (2 : ℝ) * t) ρ :=
        (continuousAt_const.mul continuousAt_id)
      have h2ta : ContinuousAt (fun t : ℝ => ((2 : ℝ) * t) * a) ρ :=
        h2t.mul continuousAt_const
      have h2tab : ContinuousAt (fun t : ℝ => (((2 : ℝ) * t) * a) * b) ρ :=
        h2ta.mul continuousAt_const
      simpa [mul_assoc, mul_left_comm, mul_comm] using h2tab
    have hpoly : ContinuousAt (fun t : ℝ => a ^ 2 - 2 * t * a * b + b ^ 2) ρ := by
      have hconst1 : ContinuousAt (fun _t : ℝ => a ^ 2) ρ := continuousAt_const
      have hconst2 : ContinuousAt (fun _t : ℝ => b ^ 2) ρ := continuousAt_const
      exact (hconst1.sub hterm).add hconst2
    have hcont_num :
        ContinuousAt (fun t : ℝ => -(a ^ 2 - 2 * t * a * b + b ^ 2)) ρ :=
      hpoly.neg
    have hpow : ContinuousAt (fun t : ℝ => t ^ 2) ρ :=
      (continuousAt_id.pow 2)
    have hinner : ContinuousAt (fun t : ℝ => 1 - t ^ 2) ρ :=
      continuousAt_const.sub hpow
    let den : ℝ → ℝ := fun t : ℝ => 2 * (1 - t ^ 2)
    have hcont_den' : ContinuousAt den ρ := by
      change ContinuousAt ((fun _t : ℝ => (2 : ℝ)) * fun t : ℝ => 1 - t ^ 2) ρ
      exact continuousAt_const.mul hinner
    have hcont_inner :
        ContinuousAt (fun t : ℝ => (-(a ^ 2 - 2 * t * a * b + b ^ 2)) / (2 * (1 - t ^ 2))) ρ := by
      have hinv : ContinuousAt Inv.inv (den ρ) :=
        (NormedField.continuousAt_inv (x := den ρ)).2 (by simpa [den] using hden_ne')
      have hdenInv : ContinuousAt (fun t : ℝ => (den t)⁻¹) ρ := ContinuousAt.comp hinv hcont_den'
      simp only [div_eq_mul_inv]
      change ContinuousAt
        ((fun t : ℝ => -(a ^ 2 - 2 * t * a * b + b ^ 2)) *
          fun t : ℝ => (2 * (1 - t ^ 2))⁻¹) ρ
      exact hcont_num.mul hdenInv
    have hexp1 :
        ContinuousAt (fun u : ℝ => Real.exp u)
          ((-(a ^ 2 - 2 * ρ * a * b + b ^ 2)) / (2 * (1 - ρ ^ 2))) :=
      Real.continuous_exp.continuousAt
    simpa [Function.comp_def] using
      (ContinuousAt.comp (x := ρ) (f := fun t : ℝ =>
          (-(a ^ 2 - 2 * t * a * b + b ^ 2)) / (2 * (1 - t ^ 2)))
        (g := fun u : ℝ => Real.exp u) hexp1 hcont_inner)
  have hcont : ContinuousAt (fun t : ℝ => bivariateGaussianPDF t a b) ρ := by
    unfold bivariateGaussianPDF
    change ContinuousAt
      ((fun t : ℝ => (2 * Real.pi * Real.sqrt (1 - t ^ 2))⁻¹) *
        fun t : ℝ => Real.exp (-(a ^ 2 - 2 * t * a * b + b ^ 2) / (2 * (1 - t ^ 2)))) ρ
    exact hcont_den.mul hcont_exp
  exact hcont.continuousWithinAt

/--
Integral form of the rectangle probability difference:

`P_ρ1[X≥a,Y≥b] - P_ρ0[X≥a,Y≥b] = ∫_{ρ0}^{ρ1} bivariateGaussianPDF ρ a b dρ`,
for `0 < ρ₀ ≤ ρ₁ < 1`.
-/
theorem bivariateGaussian_real_Ici_prod_Ici_sub_eq_intervalIntegral_pdf
    (a b ρ₀ ρ₁ : ℝ) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₁ < 1) (hρ : ρ₀ ≤ ρ₁) :
    (bivariateGaussian ρ₁).real (Set.Ici (a, b)) -
        (bivariateGaussian ρ₀).real (Set.Ici (a, b)) =
      ∫ ρ in ρ₀..ρ₁, bivariateGaussianPDF ρ a b := by
  let F : ℝ → ℝ := fun ρ => (bivariateGaussian ρ).real (Set.Ici (a, b))
  have hdiff : ∀ ρ ∈ Set.uIcc ρ₀ ρ₁, DifferentiableAt ℝ F ρ := by
    intro ρ hρI
    have hρI' : ρ₀ ≤ ρ ∧ ρ ≤ ρ₁ := by
      simpa [Set.uIcc, hρ, min_eq_left hρ, max_eq_right hρ] using hρI
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₀ hρI'.1
    have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρI'.2 hρ₁
    exact (hasDerivAt_bivariateGaussian_real_Ici_prod_Ici (ρ := ρ) (a := a) (b := b)
      hρ_pos hρ_lt1).differentiableAt
  have hcont_pdf : ContinuousOn (fun ρ => bivariateGaussianPDF ρ a b) (Set.uIcc ρ₀ ρ₁) := by
    have : Set.uIcc ρ₀ ρ₁ = Set.Icc ρ₀ ρ₁ := by
      simp [Set.uIcc, hρ]
    simpa [this] using
      continuousOn_bivariateGaussianPDF_Icc (a := a) (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) hρ₀ hρ₁
  have hint_pdf : IntervalIntegrable (fun ρ => bivariateGaussianPDF ρ a b) volume ρ₀ ρ₁ :=
    hcont_pdf.intervalIntegrable
  have hEq_deriv : Set.EqOn (deriv F) (fun ρ => bivariateGaussianPDF ρ a b) (Set.uIcc ρ₀ ρ₁) := by
    intro ρ hρI
    have hρI' : ρ₀ ≤ ρ ∧ ρ ≤ ρ₁ := by
      simpa [Set.uIcc, hρ, min_eq_left hρ, max_eq_right hρ] using hρI
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₀ hρI'.1
    have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρI'.2 hρ₁
    have hderiv :=
      deriv_bivariateGaussian_real_Ici_prod_Ici (ρ := ρ) (a := a) (b := b) hρ_pos hρ_lt1
    simpa [F] using hderiv
  have hEq_deriv_Ioc :
      Set.EqOn (deriv F) (fun ρ => bivariateGaussianPDF ρ a b) (Set.uIoc ρ₀ ρ₁) := by
    intro ρ hρI
    exact hEq_deriv (x := ρ) (Set.uIoc_subset_uIcc hρI)
  have hint_deriv : IntervalIntegrable (deriv F) volume ρ₀ ρ₁ :=
    (intervalIntegrable_congr (f := deriv F) (g := fun ρ => bivariateGaussianPDF ρ a b)
      (a := ρ₀) (b := ρ₁) hEq_deriv_Ioc).2 hint_pdf
  have hFTC : (∫ ρ in ρ₀..ρ₁, deriv F ρ) = F ρ₁ - F ρ₀ :=
    intervalIntegral.integral_deriv_eq_sub (f := F) hdiff hint_deriv
  have hInt_congr :
      (∫ ρ in ρ₀..ρ₁, deriv F ρ) = ∫ ρ in ρ₀..ρ₁, bivariateGaussianPDF ρ a b := by
    exact intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) (a := ρ₀) (b := ρ₁) hEq_deriv
  -- Replace the integral of `deriv F` by the integral of the explicit PDF, and rearrange.
  have : F ρ₁ - F ρ₀ = ∫ ρ in ρ₀..ρ₁, bivariateGaussianPDF ρ a b := by
    simpa [hInt_congr] using hFTC.symm
  simpa [F, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this

/-! ## Rectangle probabilities along the time parameter `t` (`ρ = exp(-t)`) -/

/--
Time-parametrized upper-quadrant rectangle probability

`F(u,v,t) = P_{(X,Y)~bivariateGaussian(exp(-t))}[X ≥ u, Y ≥ v]`.

This is the paper's `F_{ab}(t)` (up to the `≤/≥` convention).
-/
noncomputable def rectProbExpNeg (u v t : ℝ) : ℝ :=
  (bivariateGaussian (Real.exp (-t))).real (Set.Ici (u, v))

/--
Derivative of `rectProbExpNeg` in the time parameter `t`:

`d/dt rectProbExpNeg(u,v,t) = -(exp(-t)) * bivariateGaussianPDF(exp(-t), u, v)`.

This is the Plackett-based counterpart of the paper's integration-by-parts computation of
`F'_{ab}`.
-/
lemma hasDerivAt_rectProbExpNeg (u v t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun τ => rectProbExpNeg (u := u) (v := v) τ)
      (-(Real.exp (-t)) * bivariateGaussianPDF (Real.exp (-t)) u v) t := by
  -- Outer derivative in `ρ`, at `ρ = exp(-t)`.
  have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hρ_lt1 : Real.exp (-t) < 1 := by
    -- since `-t < 0`
    simpa using (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have houter :
      HasDerivAt (fun ρ => (bivariateGaussian ρ).real (Set.Ici (u, v)))
        (bivariateGaussianPDF (Real.exp (-t)) u v) (Real.exp (-t)) :=
    hasDerivAt_bivariateGaussian_real_Ici_prod_Ici (ρ := Real.exp (-t)) (a := u) (b := v) hρ_pos hρ_lt1
  -- Inner derivative: `τ ↦ exp(-τ)`.
  have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1) t := by
    simpa using (hasDerivAt_neg t)
  have hinner : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-t)) t := by
    have hexp : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp (-t)) (-t) :=
      Real.hasDerivAt_exp (-t)
    have := hexp.comp t hneg
    simpa [Function.comp_def, mul_assoc] using this
  -- Chain rule.
  simpa [rectProbExpNeg, Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
    houter.comp t hinner

lemma deriv_rectProbExpNeg (u v t : ℝ) (ht : 0 < t) :
    deriv (fun τ => rectProbExpNeg (u := u) (v := v) τ) t =
      (-(Real.exp (-t)) * bivariateGaussianPDF (Real.exp (-t)) u v) :=
  (hasDerivAt_rectProbExpNeg (u := u) (v := v) (t := t) ht).deriv

/--
Integral form of the rectangle probability difference in the time parameter:

`rectProbExpNeg(u,v,t) - rectProbExpNeg(u,v,t+s) = ∫_{t}^{t+s} exp(-τ) * pdf(exp(-τ),u,v) dτ`.

This is the fundamental-theorem-of-calculus step in the proof of the norm/noise-sensitivity
lemma.
-/
theorem rectProbExpNeg_sub_eq_intervalIntegral_exp_neg_mul_pdf
    (u v t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    rectProbExpNeg (u := u) (v := v) t - rectProbExpNeg (u := u) (v := v) (t + s) =
      ∫ τ in t..(t + s), Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v := by
  have ht' : t ≤ t + s := by linarith
  -- Derivative on the whole closed interval.
  have hderiv :
      ∀ τ ∈ Set.uIcc t (t + s),
        HasDerivAt (fun x => rectProbExpNeg (u := u) (v := v) x)
          (-(Real.exp (-τ)) * bivariateGaussianPDF (Real.exp (-τ)) u v) τ := by
    intro τ hτ
    have hτ' : τ ∈ Set.Icc t (t + s) := by
      simpa [Set.uIcc_of_le ht'] using hτ
    have hτpos : 0 < τ := lt_of_lt_of_le ht hτ'.1
    simpa using (hasDerivAt_rectProbExpNeg (u := u) (v := v) (t := τ) hτpos)
  -- Interval integrability of the derivative follows from continuity on a compact interval.
  have hcont_exp : ContinuousOn (fun τ : ℝ => Real.exp (-τ)) (Set.uIcc t (t + s)) :=
    (Real.continuous_exp.comp (continuous_neg)).continuousOn
  have hρ0 : 0 < Real.exp (-(t + s)) := Real.exp_pos _
  have hρ1 : Real.exp (-t) < 1 := by
    simpa using (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have hcont_pdf :
      ContinuousOn (fun ρ : ℝ => bivariateGaussianPDF ρ u v)
        (Set.Icc (Real.exp (-(t + s))) (Real.exp (-t))) :=
    continuousOn_bivariateGaussianPDF_Icc (a := u) (b := v)
      (ρ₀ := Real.exp (-(t + s))) (ρ₁ := Real.exp (-t)) hρ0 hρ1
  have hmaps :
      Set.MapsTo (fun τ : ℝ => Real.exp (-τ)) (Set.uIcc t (t + s))
        (Set.Icc (Real.exp (-(t + s))) (Real.exp (-t))) := by
    intro τ hτ
    have hτ' : τ ∈ Set.Icc t (t + s) := by
      simpa [Set.uIcc_of_le ht'] using hτ
    rcases hτ' with ⟨htτ, hτts⟩
    constructor
    · -- lower bound: `exp (-(t+s)) ≤ exp (-τ)` since `-(t+s) ≤ -τ`.
      have : (-(t + s)) ≤ (-τ) := by linarith
      exact (Real.exp_le_exp.2 this)
    · -- upper bound: `exp (-τ) ≤ exp (-t)` since `-τ ≤ -t`.
      have : (-τ) ≤ (-t) := by linarith
      exact (Real.exp_le_exp.2 this)
  have hcont_pdf_comp :
      ContinuousOn (fun τ : ℝ => bivariateGaussianPDF (Real.exp (-τ)) u v)
        (Set.uIcc t (t + s)) :=
    hcont_pdf.comp hcont_exp hmaps
  have hcont_deriv :
      ContinuousOn (fun τ : ℝ => (-(Real.exp (-τ)) * bivariateGaussianPDF (Real.exp (-τ)) u v))
        (Set.uIcc t (t + s)) := by
    exact hcont_exp.neg.mul hcont_pdf_comp
  have hint :
      IntervalIntegrable (fun τ : ℝ => (-(Real.exp (-τ)) * bivariateGaussianPDF (Real.exp (-τ)) u v))
        volume t (t + s) :=
    hcont_deriv.intervalIntegrable
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t + s) (f := fun x =>
        rectProbExpNeg (u := u) (v := v) x)
      (f' := fun τ => (-(Real.exp (-τ)) * bivariateGaussianPDF (Real.exp (-τ)) u v))
      hderiv hint
  -- Rearrange: `∫ -(...) = F(t+s) - F(t)` into the desired `F(t) - F(t+s) = ∫ (...)`.
  have hFTC' :
      ∫ τ in t..(t + s), Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v =
        rectProbExpNeg (u := u) (v := v) t - rectProbExpNeg (u := u) (v := v) (t + s) := by
    have : ∫ τ in t..(t + s), (-(Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v)) =
        rectProbExpNeg (u := u) (v := v) (t + s) - rectProbExpNeg (u := u) (v := v) t := by
      simpa [sub_eq_add_neg, mul_assoc] using hFTC
    have := congrArg Neg.neg this
    simpa [intervalIntegral.integral_neg, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hFTC'.symm

/-- Interval integrability of the Plackett integrand on a positive interval. -/
lemma intervalIntegrable_exp_neg_mul_pdf
    (u v t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    IntervalIntegrable (fun τ : ℝ => Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v)
      volume t (t + s) := by
  have ht' : t ≤ t + s := by linarith
  have hcont_exp : ContinuousOn (fun τ : ℝ => Real.exp (-τ)) (Set.uIcc t (t + s)) :=
    (Real.continuous_exp.comp (continuous_neg)).continuousOn
  have hρ0 : 0 < Real.exp (-(t + s)) := Real.exp_pos _
  have hρ1 : Real.exp (-t) < 1 := by
    simpa using (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have hcont_pdf :
      ContinuousOn (fun ρ : ℝ => bivariateGaussianPDF ρ u v)
        (Set.Icc (Real.exp (-(t + s))) (Real.exp (-t))) :=
    continuousOn_bivariateGaussianPDF_Icc (a := u) (b := v)
      (ρ₀ := Real.exp (-(t + s))) (ρ₁ := Real.exp (-t)) hρ0 hρ1
  have hmaps :
      Set.MapsTo (fun τ : ℝ => Real.exp (-τ)) (Set.uIcc t (t + s))
        (Set.Icc (Real.exp (-(t + s))) (Real.exp (-t))) := by
    intro τ hτ
    have hτ' : τ ∈ Set.Icc t (t + s) := by
      simpa [Set.uIcc_of_le ht'] using hτ
    rcases hτ' with ⟨htτ, hτts⟩
    constructor
    · have : (-(t + s)) ≤ (-τ) := by linarith
      exact (Real.exp_le_exp.2 this)
    · have : (-τ) ≤ (-t) := by linarith
      exact (Real.exp_le_exp.2 this)
  have hcont_pdf_comp :
      ContinuousOn (fun τ : ℝ => bivariateGaussianPDF (Real.exp (-τ)) u v)
        (Set.uIcc t (t + s)) :=
    hcont_pdf.comp hcont_exp hmaps
  have hcont :
      ContinuousOn (fun τ : ℝ => Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v)
        (Set.uIcc t (t + s)) :=
    hcont_exp.mul hcont_pdf_comp
  exact hcont.intervalIntegrable

/-- `t ↦ rectProbExpNeg u v t` is nonincreasing on `t > 0`. -/
lemma rectProbExpNeg_antitone_time (u v t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    rectProbExpNeg (u := u) (v := v) t ≥ rectProbExpNeg (u := u) (v := v) (t + s) := by
  have htle : t ≤ t + s := by linarith
  have hEq :=
    rectProbExpNeg_sub_eq_intervalIntegral_exp_neg_mul_pdf (u := u) (v := v) (t := t) (s := s) ht hs
  have hnonneg :
      0 ≤ ∫ τ in t..(t + s), Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v := by
    refine intervalIntegral.integral_nonneg_of_forall htle ?_
    intro τ
    have : 0 ≤ Real.exp (-τ) := le_of_lt (Real.exp_pos _)
    have : 0 ≤ Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (bivariateGaussianPDF_nonneg _ _ _)
    simpa using this
  -- From `F t - F (t+s) = integral ≥ 0`.
  linarith [hEq, hnonneg]

lemma rectProbExpNeg_sub_ge_sub_one_of_one_le
    (u v t s : ℝ) (ht : 0 < t) (hs : 1 ≤ s) :
    rectProbExpNeg (u := u) (v := v) t - rectProbExpNeg (u := u) (v := v) (t + s) ≥
      rectProbExpNeg (u := u) (v := v) t - rectProbExpNeg (u := u) (v := v) (t + 1) := by
  have hmono : rectProbExpNeg (u := u) (v := v) (t + 1) ≥ rectProbExpNeg (u := u) (v := v) (t + s) := by
    by_cases hse : s = 1
    · -- equality case
      simp [hse]
    · have hslt : (1 : ℝ) < s := lt_of_le_of_ne hs (Ne.symm hse)
      have hts : 0 < t + 1 := by linarith
      have hdiff : 0 < s - 1 := sub_pos.2 hslt
      have : rectProbExpNeg (u := u) (v := v) (t + 1) ≥
          rectProbExpNeg (u := u) (v := v) ((t + 1) + (s - 1)) :=
        rectProbExpNeg_antitone_time (u := u) (v := v) (t := t + 1) (s := s - 1) hts hdiff
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  linarith

/-- Normalization identity used to rewrite Plackett's PDF in the paper's `k_t` form. -/
lemma exp_neg_mul_bivariateGaussian_normalization_eq (t : ℝ) (ht : 0 < t) :
    Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ = k_t t / (2 * Real.pi) := by
  have ht0 : ¬ t ≤ 0 := not_le.2 ht
  have hk : k_t t = 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
    simp [k_t, k_t', ht0]
  have hsub :
      (1 - Real.exp (-2 * t)) = (Real.exp (2 * t) - 1) / Real.exp (2 * t) := by
    have hexp_ne0 : Real.exp (2 * t) ≠ 0 := Real.exp_ne_zero _
    calc
      1 - Real.exp (-2 * t) = 1 - (1 / Real.exp (2 * t)) := by
        simp [Real.exp_neg, one_div]
      _ = (Real.exp (2 * t) - 1) / Real.exp (2 * t) := by
        simpa using (one_sub_div (a := (1 : ℝ)) (b := Real.exp (2 * t)) hexp_ne0)
  have hsqrt_exp : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
    have h := Real.exp_half (2 * t)
    simpa using h.symm
  have hsqrt_one_sub :
      Real.sqrt (1 - Real.exp (-2 * t)) = Real.sqrt (Real.exp (2 * t) - 1) / Real.exp t := by
    have hnonneg : 0 ≤ Real.exp (2 * t) - 1 := le_of_lt (exp_two_t_sub_one_pos t ht)
    calc
      Real.sqrt (1 - Real.exp (-2 * t))
          = Real.sqrt ((Real.exp (2 * t) - 1) / Real.exp (2 * t)) := by
              rw [hsub]
      _ = Real.sqrt (Real.exp (2 * t) - 1) / Real.sqrt (Real.exp (2 * t)) := by
              simpa using (Real.sqrt_div hnonneg (Real.exp (2 * t)))
      _ = Real.sqrt (Real.exp (2 * t) - 1) / Real.exp t := by
              simp [hsqrt_exp]
  have hscale :
      Real.exp (-t) * (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ = k_t t := by
    -- Convert to the `exp t / sqrt(...)` form, then use `exp(-t) * exp(t) = 1`.
    have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
      calc
        Real.exp (-t) * Real.exp t = Real.exp (-t + t) := by
          simpa [Real.exp_add] using (Eq.symm (Real.exp_add (-t) t))
        _ = 1 := by simp
    calc
      Real.exp (-t) * (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹
          = Real.exp (-t) * (Real.sqrt (Real.exp (2 * t) - 1) / Real.exp t)⁻¹ := by
              rw [hsqrt_one_sub]
      _ = Real.exp (-t) * (Real.exp t / Real.sqrt (Real.exp (2 * t) - 1)) := by
              simp [inv_div]
      _ = (Real.exp (-t) * Real.exp t) / Real.sqrt (Real.exp (2 * t) - 1) := by
              simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
              simp [hexp_mul, div_eq_mul_inv]
      _ = k_t t := by
              simp [hk]
  -- Package the normalization constant: `(2πσ)⁻¹ = (2π)⁻¹ * σ⁻¹`.
  calc
    Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - Real.exp (-2 * t)))⁻¹
        = Real.exp (-t) * ((2 * Real.pi)⁻¹ * (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹) := by
            simp [mul_assoc, mul_left_comm, mul_comm]
    _ = (Real.exp (-t) * (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹) * (2 * Real.pi)⁻¹ := by
            simp [mul_assoc, mul_left_comm, mul_comm]
    _ = (k_t t) * (2 * Real.pi)⁻¹ := by
            simpa using congrArg (fun z => z * (2 * Real.pi)⁻¹) hscale
    _ = k_t t / (2 * Real.pi) := by
            simp [div_eq_mul_inv]

/-- `exp(-t) * bivariateGaussianPDF(exp(-t),u,v)` rewritten in the `k_t` form from the paper. -/
lemma exp_neg_mul_bivariateGaussianPDF_eq (u v t : ℝ) (ht : 0 < t) :
    Real.exp (-t) * bivariateGaussianPDF (Real.exp (-t)) u v =
      (k_t t / (2 * Real.pi)) *
        Real.exp (-(u ^ 2 - 2 * Real.exp (-t) * u * v + v ^ 2) / (2 * (1 - Real.exp (-2 * t)))) := by
  have hρsq : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
    calc
      (Real.exp (-t)) ^ 2 = Real.exp (-t) * Real.exp (-t) := by simp [pow_two]
      _ = Real.exp (-t + -t) := by
        simp [Real.exp_add]
      _ = Real.exp (-2 * t) := by ring_nf
  have hnorm := exp_neg_mul_bivariateGaussian_normalization_eq (t := t) ht
  -- Unfold the PDF, rewrite `ρ^2`, and isolate the normalization factor.
  have hpdf :
      bivariateGaussianPDF (Real.exp (-t)) u v =
        (2 * Real.pi * Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ *
          Real.exp (-(u ^ 2 - 2 * Real.exp (-t) * u * v + v ^ 2) / (2 * (1 - Real.exp (-2 * t)))) := by
    unfold bivariateGaussianPDF
    simp (config := { zeta := true }) [hρsq, mul_assoc, mul_left_comm, mul_comm]
  calc
    Real.exp (-t) * bivariateGaussianPDF (Real.exp (-t)) u v
        = Real.exp (-t) *
            ((2 * Real.pi * Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ *
              Real.exp (-(u ^ 2 - 2 * Real.exp (-t) * u * v + v ^ 2) / (2 * (1 - Real.exp (-2 * t))))) := by
            simp [hpdf]
    _ = (Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - Real.exp (-2 * t)))⁻¹) *
          Real.exp (-(u ^ 2 - 2 * Real.exp (-t) * u * v + v ^ 2) / (2 * (1 - Real.exp (-2 * t)))) := by
            simp [mul_assoc]
    _ = (k_t t / (2 * Real.pi)) *
          Real.exp (-(u ^ 2 - 2 * Real.exp (-t) * u * v + v ^ 2) / (2 * (1 - Real.exp (-2 * t)))) := by
            rw [hnorm]

lemma deriv_rectProbExpNeg_eq_neg_k_t_mul_exp (u v t : ℝ) (ht : 0 < t) :
    deriv (fun τ => rectProbExpNeg (u := u) (v := v) τ) t =
      -((k_t t / (2 * Real.pi)) *
        Real.exp (-(u ^ 2 - 2 * Real.exp (-t) * u * v + v ^ 2) / (2 * (1 - Real.exp (-2 * t))))) := by
  have h1 := deriv_rectProbExpNeg (u := u) (v := v) (t := t) ht
  have h2 := exp_neg_mul_bivariateGaussianPDF_eq (u := u) (v := v) (t := t) ht
  -- `deriv = -(exp(-t))*pdf = -((k_t/(2π))*exp(...))`.
  simpa [mul_assoc, mul_left_comm, mul_comm, h2] using h1

/--
Pointwise lower bound on the exponential term in the small-`s` bound:
drop the cross term and replace `1 - exp(-2τ)` by `1 - exp(-2t)` for `τ ≥ t`.
-/
lemma exp_term_ge_of_le {u v t τ : ℝ} (ht : 0 < t) (hτ : t ≤ τ) :
    Real.exp (-(u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) / (2 * (1 - Real.exp (-2 * τ)))) ≥
      Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) := by
  have hτpos : 0 < τ := lt_of_lt_of_le ht hτ
  have hden_t_pos : 0 < 1 - Real.exp (-2 * t) := by
    have hlt : Real.exp (-2 * t) < 1 := by
      have : (-2 * t) < 0 := by linarith
      simpa using (Real.exp_lt_one_iff.2 this)
    linarith
  have hden_τ_pos : 0 < 1 - Real.exp (-2 * τ) := by
    have hlt : Real.exp (-2 * τ) < 1 := by
      have : (-2 * τ) < 0 := by linarith
      simpa using (Real.exp_lt_one_iff.2 this)
    linarith
  have hden_le : (1 - Real.exp (-2 * t)) ≤ (1 - Real.exp (-2 * τ)) := by
    have hmono :
        Real.exp (-2 * τ) ≤ Real.exp (-2 * t) := by
      -- `-2τ ≤ -2t` since `t ≤ τ`.
      have : (-2 * τ) ≤ (-2 * t) := by nlinarith
      exact (Real.exp_le_exp.2 this)
    linarith
  set ρ : ℝ := Real.exp (-τ)
  have hρ0 : 0 ≤ ρ := le_of_lt (Real.exp_pos _)
  have hρ1 : ρ ≤ 1 := by
    have hlt : ρ < 1 := by
      have : (-τ) < 0 := neg_lt_zero.2 hτpos
      simpa [ρ] using (Real.exp_lt_one_iff.2 this)
    exact le_of_lt hlt
  have hquad_le : u ^ 2 - 2 * ρ * u * v + v ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    have hcross : -2 * ρ * u * v ≤ u ^ 2 + v ^ 2 := by
      have h1 : -(u * v) ≤ |u * v| := neg_le_abs (u * v)
      have h2 : (2 * ρ) * (-(u * v)) ≤ (2 * ρ) * |u * v| :=
        mul_le_mul_of_nonneg_left h1 (by nlinarith [hρ0])
      have h3 : -2 * ρ * u * v ≤ 2 * ρ * (|u| * |v|) := by
        simpa [mul_assoc, abs_mul, ρ, pow_two] using h2
      have h4 : 2 * ρ * (|u| * |v|) ≤ 2 * (|u| * |v|) := by
        have : (2 * ρ) ≤ 2 := by nlinarith [hρ1]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h5 : 2 * (|u| * |v|) ≤ u ^ 2 + v ^ 2 := by
        -- `2ab ≤ a^2 + b^2` with `a = |u|`, `b = |v|`.
        simpa [pow_two, sq_abs, mul_assoc, mul_left_comm, mul_comm] using
          (two_mul_le_add_sq (|u|) (|v|))
      exact le_trans (le_trans h3 h4) h5
    linarith
  have hA_le :
      (u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
            (2 * (1 - Real.exp (-2 * τ))) ≤
          (u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)) := by
    have hA1 :
        (u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
              (2 * (1 - Real.exp (-2 * τ))) ≤
            (u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * τ)) := by
      have hden : 0 ≤ 2 * (1 - Real.exp (-2 * τ)) := by nlinarith [hden_τ_pos]
      have :=
        (div_le_div_of_nonneg_right (by simpa [ρ, mul_assoc, mul_left_comm, mul_comm] using hquad_le) hden)
      simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this
    have hA2 :
        (u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * τ)) ≤
          (u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)) := by
      have hnum : 0 ≤ u ^ 2 + v ^ 2 := by nlinarith
      have hinv :
          (1 / (1 - Real.exp (-2 * τ))) ≤ (1 / (1 - Real.exp (-2 * t))) :=
        one_div_le_one_div_of_le hden_t_pos hden_le
      have := mul_le_mul_of_nonneg_left hinv hnum
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact le_trans hA1 hA2
  have hneg :
      -((u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) ≤
        -((u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
          (2 * (1 - Real.exp (-2 * τ)))) :=
    (neg_le_neg_iff.2 hA_le)
  -- Exponent comparison via monotonicity of `exp`.
  have hexp := (Real.exp_le_exp.2 hneg)
  rw [neg_div (1 - Real.exp (-2 * t)) (u ^ 2 + v ^ 2)]
  rw [neg_div (2 * (1 - Real.exp (-2 * τ))) (u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2)]
  simpa [ge_iff_le] using hexp

/-!
### Converting the exponential term into Gaussian isoperimetric profile factors

In the paper, the lower bound for the rectangle probability difference involves the factor

`exp (-(u^2+v^2)/(1-e^{-2t}))`.

To match the denominators in the norm/noise-sensitivity lemma, we rewrite this term using the 1D
Gaussian PDF `φ`:

`φ(u) φ(v) = (2π)⁻¹ * exp (-(u^2+v^2)/2)`.

Raising both sides to the exponent `2/(1-e^{-2t})` gives a comparison where the
normalization constant contributes only a factor `((2π)⁻¹)^{2/(1-e^{-2t})} ≤ 1`. Hence

`exp (-(u^2+v^2)/(1-e^{-2t})) ≥ (φ(u)φ(v))^{2/(1-e^{-2t})}`.
-/

/-- For `t > 0`, `exp(-(u² + v²)/(1 - e^{-2t})) ≥ (φ(u) φ(v))^{2/(1 - e^{-2t})}`, where
`φ = stdNormalPDF`. -/
lemma exp_neg_u2v2_div_one_sub_exp_neg_two_ge_pdf_mul_rpow
    (u v t : ℝ) (ht : 0 < t) :
    Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) ≥
      (stdNormalPDF u * stdNormalPDF v) ^ (2 / (1 - Real.exp (-2 * t))) := by
  have hden_pos : 0 < (1 - Real.exp (-2 * t)) := by
    have hlt : Real.exp (-2 * t) < 1 := by
      have : (-2 * t) < 0 := by linarith
      simpa using (Real.exp_lt_one_iff.2 this)
    linarith
  set α : ℝ := 2 / (1 - Real.exp (-2 * t))
  have hα_nonneg : 0 ≤ α := by
    have : (0 : ℝ) ≤ 2 := by norm_num
    exact div_nonneg this hden_pos.le
  have h2pi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hconst_le_one : ((2 * Real.pi)⁻¹ : ℝ) ≤ 1 := by
    -- `1 ≤ 2π`, hence `1/(2π) ≤ 1`.
    have h1le : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1le
    simpa [one_div] using h
  have hconst_rpow_le_one : ((2 * Real.pi)⁻¹ : ℝ) ^ α ≤ 1 :=
    Real.rpow_le_one (by positivity : 0 ≤ ((2 * Real.pi)⁻¹ : ℝ)) hconst_le_one hα_nonneg

  -- Compute `stdNormalPDF u * stdNormalPDF v`.
  have hpdf_mul :
      stdNormalPDF u * stdNormalPDF v =
        ((2 * Real.pi)⁻¹ : ℝ) * Real.exp (-(u ^ 2 + v ^ 2) / 2) := by
    unfold stdNormalPDF
    -- First, combine the exponential factors.
    have hexp :
        Real.exp (-(u ^ 2) / 2) * Real.exp (-(v ^ 2) / 2) =
          Real.exp (-(u ^ 2 + v ^ 2) / 2) := by
      have hmul :
          Real.exp (-(u ^ 2) / 2) * Real.exp (-(v ^ 2) / 2) =
            Real.exp (-(u ^ 2) / 2 + (-(v ^ 2) / 2)) := by
        simpa using (Real.exp_add (-(u ^ 2) / 2) (-(v ^ 2) / 2)).symm
      simpa [hmul] using congrArg Real.exp (by ring : (-(u ^ 2) / 2 + (-(v ^ 2) / 2)) = (-(u ^ 2 + v ^ 2) / 2))
    -- Next, `(√(2π))⁻¹ * (√(2π))⁻¹ = (2π)⁻¹`.
    have hsqrt_sq : (Real.sqrt (2 * Real.pi) : ℝ) ^ 2 = (2 * Real.pi : ℝ) := by
      simpa [pow_two] using (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    have hconst :
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = ((2 * Real.pi)⁻¹ : ℝ) := by
      have hpos : 0 ≤ (2 * Real.pi : ℝ) := by positivity
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
            = ((Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi)))⁻¹ := by
                simp
        _ = ((Real.sqrt (2 * Real.pi)) ^ 2)⁻¹ := by simp [pow_two]
        _ = ((2 * Real.pi) : ℝ)⁻¹ := by
              rw [hsqrt_sq]
        _ = ((2 * Real.pi)⁻¹ : ℝ) := rfl
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2) / 2))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(u ^ 2) / 2) * Real.exp (-(v ^ 2) / 2)) := by ring
      _ = ((2 * Real.pi)⁻¹ : ℝ) * Real.exp (-(u ^ 2 + v ^ 2) / 2) := by
            rw [hexp]
            rw [hconst]

  -- Rewrite the LHS exponential in the same scale `(-(u^2+v^2)/2) * α`.
  have hexp_eq :
      Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) =
        Real.exp (-(u ^ 2 + v ^ 2) / 2 * α) := by
    simp [α]
    field_simp [hden_pos.ne']

  -- Rewrite the RHS and cancel the common positive exponential factor.
  have hRHS :
      (stdNormalPDF u * stdNormalPDF v) ^ α =
        (((2 * Real.pi)⁻¹ : ℝ) ^ α) * Real.exp (-(u ^ 2 + v ^ 2) / 2 * α) := by
    have hconst0 : 0 ≤ ((2 * Real.pi)⁻¹ : ℝ) := by positivity
    have hexp0 : 0 ≤ Real.exp (-(u ^ 2 + v ^ 2) / 2) := (Real.exp_pos _).le
    calc
      (stdNormalPDF u * stdNormalPDF v) ^ α
          = ((((2 * Real.pi)⁻¹ : ℝ) * Real.exp (-(u ^ 2 + v ^ 2) / 2)) ^ α) := by
              simp [hpdf_mul]
      _ = (((2 * Real.pi)⁻¹ : ℝ) ^ α) * (Real.exp (-(u ^ 2 + v ^ 2) / 2)) ^ α := by
              simpa [mul_assoc] using (Real.mul_rpow hconst0 hexp0 (x := ((2 * Real.pi)⁻¹ : ℝ))
                (y := Real.exp (-(u ^ 2 + v ^ 2) / 2)) (z := α))
      _ = (((2 * Real.pi)⁻¹ : ℝ) ^ α) * Real.exp (-(u ^ 2 + v ^ 2) / 2 * α) := by
              -- `(exp x)^a = exp (x*a)`
              simp [Real.rpow_def_of_pos (Real.exp_pos _), mul_comm]

  -- Use `((2π)⁻¹)^α ≤ 1`.
  have hexp_nonneg : 0 ≤ Real.exp (-(u ^ 2 + v ^ 2) / 2 * α) := (Real.exp_pos _).le
  have hmul :
      (stdNormalPDF u * stdNormalPDF v) ^ α ≤ Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) := by
    rw [hRHS, hexp_eq]
    have := mul_le_mul_of_nonneg_right hconst_rpow_le_one hexp_nonneg
    simpa [mul_assoc] using this
  simpa [α, ge_iff_le] using hmul

/-!
## Lower bounds for `rectProbExpNeg` differences

The paper bounds the difference `F_{uv}(t) - F_{uv}(t+s)` from below by
`min(s,1) * k_{t+1} * exp(-(u^2+v^2)/(1-e^{-2t}))`, separately for small and large `s`. This
shows that small crossflow implies a small time shift.
-/

set_option maxHeartbeats 0 in
private lemma rectProbExpNeg_sub_ge_of_le_one
    (u v t s : ℝ) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) :
    rectProbExpNeg (u := u) (v := v) t - rectProbExpNeg (u := u) (v := v) (t + s) ≥
      s * (k_t (t + 1) / (2 * Real.pi)) *
        Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) := by
  have hts : t ≤ t + s := by linarith
  have hFTC :=
    rectProbExpNeg_sub_eq_intervalIntegral_exp_neg_mul_pdf (u := u) (v := v) (t := t) (s := s) ht hs

  -- Pointwise lower bound on the integrand on `[t, t+s]`.
  have h_integrand :
      ∀ τ ∈ Set.Icc t (t + s),
        (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) ≤
          Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v := by
    intro τ hτ
    have hτ_ge : t ≤ τ := hτ.1
    have hτpos : 0 < τ := lt_of_lt_of_le ht hτ_ge
    have hτ_le : τ ≤ t + 1 := by
      have h1 : τ ≤ t + s := hτ.2
      have h2 : t + s ≤ t + 1 := by linarith
      exact le_trans h1 h2
    have hk_le : k_t (t + 1) ≤ k_t τ := by
      have ht1 : t + 1 ∈ Set.Ioi (0 : ℝ) := by
        have : 0 < t + 1 := by linarith
        simpa [Set.mem_Ioi] using this
      have hτi : τ ∈ Set.Ioi (0 : ℝ) := by
        have : 0 < τ := hτpos
        simpa [Set.mem_Ioi] using this
      exact k_t_antitoneOn_Ioi hτi ht1 hτ_le
    have hnorm := exp_neg_mul_bivariateGaussianPDF_eq (u := u) (v := v) (t := τ) hτpos
    have hexp_ge :=
      exp_term_ge_of_le (u := u) (v := v) (t := t) (τ := τ) ht hτ_ge

    have hπ0 : 0 ≤ (2 * Real.pi : ℝ) := by nlinarith [Real.pi_pos.le]
    have hconst0 : 0 ≤ (k_t (t + 1) / (2 * Real.pi) : ℝ) := by
      have : 0 ≤ k_t (t + 1) := (k_t_pos (t + 1) (by linarith)).le
      exact div_nonneg this hπ0
    have hexp_le :
        Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) ≤
          Real.exp (-(u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
            (2 * (1 - Real.exp (-2 * τ)))) := by
      simpa [ge_iff_le] using hexp_ge
    have hk_div :
        (k_t (t + 1) / (2 * Real.pi)) ≤ (k_t τ / (2 * Real.pi)) :=
      div_le_div_of_nonneg_right hk_le hπ0
    have hstep1 :
        (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) ≤
          (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
              (2 * (1 - Real.exp (-2 * τ)))) :=
      mul_le_mul_of_nonneg_left hexp_le hconst0
    have hstep2 :
        (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
              (2 * (1 - Real.exp (-2 * τ)))) ≤
          (k_t τ / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
              (2 * (1 - Real.exp (-2 * τ)))) :=
      mul_le_mul_of_nonneg_right hk_div (by positivity)
    have hmul : (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) ≤
          (k_t τ / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 - 2 * Real.exp (-τ) * u * v + v ^ 2) /
              (2 * (1 - Real.exp (-2 * τ)))) :=
      le_trans hstep1 hstep2
    simpa [hnorm, mul_assoc, mul_left_comm, mul_comm] using hmul

  -- Integrate the pointwise lower bound.
  have hInt_le :
      (∫ τ in t..(t + s),
          (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)))) ≤
        ∫ τ in t..(t + s), Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v := by
    have hinterp1 :
        IntervalIntegrable
          (fun _τ : ℝ =>
            (k_t (t + 1) / (2 * Real.pi)) *
              Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))))
          volume t (t + s) := by
      exact intervalIntegrable_const (μ := volume) (a := t) (b := t + s)
        (c := (k_t (t + 1) / (2 * Real.pi)) *
              Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))))
    have hinterp2 :
        IntervalIntegrable (fun τ : ℝ => Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v)
          volume t (t + s) :=
      intervalIntegrable_exp_neg_mul_pdf (u := u) (v := v) (t := t) (s := s) ht hs
    simpa using
      (intervalIntegral.integral_mono_on (a := t) (b := t + s) (μ := volume)
        (f := fun _τ : ℝ =>
          (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))))
        (g := fun τ : ℝ => Real.exp (-τ) * bivariateGaussianPDF (Real.exp (-τ)) u v)
        hts hinterp1 hinterp2 h_integrand)

  -- Evaluate the constant interval integral.
  have hInt_const :
      (∫ _τ in t..(t + s),
          (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)))) =
        s * ((k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)))) := by
    -- `∫ const = (t+s - t) * const = s * const`
    have hsub : t + s - t = s := by ring
    calc
      (∫ _τ in t..(t + s),
          (k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)))) =
          (t + s - t) *
            ((k_t (t + 1) / (2 * Real.pi)) *
              Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)))) := by
            simp only [neg_add_rev, neg_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
            ring
      _ = s * ((k_t (t + 1) / (2 * Real.pi)) *
            Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t)))) := by
            rw [hsub]

  -- `rectDiff = ∫ integrand ≥ ∫ const = s*const`.
  linarith [hFTC, hInt_le, hInt_const]

/--
Lower bound on the time decrement of the rectangle probability: for `t, s > 0`,
`F_{uv}(t) - F_{uv}(t+s) ≥ min(s,1) · k_{t+1}/(2π) · exp(-(u²+v²)/(1-e^{-2t}))`, where
`F_{uv} = rectProbExpNeg u v`. For `s ≤ 1` this integrates a pointwise bound on Plackett's
integrand; for `s ≥ 1` it reduces to `s = 1` by monotonicity in `t`.
-/
lemma rectProbExpNeg_sub_ge_min_mul_k_t_exp
    (u v t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    rectProbExpNeg (u := u) (v := v) t - rectProbExpNeg (u := u) (v := v) (t + s) ≥
      min s 1 * (k_t (t + 1) / (2 * Real.pi)) *
        Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) := by
  by_cases hs1 : s ≤ 1
  · have := rectProbExpNeg_sub_ge_of_le_one (u := u) (v := v) (t := t) (s := s) ht hs hs1
    simpa [min_eq_left hs1, mul_assoc, mul_left_comm, mul_comm] using this
  · have hs1' : (1 : ℝ) ≤ s := le_of_not_ge hs1
    -- reduce to `s = 1`
    have hred :=
      rectProbExpNeg_sub_ge_sub_one_of_one_le (u := u) (v := v) (t := t) (s := s) ht hs1'
    have hone :=
      rectProbExpNeg_sub_ge_of_le_one (u := u) (v := v) (t := t) (s := (1 : ℝ)) ht (by norm_num) (by norm_num)
    have : rectProbExpNeg (u := u) (v := v) t - rectProbExpNeg (u := u) (v := v) (t + s) ≥
        1 * (k_t (t + 1) / (2 * Real.pi)) *
          Real.exp (-(u ^ 2 + v ^ 2) / (1 - Real.exp (-2 * t))) := by
      exact le_trans hone hred
    simpa [min_eq_right hs1', mul_assoc, mul_left_comm, mul_comm] using this

end NormNoiseSensPaper

end

end Gaussian.RobustBorell
