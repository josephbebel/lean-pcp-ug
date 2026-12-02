import Invariance.FKMW.ExplicitDenominator.ChooseMCutoffPow4
import Invariance.FKMW.SmoothError.SecondMomentBounds
import Invariance.FKMW.SmoothError.BudgetFacts
open Finset

/-!
# The truncation error `EnBound_prod_triBump_chooseM_cutoffPow4` from second moments

The slice-versus-Gaussian bound at `σ = sigmaPaper`
(`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_cutoffPow4`)
contains the term `En / (σ/32)`, where `En = EnBound_prod_triBump_chooseM_cutoffPow4 …` is the
error after optimizing the truncation height. This file bounds `En` by
`enChooseMSecondMomentBoundAt C kPsi a b = 2·C·rOut(kPsi) + (a if b = 0, else 6·C·√a)`, where
`a = enSmoothCutoffPow4At …` is the smooth-error term and
`b = C² (E_G[(H f̃)²] + E_{μ_p}[(H f̃)²])` is `SmoothErrorBudget.value` for the centered function
`f̃ = f - E f` (`SmoothErrorBudget` records `p`, `C` and `f`).

Under the variance hypothesis `Var f ≤ 1` on the slice, `p ≤ 1/2` and `n ≥ d²/(p(1-p))`, the
Gaussian and cube second moments are at most `4` and `5`, so `b ≤ 9C²` and `2√(ab) ≤ 6C√a`.
The term `a` is bounded in `Invariance.FKMW.SmoothError.BoundCutoffPow4`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Under `Var f ≤ 1`, `p ≤ 1/2` and `n ≥ d²/(p(1-p))`, the Gaussian and cube second moments of
the harmonic extension of `f - E f` sum to at most `9`. -/
lemma centered_secondMoment_sum_le_nine_cutoffPow4
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1 / 2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (C : ℝ) :
    let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
    budget.secondMoment ≤ (9 : ℝ) := by
  intro budget
  have hE2g_le : budget.gaussianSecondMoment ≤ (4 : ℝ) := by
    simpa [budget, smoothErrorBudget, SmoothErrorBudget.gaussianSecondMoment,
      SmoothErrorBudget.centered_def] using
      (gaussianMean_scaled_harmonicExtension_sub_avg_sq_le_four
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (hn_large := hn_large) (hVar := hVar))
  have hE2c_le : budget.cubeSecondMoment ≤ (5 : ℝ) := by
    simpa [budget, smoothErrorBudget, SmoothErrorBudget.cubeSecondMoment,
      SmoothErrorBudget.centered_def] using
      (cubeMeanP_harmonicExtensionBool_sub_avg_sq_le_five
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar))
  change budget.gaussianSecondMoment + budget.cubeSecondMoment ≤ (9 : ℝ)
  linarith

/-- Under the hypotheses of `centered_secondMoment_sum_le_nine_cutoffPow4` and `C > 0`,
`√(SmoothErrorBudget.value) ≤ 3C`. -/
lemma sqrt_centered_secondMomentBudget_le_three_mul_C_cutoffPow4
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1 / 2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (C : ℝ) (hC_pos : 0 < C) :
    let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
    Real.sqrt budget.value ≤ (3 : ℝ) * C := by
  intro budget
  have hsum_le : budget.secondMoment ≤ (9 : ℝ) := by
    simpa [budget] using
      (centered_secondMoment_sum_le_nine_cutoffPow4
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar) (C := C))
  have hb_le : budget.value ≤ (C : ℝ) ^ 2 * (9 : ℝ) := by
    have hC2_nonneg : 0 ≤ C ^ (2 : ℕ) := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hsum_le hC2_nonneg
    simpa [budget, smoothErrorBudget, SmoothErrorBudget.value, pow_two, mul_assoc,
      mul_left_comm, mul_comm, SmoothErrorBudget.secondMoment] using this
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
  have hsq_le : Real.sqrt budget.value ≤ Real.sqrt ((C : ℝ) ^ 2 * 9) := by
    exact Real.sqrt_le_sqrt hb_le
  have hsimp : Real.sqrt ((C : ℝ) ^ 2 * 9) = (3 : ℝ) * C := by
    have hC2' : 0 ≤ (C : ℝ) ^ 2 := sq_nonneg _
    calc
      Real.sqrt ((C : ℝ) ^ 2 * 9) = Real.sqrt ((C : ℝ) ^ 2) * Real.sqrt 9 := by
        exact Real.sqrt_mul hC2' (9 : ℝ)
      _ = |C| * 3 := by
        have : (Real.sqrt 9 : ℝ) = 3 := by norm_num
        simp [Real.sqrt_sq_eq_abs, this]
      _ = (3 : ℝ) * C := by
        simp [abs_of_nonneg hC_nonneg, mul_comm]
  exact le_trans hsq_le (by simp [hsimp])

/-- The smooth-error term `EnSmooth_prod_triBump_mollify` at mollifier indices `kFromSigma σ`
and `kFromSigmaPow4 σ` is nonnegative for `0 < p < 1` and `σ > 0`. -/
lemma EnSmooth_prod_triBump_mollify_nonneg_cutoffPow4
    {n d : ℕ} {p τ σ : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (hσ_pos : 0 < σ) :
    0 ≤ EnSmooth_prod_triBump_mollify n p d τ σ 1 (kFromSigma σ) (kFromSigmaPow4 σ) := by
  have hσ_inv_pos : 0 < (1 / σ : ℝ) := by positivity
  have hrOut_pos : 0 < (LipschitzSmoothApprox1D.mollifierBump (kFromSigmaPow4 σ)).rOut := by
    simpa [LipschitzSmoothApprox1D.mollifierBump_rOut] using
      (LipschitzSmoothApprox1D.mollifierRadius_pos (kFromSigmaPow4 σ))
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hT_nonneg : 0 ≤ (d : ℝ) / (p * (1 - p)) * (10 : ℝ) := by
    have hdiv_nonneg : 0 ≤ (d : ℝ) / (p * (1 - p)) :=
      div_nonneg hd_nonneg (le_of_lt hp1p_pos)
    norm_num at *
    positivity
  have ha_pos :
      0 < EnSmooth_prod_triBump_mollify n p d τ σ 1 (kFromSigma σ) (kFromSigmaPow4 σ) := by
    simp (config := {zeta := true}) [EnSmooth_prod_triBump_mollify]
    refine add_pos_of_nonneg_of_pos ?_ ?_
    · positivity [hT_nonneg]
    · positivity [hσ_inv_pos, hrOut_pos]
  exact le_of_lt ha_pos

/-- `2√(a·b) ≤ 6C√a`, where `a = enSmoothCutoffPow4At …` and `b = SmoothErrorBudget.value`, under
the hypotheses of `sqrt_centered_secondMomentBudget_le_three_mul_C_cutoffPow4` and `σ > 0`. -/
lemma two_mul_sqrt_EnSmooth_budget_le_six_mul_C_sqrt_cutoffPow4
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1 / 2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τslice σ C : ℝ) (hσ_pos : 0 < σ) (hC_pos : 0 < C) :
    let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
    let a : ℝ := enSmoothCutoffPow4At n p d (τcubeCCC2016 n p d τslice) σ
    2 * Real.sqrt (a * budget.value) ≤ (6 : ℝ) * C * Real.sqrt a := by
  intro budget a
  have ha_nonneg : 0 ≤ a := by
    simpa [a, enSmoothCutoffPow4At] using
      (EnSmooth_prod_triBump_mollify_nonneg_cutoffPow4
        (n := n) (d := d) (p := p) (τ := τcubeCCC2016 n p d τslice) (σ := σ)
        hp_pos hp_lt_one hσ_pos)
  have hb_le' : Real.sqrt budget.value ≤ (3 : ℝ) * C := by
    simpa [budget] using
      (sqrt_centered_secondMomentBudget_le_three_mul_C_cutoffPow4
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar) (C := C) (hC_pos := hC_pos))
  calc
    2 * Real.sqrt (a * budget.value)
        = 2 * (Real.sqrt a * Real.sqrt budget.value) := by
            have h := Real.sqrt_mul ha_nonneg budget.value
            simpa [mul_assoc, mul_left_comm, mul_comm] using congrArg (fun t => (2 : ℝ) * t) h
    _ ≤ 2 * (Real.sqrt a * ((3 : ℝ) * C)) := by
      gcongr
    _ = (6 : ℝ) * C * Real.sqrt a := by ring

/-- Under `Var f ≤ 1`, `0 < p ≤ 1/2` with `p = r/n`, `n ≥ d²/(p(1-p))`, `σ > 0` and `C > 0`, the
optimized truncation error `EnBound_prod_triBump_chooseM_cutoffPow4` is at most
`enChooseMSecondMomentBoundAt C (kFromSigma σ) a b`, with `a = enSmoothCutoffPow4At …` and
`b = SmoothErrorBudget.value`. -/
lemma EnBound_prod_triBump_chooseM_cutoffPow4_le_of_secondMoment_bounds
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice σ : ℝ)
    (hσ_pos : 0 < σ)
    (C : ℝ) (hC_pos : 0 < C) :
    let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
    let kPsi : ℕ := kFromSigma σ
    let a : ℝ := enSmoothCutoffPow4At n p d (τcubeCCC2016 n p d τslice) σ
    EnBound_prod_triBump_chooseM_cutoffPow4 n r p budget.centered d τslice σ
      ⟨C, le_of_lt hC_pos⟩
      ≤ enChooseMSecondMomentBoundAt C kPsi a budget.value := by
  intro budget kPsi a
  classical
  have hbudgetC_pos : 0 < budget.C := by
    simpa [budget, smoothErrorBudget] using hC_pos
  let data : TriBumpChooseMData n r :=
    budget.chooseMDataCutoffPow4 hbudgetC_pos d τslice σ
  have hoffset_eq :
      data.offset =
        2 * (C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut) := by
    simpa [data, budget, smoothErrorBudget, kPsi] using
      (budget.chooseMDataCutoffPow4_offset_eq hbudgetC_pos d τslice σ)
  have ha_eq : data.smoothBudget = a := by
    simpa [data, budget, smoothErrorBudget, a] using
      (budget.chooseMDataCutoffPow4_smoothBudget_eq hbudgetC_pos d τslice σ)
  have hb_eq : data.tailBudget = budget.value := by
    simpa [data] using
      (budget.chooseMDataCutoffPow4_tailBudget_eq_value hbudgetC_pos d τslice σ)
  have hsqrt_ab_le :
      2 * Real.sqrt (a * budget.value) ≤ (6 : ℝ) * C * Real.sqrt a := by
    simpa [budget, a] using
      (two_mul_sqrt_EnSmooth_budget_le_six_mul_C_sqrt_cutoffPow4
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar)
        (τslice := τslice) (σ := σ) (C := C) (hσ_pos := hσ_pos) (hC_pos := hC_pos))
  change data.enBoundOptimizedOrUnit ≤ enChooseMSecondMomentBoundAt C kPsi a budget.value
  dsimp [TriBumpChooseMData.enBoundOptimizedOrUnit, enChooseMSecondMomentBoundAt]
  rw [hoffset_eq, ha_eq, hb_eq]
  by_cases hb0 : budget.value = 0
  · simp [hb0]
  · simp [hb0]
    exact hsqrt_ab_le

end

end

end

end Invariance.FKMW
