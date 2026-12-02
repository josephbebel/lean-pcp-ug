import Invariance.FKMW.SmoothError.BudgetCore
import Invariance.FKMW.ParameterChoice.TriBumpData
open Finset

/-!
# Facts about the smooth-error second-moment budget

The bounds in the cutoffPow4 regime (mollification indices `kFromSigma σ` and
`kFromSigmaPow4 σ`) repeatedly compare `SmoothErrorBudget.value` with the second-moment tail term
of `TriBumpChooseMData`. This file proves that identification, together with nonnegativity of
the second moments and the consequences of `value = 0`, so that later proofs need not unfold the
centered Gaussian and cube expressions.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

namespace SmoothErrorBudget
open Boolean

/-- The sum `E_G[(H f̃)²] + E_{μ_p}[(H f̃)²]` of the Gaussian and cube second moments. -/
noncomputable def secondMoment {n r : ℕ} (budget : SmoothErrorBudget n r) : ℝ :=
  budget.gaussianSecondMoment + budget.cubeSecondMoment

lemma value_eq_C_sq_mul_secondMoment {n r : ℕ} (budget : SmoothErrorBudget n r) :
    budget.value = budget.C ^ (2 : ℕ) * budget.secondMoment := by
  rfl

lemma value_eq_nnreal_secondMoment {n r : ℕ} (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C) :
    budget.value =
      (((⟨budget.C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ (2 : ℕ)) *
        budget.secondMoment := by
  simp [value_eq_C_sq_mul_secondMoment]

lemma gaussianSecondMoment_nonneg {n r : ℕ} (budget : SmoothErrorBudget n r) :
    0 ≤ budget.gaussianSecondMoment := by
  simp [gaussianSecondMoment, Gaussian.gaussianMean]
  exact MeasureTheory.integral_nonneg (fun _z => sq_nonneg _)

lemma cubeSecondMoment_nonneg {n r : ℕ} (budget : SmoothErrorBudget n r)
    (hp_pos : 0 < budget.p) (hp_lt_one : budget.p < 1) :
    0 ≤ budget.cubeSecondMoment := by
  unfold cubeSecondMoment cubeMeanP
  refine Finset.sum_nonneg ?_
  intro x _hx
  exact mul_nonneg (sq_nonneg _) (cubeWeight_nonneg n budget.p hp_pos hp_lt_one x)

lemma secondMoment_nonneg {n r : ℕ} (budget : SmoothErrorBudget n r)
    (hp_pos : 0 < budget.p) (hp_lt_one : budget.p < 1) :
    0 ≤ budget.secondMoment :=
  add_nonneg budget.gaussianSecondMoment_nonneg
    (budget.cubeSecondMoment_nonneg hp_pos hp_lt_one)

lemma value_nonneg {n r : ℕ} (budget : SmoothErrorBudget n r)
    (hp_pos : 0 < budget.p) (hp_lt_one : budget.p < 1) :
    0 ≤ budget.value := by
  exact mul_nonneg (sq_nonneg budget.C)
    (budget.secondMoment_nonneg hp_pos hp_lt_one)

lemma secondMoment_eq_zero_of_value_eq_zero {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C)
    (hvalue : budget.value = 0) :
    budget.secondMoment = 0 := by
  have hC2_ne : budget.C ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (ne_of_gt hC_pos)
  have hmul : budget.C ^ (2 : ℕ) * budget.secondMoment = 0 := by
    simpa [value_eq_C_sq_mul_secondMoment] using hvalue
  exact (mul_eq_zero.mp hmul).resolve_left hC2_ne

lemma cubeSecondMoment_eq_zero_of_secondMoment_eq_zero {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hp_pos : 0 < budget.p) (hp_lt_one : budget.p < 1)
    (hsecond : budget.secondMoment = 0) :
    budget.cubeSecondMoment = 0 := by
  have hg := budget.gaussianSecondMoment_nonneg
  have hc := budget.cubeSecondMoment_nonneg hp_pos hp_lt_one
  have hsum : budget.gaussianSecondMoment + budget.cubeSecondMoment = 0 := by
    simpa [secondMoment] using hsecond
  linarith

lemma cubeSecondMoment_eq_zero_of_value_eq_zero {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C)
    (hp_pos : 0 < budget.p) (hp_lt_one : budget.p < 1)
    (hvalue : budget.value = 0) :
    budget.cubeSecondMoment = 0 :=
  budget.cubeSecondMoment_eq_zero_of_secondMoment_eq_zero hp_pos hp_lt_one
    (budget.secondMoment_eq_zero_of_value_eq_zero hC_pos hvalue)

/-- The `TriBumpChooseMData` in the cutoffPow4 regime for the centered function `f - avg f`, with
bias `p` and Lipschitz constant `C` taken from the budget. -/
noncomputable def chooseMDataCutoffPow4 {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C)
    (d : ℕ) (tauSlice sigma : ℝ) :
    TriBumpChooseMData n r :=
  triBumpChooseMDataCutoffPow4 budget.p budget.centered d tauSlice sigma
    ⟨budget.C, le_of_lt hC_pos⟩

lemma chooseMDataCutoffPow4_offset_eq {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C)
    (d : ℕ) (tauSlice sigma : ℝ) :
    (budget.chooseMDataCutoffPow4 hC_pos d tauSlice sigma).offset =
      2 * (budget.C * (LipschitzSmoothApprox1D.mollifierBump (kFromSigma sigma)).rOut) := by
  dsimp [chooseMDataCutoffPow4, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
    TriBumpChooseMData.offset]
  rfl

lemma chooseMDataCutoffPow4_smoothBudget_eq {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C)
    (d : ℕ) (tauSlice sigma : ℝ) :
    (budget.chooseMDataCutoffPow4 hC_pos d tauSlice sigma).smoothBudget =
      enSmoothCutoffPow4At n budget.p d
        (τcubeCCC2016 n budget.p d tauSlice) sigma := by
  simp [chooseMDataCutoffPow4, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
    TriBumpChooseMData.smoothBudget, TriBumpChooseMData.smoothBudgetAt,
    TriBumpChooseMData.tauCube, enSmoothCutoffPow4At]

lemma chooseMDataCutoffPow4_tailBudget_eq_value {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C)
    (d : ℕ) (tauSlice sigma : ℝ) :
    (budget.chooseMDataCutoffPow4 hC_pos d tauSlice sigma).tailBudget =
      budget.value := by
  dsimp [chooseMDataCutoffPow4, triBumpChooseMDataCutoffPow4, triBumpChooseMData,
    TriBumpChooseMData.tailBudget, TriBumpChooseMData.secondMoment,
    TriBumpChooseMData.secondMomentGaussian, TriBumpChooseMData.secondMomentCube,
    value_eq_C_sq_mul_secondMoment, secondMoment]
  rfl

lemma chooseMDataCutoffPow4_enBoundOptimizedOrUnit_eq {n r : ℕ}
    (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C)
    (d : ℕ) (tauSlice sigma : ℝ) :
    (budget.chooseMDataCutoffPow4 hC_pos d tauSlice sigma).enBoundOptimizedOrUnit =
      EnBound_prod_triBump_chooseM_cutoffPow4 n r budget.p budget.centered d tauSlice sigma
        ⟨budget.C, le_of_lt hC_pos⟩ := by
  rfl

end SmoothErrorBudget

end

end

end

end Invariance.FKMW
