import Slice.BlockBump.AvgMinTail
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas

namespace Invariance.FKMW

open Real NNReal

/-!
# The cutoff bump `φ`

For `0 < σ`, the last step of the proof of the invariance theorem of Filmus, Kindler, Mossel and
Wimmer uses a cutoff `φ` supported on `[-σ, σ]`, given by `φ(t) = 1 - |t|/σ` for `|t| ≤ σ` and
`0` outside. This file defines that function and proves its basic facts: range, support, and
Lipschitz constant.
-/

namespace CutoffBump

/-- Triangular bump supported on `[-σ, σ]` when `0 < σ`: `max 0 (1 - |t|/σ)` for `σ ≠ 0`, and
`0` when `σ = 0` (so we do not rely on `div_zero`). The support assertion requires `0 < σ`. -/
noncomputable def triBump (σ : ℝ) : ℝ → ℝ :=
  fun t => if σ = 0 then 0 else max 0 (1 - |t| / σ)

lemma triBump_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    triBump σ t = max 0 (1 - |t| / σ) := by
  simp [triBump, hσ]

lemma triBump_of_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    triBump σ t = max 0 (1 - |t| / σ) :=
  triBump_of_ne_zero (σ := σ) (hσ := ne_of_gt hσ) t

lemma triBump_nonneg (σ : ℝ) (t : ℝ) : 0 ≤ triBump σ t := by
  by_cases hσ : σ = 0
  · simp [triBump, hσ]
  · simp [triBump, hσ]

lemma triBump_le_one_of_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : triBump σ t ≤ 1 := by
  -- `max 0 (1 - |t|/σ) ≤ 1` since `1 - |t|/σ ≤ 1`.
  have hsub : (1 : ℝ) - |t| / σ ≤ 1 := by
    have : 0 ≤ |t| / σ := by
      exact div_nonneg (abs_nonneg _) (le_of_lt hσ)
    exact sub_le_self _ this
  -- Push the bound through `max`.
  have hmax : max 0 ((1 : ℝ) - |t| / σ) ≤ 1 := by
    refine max_le ?_ hsub
    norm_num
  simpa [triBump_of_pos hσ t] using hmax

lemma triBump_abs_le_one_of_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : |triBump σ t| ≤ 1 := by
  have h0 : 0 ≤ triBump σ t := triBump_nonneg σ t
  have h1 : triBump σ t ≤ 1 := triBump_le_one_of_pos (σ := σ) hσ t
  simpa [abs_of_nonneg h0] using h1

lemma triBump_eq_zero_of_abs_gt {σ t : ℝ} (hσ : 0 < σ) (ht : σ < |t|) :
    triBump σ t = 0 := by
  -- On `σ < |t|`, we have `1 - |t|/σ < 0`, hence `max 0 (...) = 0`.
  have hlt : (1 : ℝ) - |t| / σ < 0 := by
    have hdiv : 1 < |t| / σ := by
      -- divide `σ < |t|` by `σ > 0`
      have := div_lt_div_of_pos_right ht hσ
      simpa [div_self (ne_of_gt hσ)] using this
    exact sub_lt_zero.mpr hdiv
  have hle : (1 : ℝ) - |t| / σ ≤ 0 := le_of_lt hlt
  simp [triBump_of_pos hσ t, max_eq_left hle]

private lemma lipschitzWith_abs : LipschitzWith 1 (fun r : ℝ => |r|) := by
  refine LipschitzWith.mk_one (fun r s => ?_)
  -- `dist |r| |s| = | |r| - |s| | ≤ |r - s| = dist r s`.
  simpa [Real.dist_eq] using (abs_abs_sub_abs_le_abs_sub r s)

private lemma lipschitzWith_div_const (σ : ℝ) :
    LipschitzWith ‖((1 / σ : ℝ))‖₊ fun r : ℝ => r / σ := by
  classical
  refine LipschitzWith.of_dist_le_mul (K := ‖((1 / σ : ℝ))‖₊) (f := fun r : ℝ => r / σ) (fun r s => ?_)
  have hEq : dist (r / σ) (s / σ) = (‖(1 / σ : ℝ)‖₊ : ℝ) * dist r s := by
    calc
      dist (r / σ) (s / σ)
          = |r * σ⁻¹ - s * σ⁻¹| := by simp [Real.dist_eq, div_eq_mul_inv]
      _ = |r - s| * |σ|⁻¹ := by
          have hlin : r * σ⁻¹ - s * σ⁻¹ = (r - s) * σ⁻¹ := by
            simpa using (sub_mul r s (σ⁻¹)).symm
          simp [hlin, abs_mul, abs_inv]
      _ = (‖(1 / σ : ℝ)‖₊ : ℝ) * dist r s := by
          simp [Real.dist_eq, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  exact le_of_eq hEq

lemma lipschitzWith_triBump (σ : ℝ) : LipschitzWith ‖((1 / σ : ℝ))‖₊ (triBump σ) := by
  classical
  by_cases hσ : σ = 0
  · -- constant 0 is 0-Lipschitz; `‖1/0‖ = 0`, so the declared constant matches.
    simp [triBump, hσ]
  · -- `abs` is 1-Lipschitz, then divide by `σ`, then `1 -`, then `max 0`.
    have h_div_abs :
        LipschitzWith ‖((1 / σ : ℝ))‖₊ (fun t : ℝ => |t| / σ) := by
      -- compose `(r ↦ r/σ)` with `abs`
      simpa [Function.comp_def, one_mul] using (lipschitzWith_div_const σ).comp lipschitzWith_abs
    have h_one_sub : LipschitzWith 1 (fun r : ℝ => (1 : ℝ) - r) := by
      refine LipschitzWith.mk_one (fun r s => ?_)
      simp [Real.dist_eq, sub_eq_add_neg, add_comm]
    have h_aff :
        LipschitzWith ‖((1 / σ : ℝ))‖₊ (fun t : ℝ => (1 : ℝ) - |t| / σ) := by
      simpa [Function.comp_def, one_mul] using h_one_sub.comp h_div_abs
    -- apply max with constant 0.
    have htri : triBump σ = fun t : ℝ => max 0 ((1 : ℝ) - |t| / σ) := by
      funext t
      simp [triBump, hσ]
    simpa [htri] using h_aff.const_max 0

end CutoffBump

end Invariance.FKMW
