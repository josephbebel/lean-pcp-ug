import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic
import Gaussian.Isoperimetry.PolynomialNorms
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
open Finset

/-!
# Elementary lemmas for Bobkov's functional inequality

Arithmetic, norm, filter and measure lemmas used in the proof of Bobkov's functional inequality:
positivity of the Ornstein–Uhlenbeck noise coefficient `σ(t) = sqrt (1 - exp (-2t))`, the bound
`‖ρ x + σ z‖ ≤ ‖x‖ + ‖z‖` for `|ρ|, |σ| ≤ 1`, measure and filter facts, and smoothness and
finite-sum bounds.
-/

noncomputable section

namespace Gaussian.BobkovHelpers
open ForMathlib

open scoped BigOperators Topology ENNReal
open _root_.MeasureTheory Real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] lemma abs_sqrt (x : ℝ) : |Real.sqrt x| = Real.sqrt x := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]

@[simp] lemma abs_exp (x : ℝ) : |Real.exp x| = Real.exp x := by
  simp

/-! ## Exponential and `σ` positivity -/

/-- `exp (-2t) < 1` for positive `t`. -/
lemma exp_neg_two_t_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-2 * t) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

/-- `1 - exp (-2t) > 0` for positive `t`. -/
lemma one_sub_exp_neg_two_t_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) := by
  have h := exp_neg_two_t_lt_one ht
  linarith

/-- `sqrt (1 - exp (-2t)) > 0` for positive `t`. -/
lemma sigma_sqrt_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sqrt (1 - Real.exp (-2 * t)) := by
  apply Real.sqrt_pos.mpr
  exact one_sub_exp_neg_two_t_pos ht

/-- `|σ(t)| ≤ 1` for `σ(t) = sqrt (1 - exp (-2t))` and every real `t`. -/
lemma abs_sqrt_one_sub_exp_neg_two_le_one (t : ℝ) :
    |Real.sqrt (1 - Real.exp (-2 * t))| ≤ 1 := by
  exact abs_sqrt_one_sub_exp_neg_two_le_one_real t

lemma exp_neg_two_mul_le_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-2 * t) ≤ 1 := by
  have : (-2 * t) ≤ 0 := by nlinarith
  exact Real.exp_le_one_iff.mpr this

lemma abs_exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : |Real.exp (-t)| ≤ 1 := by
  have h : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  simpa [abs_exp] using h

lemma one_sub_pos_of_lt_one {ε : ℝ} (hε : ε < 1) : 0 < 1 - ε :=
  sub_pos.2 hε

lemma one_sub_lt_one_of_pos {ε : ℝ} (hε : 0 < ε) : 1 - ε < 1 :=
  sub_lt_self 1 hε

lemma one_sub_pos_and_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < 1 - ε ∧ 1 - ε < 1 :=
  ⟨one_sub_pos_of_lt_one hε1, one_sub_lt_one_of_pos hε0⟩

/-! ## Ornstein–Uhlenbeck transform and coordinate norm bounds -/

/-- `‖ρ x + σ z‖ ≤ ‖x‖ + ‖z‖` (sup norm on `Fin n → ℝ`) when `|ρ|, |σ| ≤ 1`. -/
lemma ou_transform_norm_bound {ρ σ : ℝ} (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1)
    (x z : Fin n → ℝ) :
    ‖fun j => ρ * x j + σ * z j‖ ≤ ‖x‖ + ‖z‖ := by
  have h1 : ‖fun j => ρ * x j‖ ≤ |ρ| * ‖x‖ := by
    change ‖ρ • x‖ ≤ |ρ| * ‖x‖
    exact norm_smul_le ρ x
  have h2 : ‖fun j => σ * z j‖ ≤ |σ| * ‖z‖ := by
    change ‖σ • z‖ ≤ |σ| * ‖z‖
    exact norm_smul_le σ z
  calc ‖fun j => ρ * x j + σ * z j‖
      ≤ ‖fun j => ρ * x j‖ + ‖fun j => σ * z j‖ := norm_add_le _ _
    _ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := add_le_add h1 h2
    _ ≤ 1 * ‖x‖ + 1 * ‖z‖ := by gcongr
    _ = ‖x‖ + ‖z‖ := by ring

/-- `|v j| ≤ ‖v‖` for pi types. -/
lemma abs_coord_le_norm (v : Fin n → ℝ) (j : Fin n) : |v j| ≤ ‖v‖ :=
  norm_le_pi_norm v j

/-- `c * |v j| ≤ c * ‖v‖` for nonnegative `c`. -/
lemma mul_abs_coord_le_mul_norm (v : Fin n → ℝ) (j : Fin n) (c : ℝ) (hc : 0 ≤ c) :
    c * |v j| ≤ c * ‖v‖ := by
  gcongr
  exact abs_coord_le_norm v j

/-! ## Integral and measure lemmas -/

/-- If `x ∈ [0,1]`, then `‖x‖ ≤ 1` as a real norm. -/
lemma norm_le_one_of_mem_Icc_zero_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖x‖ ≤ 1 := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1

lemma integral_le_one_of_ae_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf0 : 0 ≤ᶠ[ae μ] f)
    (hf1 : f ≤ᶠ[ae μ] fun _ => (1 : ℝ)) :
    (∫ x, f x ∂μ) ≤ 1 := by
  have hle :
      (∫ x, f x ∂μ) ≤ ∫ _x, (1 : ℝ) ∂μ :=
    MeasureTheory.integral_mono_of_nonneg hf0 (integrable_const (1 : ℝ)) hf1
  simpa using hle

lemma integral_mem_Icc_zero_one_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf0 : 0 ≤ᶠ[ae μ] f)
    (hf1 : f ≤ᶠ[ae μ] fun _ => (1 : ℝ)) :
    (∫ x, f x ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨MeasureTheory.integral_nonneg_of_ae hf0, integral_le_one_of_ae_le_one hf0 hf1⟩

/-- `measureReal` is monotonic with respect to subset inclusion. -/
lemma measureReal_mono_of_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hsub : A ⊆ B) (hB : μ B ≠ ⊤) :
    μ.real A ≤ μ.real B := by
  exact MeasureTheory.measureReal_mono hsub hB

/-- `sqrt (1 + ε²) > 0` for any `ε`. -/
lemma sqrt_one_add_sq_pos (ε : ℝ) : 0 < Real.sqrt (1 + ε ^ 2) := by
  apply Real.sqrt_pos.mpr
  have h : 0 ≤ ε ^ 2 := sq_nonneg ε
  linarith

/-- `sqrt (1 + ε²) ≠ 0` for any `ε`. -/
lemma sqrt_one_add_sq_ne_zero (ε : ℝ) : Real.sqrt (1 + ε ^ 2) ≠ 0 := by
  have h := sqrt_one_add_sq_pos ε
  linarith

/-- `0 < ε` eventually as `ε → 0⁺`, i.e. in `nhdsWithin 0 (Set.Ioi 0)`. -/
lemma eventually_pos_nhdsWithin_Ioi :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε :=
  eventually_mem_nhdsWithin

/-- Trichotomy: `a ∈ [0,1]` means `a = 0`, `a ∈ (0,1)`, or `a = 1`. -/
lemma Icc_trichotomy {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    a = 0 ∨ (0 < a ∧ a < 1) ∨ a = 1 := by
  by_cases ha0 : a = 0
  · left
    exact ha0
  · by_cases ha1 : a = 1
    · right
      right
      exact ha1
    · right
      left
      exact ⟨lt_of_le_of_ne h0 (Ne.symm ha0), lt_of_le_of_ne h1 ha1⟩

/-- `A ⊆ thickening s A` for `s > 0`, as a real-measure bound. -/
lemma self_subset_thickening_measure {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    {μ : Measure α} {A : Set α} {s : ℝ} (hs : 0 < s) (hfin : μ (Metric.thickening s A) ≠ ⊤) :
    μ.real A ≤ μ.real (Metric.thickening s A) := by
  apply measureReal_mono_of_subset
  · exact Metric.self_subset_thickening hs A
  · exact hfin

/-- When `f` tends to `c`, the liminf of `(f : EReal)` equals `c`. -/
lemma tendsto_liminf_eq {α : Type*} {f : α → ℝ} {l : Filter α} [l.NeBot] {c : ℝ}
    (h : Filter.Tendsto f l (nhds c)) :
    Filter.liminf (fun x => (f x : EReal)) l = c := by
  have h' : Filter.Tendsto (fun x => (f x : EReal)) l (nhds (c : EReal)) :=
    (continuous_coe_real_ereal.tendsto c).comp h
  exact h'.liminf_eq

/-! ## Smoothness and finite-sum bounds -/

/-- Extract `ContDiff ℝ 2` from `ContDiff ℝ 5`. -/
lemma contDiff_2_of_5 {f : E → ℝ} (hf : ContDiff ℝ 5 f) : ContDiff ℝ 2 f :=
  hf.of_le (by norm_num)

/-- Extract `ContDiff ℝ 3` from `ContDiff ℝ 5`. -/
lemma contDiff_3_of_5 {f : E → ℝ} (hf : ContDiff ℝ 5 f) : ContDiff ℝ 3 f :=
  hf.of_le (by norm_num)

/-- Extract `ContDiff ℝ 4` from `ContDiff ℝ 5`. -/
lemma contDiff_4_of_5 {f : E → ℝ} (hf : ContDiff ℝ 5 f) : ContDiff ℝ 4 f :=
  hf.of_le (by norm_num)

/-- If `|f a| ≤ M` for every `a`, then `∑ a, (f a)² ≤ card α * M²`. -/
lemma sum_sq_le_card_mul_sq {α : Type*} [Fintype α] {f : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ a, |f a| ≤ M) :
    ∑ a : α, (f a) ^ 2 ≤ (Fintype.card α : ℝ) * M ^ 2 := by
  have hterm : ∀ a : α, (f a) ^ 2 ≤ M ^ 2 := by
    intro a
    have ha := hf a
    have ha' : |f a| ^ 2 ≤ M ^ 2 := by
      simpa [pow_two] using (mul_le_mul ha ha (abs_nonneg _) hM)
    simpa [pow_two, sq_abs] using ha'
  calc ∑ a : α, (f a) ^ 2
      ≤ ∑ _ : α, M ^ 2 := Finset.sum_le_sum (fun a _ => hterm a)
    _ = (Fintype.card α : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- `sqrt (n * M²) = sqrt n * M` for nonnegative `M`. -/
lemma sqrt_mul_sq_eq_sqrt_mul {n : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    Real.sqrt ((n : ℝ) * M ^ 2) = Real.sqrt n * M := by
  have hM' : Real.sqrt (M ^ 2) = M := by
    simpa [abs_of_nonneg hM] using (Real.sqrt_sq_eq_abs M)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  calc Real.sqrt ((n : ℝ) * M ^ 2)
      = Real.sqrt (n : ℝ) * Real.sqrt (M ^ 2) := by simp [Real.sqrt_mul hn]
    _ = Real.sqrt n * M := by simp [hM']

/-- `|x| ≤ 1` implies `x² ≤ 1`. -/
lemma sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  exact sq_le_one_of_abs_le_one_real hx

/-- `0 < s` eventually in `nhds t`, for positive `t`. -/
lemma nhds_pos_of_pos {t : ℝ} (ht : 0 < t) : ∀ᶠ s in nhds t, 0 < s := by
  exact Ioi_mem_nhds ht

/-- `a² ≤ b²` when `0 ≤ a ≤ b`. -/
lemma sq_le_sq_of_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  exact sq_le_sq_of_nonneg_of_le_real ha hb hab

/-- `infDist x A / ε` is nonnegative for positive `ε`. -/
lemma infDist_div_nonneg {X : Type*} [PseudoMetricSpace X] {A : Set X} {x : X} {ε : ℝ}
    (hε : 0 < ε) : 0 ≤ Metric.infDist x A / ε :=
  div_nonneg Metric.infDist_nonneg (le_of_lt hε)

/-- `1 ≤ infDist x A / ε` when `ε ≤ infDist x A`. -/
lemma one_le_infDist_div {X : Type*} [PseudoMetricSpace X] {A : Set X} {x : X} {ε : ℝ}
    (hε : 0 < ε) (hx : ε ≤ Metric.infDist x A) : 1 ≤ Metric.infDist x A / ε := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have : (ε / ε : ℝ) ≤ Metric.infDist x A / ε :=
    div_le_div_of_nonneg_right hx (le_of_lt hε)
  simpa [hεne] using this

/-- `exp (-t) ≤ 1` for nonnegative `t`. -/
lemma exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- `0 ≤ exp (-t)`. -/
lemma exp_neg_nonneg (t : ℝ) : 0 ≤ Real.exp (-t) :=
  le_of_lt (Real.exp_pos _)

/-- `(n : ℝ) ≥ 0` for natural `n`. -/
lemma natCast_nonneg_real (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n

lemma natCast_pos_real (n : ℕ) (hn : 0 < n) : (0 : ℝ) < n :=
  Nat.cast_pos.mpr hn

/-- `Tendsto f l (nhds c)` implies `Tendsto (f²) l (nhds c²)`. -/
lemma tendsto_sq_of_tendsto {α : Type*} {f : α → ℝ} {l : Filter α} {c : ℝ}
    (h : Filter.Tendsto f l (nhds c)) :
    Filter.Tendsto (fun x => (f x) ^ 2) l (nhds (c ^ 2)) := by
  simpa [pow_two] using h.mul h

end Gaussian.BobkovHelpers
