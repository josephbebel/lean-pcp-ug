import Gaussian.Bivariate.Basic
import Gaussian.NoiseStability.BorellDefs
import Gaussian.Calculus.Arithmetic
open Finset

/-!
# Basic estimates for the Borell inequality

Measurability, norm, parameter and power estimates shared by the proofs in `Gaussian.Borell`.

## Main topics

- The coordinate projections `projFst'`, `projSnd'` of `Fin n → α × α`, the crossing set
  `crossSet' A` (first projection in `A`, second not) and `bothInSet' A`, and their
  measurability.
- Norm bounds after coordinate updates and bivariate coordinate-sum bounds.
- Measurability of halfspaces and affine hyperplanes.
- Bounds on the Ornstein–Uhlenbeck parameters `ρ = e^(-t)` and `σ = √(1 - e^(-2t))`.
- Real-power inequalities and the derivative of an affine map.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-!
## Projection and Cross-Set Measurability
-/

/-- First coordinate projection for product types over finite indices. -/
def projFst' {α : Type*} : (Fin n → α × α) → (Fin n → α) :=
  fun xy i => (xy i).1

/-- Second coordinate projection for product types over finite indices. -/
def projSnd' {α : Type*} : (Fin n → α × α) → (Fin n → α) :=
  fun xy i => (xy i).2

/-- The first projection is measurable. -/
lemma measurable_projFst' [MeasurableSpace α] [MeasurableSingletonClass α] :
    Measurable (projFst' (n := n) (α := α)) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i).fst)

/-- The second projection is measurable. -/
lemma measurable_projSnd' [MeasurableSpace α] [MeasurableSingletonClass α] :
    Measurable (projSnd' (n := n) (α := α)) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i).snd)

/-- The crossing set `{(x, y) | x ∈ A, y ∉ A}` of pairs whose first projection lies in `A` and
whose second does not. -/
def crossSet' (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ × ℝ) :=
  {xy | projFst' xy ∈ A ∧ projSnd' xy ∉ A}

/-- The crossing set is measurable when `A` is measurable. -/
lemma measurableSet_crossSet' (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet (crossSet' A) := by
  have h_preFst : MeasurableSet (projFst' ⁻¹' A) := measurable_projFst' hA
  have h_preSnd : MeasurableSet (projSnd' ⁻¹' A) := measurable_projSnd' hA
  have h_eq : crossSet' A = (projFst' ⁻¹' A) ∩ (projSnd' ⁻¹' A)ᶜ := by
    ext xy; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
                       Set.mem_compl_iff, crossSet']
  rw [h_eq]
  exact h_preFst.inter h_preSnd.compl

/-- The set `{(x, y) | x ∈ A, y ∈ A}` of pairs with both projections in `A`. -/
def bothInSet' (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ × ℝ) :=
  {xy | projFst' xy ∈ A ∧ projSnd' xy ∈ A}

/-- `bothInSet' A` is measurable when `A` is measurable. -/
lemma measurableSet_bothInSet' (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet (bothInSet' A) :=
  (measurable_projFst' hA).inter (measurable_projSnd' hA)


/-!
## Norm Bounds after Coordinate Updates
-/

/-- Replacing the `i`-th coordinate of `z` by `t` increases the sum of squares by at most `t²`:
`∑ j, (Function.update z i t j)² ≤ ∑ j, (z j)² + t²`. -/
lemma update_sum_sq_le' {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ j, (Function.update z i t j)^2 ≤ ∑ j, (z j)^2 + t^2 := by
  have h_expand : ∑ j, (Function.update z i t j)^2 =
      ∑ j ∈ Finset.univ.filter (· ≠ i), (z j)^2 + t^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_filter] at hj
      rw [Function.update_of_ne hj.2]
    · simp only [ne_eq, Decidable.not_not]
      have : Finset.filter (· = i) Finset.univ = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [this, Finset.sum_singleton, Function.update_self]
  rw [h_expand]
  have h_filter_le : ∑ j ∈ Finset.univ.filter (· ≠ i), (z j)^2 ≤ ∑ j, (z j)^2 := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro j
    exact sq_nonneg _
  linarith

/-!
## Halfspace Measurability
-/

/-- A halfspace `{x | ⟨a, x⟩ ≥ c}` is measurable, since the linear form is continuous. -/
lemma measurableSet_halfspace_ge' {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∑ i, a i * x i ≥ c} := by
  have h_cont : Continuous (fun x : Fin n → ℝ => ∑ i, a i * x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_apply i)
  exact h_cont.measurable measurableSet_Ici

/-- A halfspace {x | ⟨a, x⟩ > c} is measurable. -/
lemma measurableSet_halfspace_gt' {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∑ i, a i * x i > c} := by
  have h_cont : Continuous (fun x : Fin n → ℝ => ∑ i, a i * x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_apply i)
  exact h_cont.measurable measurableSet_Ioi

/-- A halfspace {x | ⟨a, x⟩ ≤ c} is measurable. -/
lemma measurableSet_halfspace_le' {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∑ i, a i * x i ≤ c} := by
  have h_cont : Continuous (fun x : Fin n → ℝ => ∑ i, a i * x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_apply i)
  exact h_cont.measurable measurableSet_Iic

/-- A hyperplane {x | ⟨a, x⟩ = c} is measurable. -/
lemma measurableSet_hyperplane' {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∑ i, a i * x i = c} := by
  have h_cont : Continuous (fun x : Fin n → ℝ => ∑ i, a i * x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_apply i)
  exact h_cont.measurable (measurableSet_singleton c)

/-!
## Ornstein–Uhlenbeck Parameter Bounds

Bounds on `ρ = e^(-t)` and `σ = √(1 - e^(-2t))`.
-/

/-- For t ≥ 0, we have 0 < e^(-t) ≤ 1. -/
lemma exp_neg_mem_Ioc (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Ioc 0 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_le_one_iff]
    linarith

/-- For t > 0, we have 0 < e^(-t) < 1. -/
lemma exp_neg_mem_Ioo (t : ℝ) (ht : 0 < t) : Real.exp (-t) ∈ Set.Ioo 0 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_lt_one_iff]
    linarith

/-- For t ≥ 0, we have |e^(-t)| ≤ 1. -/
lemma abs_exp_neg_le_one (t : ℝ) (ht : 0 ≤ t) : |Real.exp (-t)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact (exp_neg_mem_Ioc t ht).2

/-- For t ≥ 0, we have 0 ≤ 1 - e^(-2t). -/
lemma one_sub_exp_neg_two_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-(2 * t)) := by
  have h := (exp_neg_mem_Ioc (2 * t) (by linarith)).2
  linarith

/-- For t > 0, we have 0 < 1 - e^(-2t). -/
lemma one_sub_exp_neg_two_pos (t : ℝ) (ht : 0 < t) : 0 < 1 - Real.exp (-(2 * t)) := by
  have h := (exp_neg_mem_Ioo (2 * t) (by linarith)).2
  linarith

/-- For t > 0, σ = √(1 - e^(-2t)) > 0. -/
lemma sqrt_one_sub_exp_neg_two_pos' (t : ℝ) (ht : 0 < t) :
    0 < Real.sqrt (1 - Real.exp (-(2 * t))) :=
  Real.sqrt_pos.mpr (one_sub_exp_neg_two_pos t ht)

/-- For t > 0, σ = √(1 - e^(-2t)) ≠ 0. -/
lemma sqrt_one_sub_exp_neg_two_ne_zero' (t : ℝ) (ht : 0 < t) :
    Real.sqrt (1 - Real.exp (-(2 * t))) ≠ 0 :=
  ne_of_gt (sqrt_one_sub_exp_neg_two_pos' t ht)

/-- For t ≥ 0, we have √(1 - e^(-2t)) ≤ 1. -/
lemma sqrt_one_sub_exp_neg_two_le_one (t : ℝ) (_ht : 0 ≤ t) :
    Real.sqrt (1 - Real.exp (-(2 * t))) ≤ 1 := by
  have h_le : 1 - Real.exp (-(2 * t)) ≤ 1 := by linarith [Real.exp_pos (-(2 * t))]
  exact Real.sqrt_le_one.mpr h_le

/-!
## Bivariate Sum Bounds

Bounds on sums of coordinate norms of points of `Fin n → ℝ × ℝ`.
-/

/-- The sum `∑ᵢ (‖(xy i).1‖ + ‖(xy i).2‖)` is nonnegative. -/
lemma sum_norm_nonneg' {n : ℕ} (xy : Fin n → ℝ × ℝ) :
    0 ≤ ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  apply Finset.sum_nonneg
  intro i _
  linarith [norm_nonneg (xy i).1, norm_nonneg (xy i).2]

/-- Single coordinate bound: ‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ⱼ (‖(xy j).1‖ + ‖(xy j).2‖). -/
lemma bivariate_sum_single_le' {n : ℕ} (xy : Fin n → ℝ × ℝ) (i : Fin n) :
    ‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) := by
  have h_mem : i ∈ Finset.univ := Finset.mem_univ i
  have h_nonneg : ∀ j ∈ Finset.univ, 0 ≤ ‖(xy j).1‖ + ‖(xy j).2‖ := fun j _ =>
    by linarith [norm_nonneg (xy j).1, norm_nonneg (xy j).2]
  exact Finset.single_le_sum h_nonneg h_mem



/-!
## Real-Power Bounds
-/

/-- `(1 + r)^m ≤ 2^m * (1 + r^m)` for `m ≥ 0`, `r ≥ 0`; it converts a `(1 + ‖z‖)^m` growth
bound into a `1 + ‖z‖^m` bound. -/
lemma one_add_rpow_le_two_rpow_mul' {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by
  exact one_add_rpow_le_two_rpow_mul_one_add_rpow hm hr

/-- `(a + b)^m ≤ 2^m * (a^m + b^m)` for `m ≥ 0`, `a, b ≥ 0`. -/
lemma add_rpow_le_two_rpow_mul' {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have hab : a + b ≤ (2 : ℝ) * max a b := by
    have ha' : a ≤ max a b := le_max_left _ _
    have hb' : b ≤ max a b := le_max_right _ _
    linarith
  have h1 : (a + b) ^ m ≤ ((2 : ℝ) * max a b) ^ m :=
    Real.rpow_le_rpow (by positivity) hab hm
  have h2 : ((2 : ℝ) * max a b) ^ m = (2 : ℝ) ^ m * (max a b) ^ m := by
    simpa [mul_assoc] using
      (Real.mul_rpow (show 0 ≤ (2 : ℝ) by norm_num) (by positivity : 0 ≤ max a b) (z := m))
  have h3 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    by_cases h : a ≤ b
    · have hmax : max a b = b := max_eq_right h
      have ha_nonneg : 0 ≤ a ^ m := Real.rpow_nonneg ha _
      simpa [hmax] using (le_add_of_nonneg_left (a := b ^ m) (b := a ^ m) ha_nonneg)
    · have h' : b ≤ a := le_of_not_ge h
      have hmax : max a b = a := max_eq_left h'
      have hb_nonneg : 0 ≤ b ^ m := Real.rpow_nonneg hb _
      simpa [hmax] using (le_add_of_nonneg_right (a := a ^ m) (b := b ^ m) hb_nonneg)
  have h2_nonneg : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by positivity : 0 ≤ (2 : ℝ)) _
  calc (a + b) ^ m ≤ ((2 : ℝ) * max a b) ^ m := h1
    _ = (2 : ℝ) ^ m * (max a b) ^ m := h2
    _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left h3 h2_nonneg

/-!
## Affine Maps
-/

/-- Affine functions `z ↦ a + c·z` are continuous. -/
lemma continuous_affine_const_add_smul' {m : ℕ} (a : Fin m → ℝ) (c : ℝ) :
    Continuous (fun z : Fin m → ℝ => a + c • z) := by
  exact continuous_const.add (continuous_id.const_smul c)

/-- The derivative of the affine map `w ↦ a + c • w` is `c • id`. -/
lemma fderiv_affine_const_add_smul' {m : ℕ} (a : Fin m → ℝ) (c : ℝ) (z : Fin m → ℝ) :
    fderiv ℝ (fun w : Fin m → ℝ => a + c • w) z = c • ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  have h_diff_const : DifferentiableAt ℝ (fun _ : Fin m → ℝ => a) z := differentiableAt_const _
  have h_diff_smul : DifferentiableAt ℝ (fun w : Fin m → ℝ => c • w) z :=
    differentiableAt_id.const_smul c
  have h1 : fderiv ℝ (fun _ : Fin m → ℝ => a) z = 0 := fderiv_const_apply a
  have h2 : fderiv ℝ (fun w : Fin m → ℝ => c • w) z = c • ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
    have heq : (fun w : Fin m → ℝ => c • w) = c • id := by ext w; simp [Pi.smul_apply]
    rw [heq, fderiv_const_smul differentiableAt_id, fderiv_id]
  calc fderiv ℝ (fun w => a + c • w) z
      = fderiv ℝ (fun _ => a) z + fderiv ℝ (fun w => c • w) z := fderiv_add h_diff_const h_diff_smul
    _ = 0 + c • ContinuousLinearMap.id ℝ (Fin m → ℝ) := by rw [h1, h2]
    _ = c • ContinuousLinearMap.id ℝ (Fin m → ℝ) := zero_add _

end Gaussian
