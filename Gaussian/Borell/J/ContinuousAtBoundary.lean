import Gaussian.Borell.J.ContinuousOn
import Gaussian.Bivariate.Plackett.Monotonicity
import Gaussian.Borell.J.Continuous
import Gaussian.Borell.J.Range
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

/-! # Continuity of `borellJ` at boundary points of `[0,1]²`

For `0 < ρ < 1`, `borellJ` is continuous at every boundary point of the unit square. The proofs
squeeze `x y ≤ J(x, y; ρ) ≤ min(x, y)`: the lower bound is the Gaussian FKG inequality
(`borellJ_fkg_lower_bound`), the upper bound is `borellJ_range`. Together with continuity in
the interior (`borellJ_continuousOn`) this gives continuity at every point of `[0,1]²`
(`borellJ_continuousAt_Icc`).
-/

/-! #### Arithmetic lemmas for the boundary continuity proofs -/

/-- If `|x| < 1/2`, then `x < 1`. -/
lemma lt_one_of_abs_lt_half {x : ℝ} (h : |x| < 1/2) : x < 1 := by
  have := abs_lt.mp h; linarith

/-- If `|y - y₀| < 1/2` and `y₀ ≤ 1`, then `y < 3/2`. -/
lemma lt_three_halves_of_abs_sub_lt_half {y y₀ : ℝ} (h : |y - y₀| < 1/2) (hy₀ : y₀ ≤ 1) :
    y < 3/2 := by
  have := abs_lt.mp h; linarith

/-- If `|x - x₀| < δ` and `δ ≤ x₀/2`, then `0 < x`. -/
lemma pos_of_abs_sub_lt {x x₀ δ : ℝ} (h : |x - x₀| < δ) (hδ : δ ≤ x₀/2) :
    0 < x := by
  have := abs_sub_lt_iff.mp h; linarith

/-- If `|x - x₀| < δ` and `δ ≤ (1 - x₀)/2`, then `x < 1`. -/
lemma lt_one_of_abs_sub_lt {x x₀ δ : ℝ} (h : |x - x₀| < δ) (hδ : δ ≤ (1 - x₀)/2) :
    x < 1 := by
  have := abs_sub_lt_iff.mp h; linarith

/-- `0 < (1 - x₀)/2` when `x₀ < 1`. -/
lemma half_one_sub_pos {x₀ : ℝ} (h : x₀ < 1) : 0 < (1 - x₀)/2 := by linarith

/-- If `y > 1 - δ` and `δ ≤ (1 - x₀)/2` with `-1 < x₀ < 1`, then `y > 0`. -/
lemma pos_of_gt_one_sub_delta {y δ x₀ : ℝ} (hy : y > 1 - δ) (hδ : δ ≤ (1 - x₀)/2)
    (hx₀_gt : -1 < x₀) : 0 < y := by
  calc 0 < 1 - (1 - x₀)/2 := by linarith [hx₀_gt]
    _ ≤ 1 - δ := by linarith
    _ < y := hy

/-- If `δ ≤ 1/2` and `x > 1 - δ`, then `x > 0`. -/
lemma pos_of_gt_one_sub_half {x δ : ℝ} (hx : x > 1 - δ) (hδ : δ ≤ 1/2) : 0 < x := by linarith

/-- FKG lower bound: for `0 < x, y < 1` and `0 < ρ < 1`, we have `x * y ≤ borellJ x y ρ`. -/
lemma borellJ_fkg_lower_bound {x y ρ : ℝ} (hx_pos : 0 < x) (hx_lt1 : x < 1)
    (hy_pos : 0 < y) (hy_lt1 : y < 1) (hρ : 0 < ρ ∧ ρ < 1) :
    x * y ≤ borellJ x y ρ := by
  unfold borellJ
  simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, or_self, ↓reduceIte,
             not_le.mpr hx_lt1, not_le.mpr hy_lt1, and_self, ↓reduceIte]
  have h_quant_x := stdNormalQuantile_spec x hx_pos hx_lt1
  have h_quant_y := stdNormalQuantile_spec y hy_pos hy_lt1
  calc x * y = stdNormalCDF (stdNormalQuantile x) * stdNormalCDF (stdNormalQuantile y) := by
        rw [h_quant_x, h_quant_y]
    _ ≤ (bivariateGaussian ρ).real (Set.Iic (stdNormalQuantile x) ×ˢ
          Set.Iic (stdNormalQuantile y)) := gaussian_fkg_rectangle ρ _ _ hρ

/-- `borellJ` is continuous at `(0, y₀)` for `y₀ ∈ [0, 1]` and `0 < ρ < 1`.

The value there is `0`, and near `(0, y₀)` we have `0 ≤ J(x, y; ρ) ≤ min(x, y) ≤ x` when
`x > 0`, and `J(x, y; ρ) = 0` when `x ≤ 0`. -/
lemma borellJ_continuousAt_x_zero (y₀ : ℝ) (hy₀ : 0 ≤ y₀ ∧ y₀ ≤ 1) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (0, y₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- δ = min(ε, 1/2), so that x < 1
  use min ε (1/2)
  constructor
  · exact lt_min hε (by norm_num : (0:ℝ) < 1/2)
  · intro ⟨x, y⟩ hxy
    simp only [Prod.dist_eq, Real.dist_eq] at hxy
    have hx_bound : |x - 0| < min ε (1/2) := lt_of_le_of_lt (le_max_left _ _) hxy
    have hy_bound : |y - y₀| < min ε (1/2) := lt_of_le_of_lt (le_max_right _ _) hxy
    simp only [sub_zero] at hx_bound
    -- The value at (0, y₀) is 0
    have h_at_zero : borellJ 0 y₀ ρ = 0 := by
      unfold borellJ
      simp only [le_refl, true_or, ↓reduceIte]
    rw [h_at_zero, Real.dist_eq, sub_zero]
    -- From bounds: -1/2 < x < 1/2, so x < 1
    have hx_lt1 : x < 1 := lt_one_of_abs_lt_half (lt_of_lt_of_le hx_bound (min_le_right _ _))
    have hx_lt_eps : |x| < ε := lt_of_lt_of_le hx_bound (min_le_left _ _)
    by_cases hx_neg : x ≤ 0
    · -- x ≤ 0: borellJ(x, y) = 0
      have h_zero : borellJ x y ρ = 0 := by
        unfold borellJ; simp only [hx_neg, true_or, ↓reduceIte]
      rw [h_zero, abs_zero]; exact hε
    · -- x > 0
      push Not at hx_neg
      by_cases hy_neg : y ≤ 0
      · -- y ≤ 0: borellJ = 0
        have h_zero : borellJ x y ρ = 0 := by
          unfold borellJ; simp only [hy_neg, or_true, ↓reduceIte]
        rw [h_zero, abs_zero]; exact hε
      · -- x > 0, y > 0
        push Not at hy_neg
        -- From |y - y₀| < 1/2 and y₀ ∈ [0,1]: y ∈ (-1/2, 3/2)
        have hy_lt_3_2 : y < 3/2 := lt_three_halves_of_abs_sub_lt_half
            (lt_of_lt_of_le hy_bound (min_le_right _ _)) hy₀.2
        by_cases hy_le1 : y ≤ 1
        · -- x ∈ (0, 1), y ∈ (0, 1]: use borellJ_range
          have hx_le1 : x ≤ 1 := le_of_lt hx_lt1
          have hJ := borellJ_range x y ρ ⟨le_of_lt hx_neg, hx_le1⟩ ⟨le_of_lt hy_neg, hy_le1⟩ hρ
          calc |borellJ x y ρ| = borellJ x y ρ := abs_of_nonneg hJ.1
            _ ≤ min x y := hJ.2
            _ ≤ x := min_le_left x y
            _ = |x| := (abs_of_pos hx_neg).symm
            _ < ε := hx_lt_eps
        · -- y > 1: borellJ(x, y) = x (since x < 1)
          push Not at hy_le1
          have h_ge1 : 1 ≤ y := le_of_lt hy_le1
          have h_borellJ : borellJ x y ρ = x := by
            unfold borellJ
            simp only [not_le.mpr hx_neg, not_le.mpr hy_neg, or_self, ↓reduceIte,
                       not_le.mpr hx_lt1, h_ge1, and_true, ↓reduceIte]
          rw [h_borellJ, abs_of_pos hx_neg]
          exact lt_of_abs_lt hx_lt_eps

/-- `borellJ` is continuous at `(x₀, 1)` for `0 < x₀ < 1` and `0 < ρ < 1`.

The value there is `x₀`. Near `(x₀, 1)`, `J(x, y; ρ) = x` when `y ≥ 1`, and otherwise
`x y ≤ J(x, y; ρ) ≤ x` gives `|J(x, y; ρ) - x| ≤ x (1 - y)`. -/
lemma borellJ_continuousAt_y_one (x₀ : ℝ) (hx₀_pos : 0 < x₀) (hx₀_lt1 : x₀ < 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (x₀, 1) := by
  -- borellJ(x₀, 1, ρ) = x₀ since 0 < x₀ < 1 and y = 1 ≥ 1
  have h_val : borellJ x₀ 1 ρ = x₀ := by
    unfold borellJ
    simp only [not_le.mpr hx₀_pos, not_le.mpr one_pos, or_self, ↓reduceIte,
               not_le.mpr hx₀_lt1, le_refl, and_true, ↓reduceIte]
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Use δ = min(ε/2, x₀/2, (1-x₀)/2) to get final bound < ε
  let δ := min (ε/2) (min (x₀/2) ((1 - x₀)/2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hx₀_pos) (half_one_sub_pos hx₀_lt1))
  use δ
  constructor
  · exact hδ_pos
  · intro ⟨x, y⟩ hxy
    simp only [Prod.dist_eq, Real.dist_eq] at hxy
    have hx_bound : |x - x₀| < δ := lt_of_le_of_lt (le_max_left _ _) hxy
    have hy_bound : |y - 1| < δ := lt_of_le_of_lt (le_max_right _ _) hxy
    -- From bounds, derive x ∈ (0, 1)
    have hx_pos : 0 < x := pos_of_abs_sub_lt hx_bound
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hx_lt1 : x < 1 := lt_one_of_abs_sub_lt hx_bound
        (le_trans (min_le_right _ _) (min_le_right _ _))
    -- From bounds on y: y > 1 - δ ≥ 1 - (1-x₀)/2 > 0
    have hy_lower : y > 1 - δ := by
      have h := abs_sub_lt_iff.mp hy_bound
      linarith
    have hy_pos : 0 < y := pos_of_gt_one_sub_delta hy_lower
        (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith [hx₀_pos])
    rw [h_val, Real.dist_eq]
    by_cases hy_ge1 : 1 ≤ y
    · -- y ≥ 1: borellJ(x, y) = x (since 0 < x < 1)
      have h_borellJ : borellJ x y ρ = x := by
        unfold borellJ
        simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, or_self, ↓reduceIte,
                   not_le.mpr hx_lt1, hy_ge1, and_true, ↓reduceIte]
      rw [h_borellJ]
      calc |x - x₀| < δ := hx_bound
        _ ≤ ε/2 := min_le_left _ _
        _ < ε := half_lt_self hε
    · -- y < 1: interior case with FKG
      push Not at hy_ge1
      have hJ := borellJ_range x y ρ ⟨le_of_lt hx_pos, le_of_lt hx_lt1⟩
          ⟨le_of_lt hy_pos, le_of_lt hy_ge1⟩ hρ
      have h_upper : borellJ x y ρ ≤ x := le_trans hJ.2 (min_le_left _ _)
      have h_fkg : x * y ≤ borellJ x y ρ := borellJ_fkg_lower_bound hx_pos hx_lt1 hy_pos hy_ge1 hρ
      -- Squeeze: x*y ≤ borellJ ≤ x, so |borellJ - x| ≤ x - x*y = x(1-y)
      have h_diff : |borellJ x y ρ - x| ≤ x * (1 - y) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [h_upper, hJ.1])]
        linarith
      calc |borellJ x y ρ - x₀|
          ≤ |borellJ x y ρ - x| + |x - x₀| := abs_sub_le _ _ _
        _ ≤ x * (1 - y) + |x - x₀| := by linarith [h_diff]
        _ ≤ 1 * (1 - y) + |x - x₀| := by
            have : x * (1 - y) ≤ 1 * (1 - y) := by
              apply mul_le_mul_of_nonneg_right (le_of_lt hx_lt1); linarith
            linarith
        _ = (1 - y) + |x - x₀| := by ring
        _ < δ + δ := by
            have hy_bd : 1 - y < δ := by linarith [hy_lower]
            exact add_lt_add hy_bd hx_bound
        _ ≤ ε/2 + ε/2 := by linarith [min_le_left (ε/2) (min (x₀/2) ((1 - x₀)/2))]
        _ = ε := by ring

/-- `borellJ` is continuous at `(1, y₀)` for `0 < y₀ < 1` and `0 < ρ < 1`.

The value there is `y₀`. Near `(1, y₀)`, `J(x, y; ρ) = y` when `x ≥ 1`, and otherwise
`x y ≤ J(x, y; ρ) ≤ y` gives `|J(x, y; ρ) - y| ≤ y (1 - x)`. -/
lemma borellJ_continuousAt_x_one (y₀ : ℝ) (hy₀_pos : 0 < y₀) (hy₀_lt1 : y₀ < 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (1, y₀) := by
  -- borellJ(1, y₀, ρ) = y₀ since x = 1 ≥ 1 and 0 < y₀ < 1
  have h_val : borellJ 1 y₀ ρ = y₀ := by
    unfold borellJ
    simp only [not_le.mpr one_pos, not_le.mpr hy₀_pos, or_self, ↓reduceIte,
               le_refl, not_le.mpr hy₀_lt1, and_false, ↓reduceIte]
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Use δ = min(ε/2, y₀/2, (1-y₀)/2) to get final bound < ε
  let δ := min (ε/2) (min (y₀/2) ((1 - y₀)/2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hy₀_pos) (half_one_sub_pos hy₀_lt1))
  use δ
  constructor
  · exact hδ_pos
  · intro ⟨x, y⟩ hxy
    simp only [Prod.dist_eq, Real.dist_eq] at hxy
    have hx_bound : |x - 1| < δ := lt_of_le_of_lt (le_max_left _ _) hxy
    have hy_bound : |y - y₀| < δ := lt_of_le_of_lt (le_max_right _ _) hxy
    -- From bounds, derive y ∈ (0, 1)
    have hy_pos : 0 < y := pos_of_abs_sub_lt hy_bound
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hy_lt1 : y < 1 := lt_one_of_abs_sub_lt hy_bound
        (le_trans (min_le_right _ _) (min_le_right _ _))
    -- From bounds on x: x > 1 - δ ≥ 1 - (1-y₀)/2 > 0
    have hx_lower : x > 1 - δ := by
      have h := abs_sub_lt_iff.mp hx_bound
      linarith
    have hx_pos : 0 < x := pos_of_gt_one_sub_delta hx_lower
        (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith [hy₀_pos])
    rw [h_val, Real.dist_eq]
    by_cases hx_ge1 : 1 ≤ x
    · -- x ≥ 1: borellJ(x, y) = y (since 0 < y < 1)
      have h_borellJ : borellJ x y ρ = y := by
        unfold borellJ
        simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, or_self, ↓reduceIte,
                   hx_ge1, not_le.mpr hy_lt1, and_false, ↓reduceIte]
      rw [h_borellJ]
      calc |y - y₀| < δ := hy_bound
        _ ≤ ε/2 := min_le_left _ _
        _ < ε := half_lt_self hε
    · -- x < 1: interior case with FKG
      push Not at hx_ge1
      have hJ := borellJ_range x y ρ ⟨le_of_lt hx_pos, le_of_lt hx_ge1⟩
          ⟨le_of_lt hy_pos, le_of_lt hy_lt1⟩ hρ
      have h_upper : borellJ x y ρ ≤ y := le_trans hJ.2 (min_le_right _ _)
      have h_fkg : x * y ≤ borellJ x y ρ := borellJ_fkg_lower_bound hx_pos hx_ge1 hy_pos hy_lt1 hρ
      -- Squeeze: x*y ≤ borellJ ≤ y, so |borellJ - y| ≤ y - x*y = y(1-x)
      have h_diff : |borellJ x y ρ - y| ≤ y * (1 - x) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [h_upper, hJ.1])]
        linarith
      calc |borellJ x y ρ - y₀|
          ≤ |borellJ x y ρ - y| + |y - y₀| := abs_sub_le _ _ _
        _ ≤ y * (1 - x) + |y - y₀| := by linarith [h_diff]
        _ ≤ 1 * (1 - x) + |y - y₀| := by
            have : y * (1 - x) ≤ 1 * (1 - x) := by
              apply mul_le_mul_of_nonneg_right (le_of_lt hy_lt1); linarith
            linarith
        _ = (1 - x) + |y - y₀| := by ring
        _ < δ + δ := by
            have hx_bd : 1 - x < δ := by linarith [hx_lower]
            exact add_lt_add hx_bd hy_bound
        _ ≤ ε/2 + ε/2 := by linarith [min_le_left (ε/2) (min (y₀/2) ((1 - y₀)/2))]
        _ = ε := by ring

/-- `borellJ` is continuous at the corner `(1, 1)` for `0 < ρ < 1`.

The value there is `1`; near `(1, 1)` in the open square, `1 - J(x, y; ρ) ≤ 1 - x y ≤
(1 - x) + (1 - y)` by the FKG lower bound. -/
lemma borellJ_continuousAt_corner_11 (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (1, 1) := by
  have h_val : borellJ 1 1 ρ = 1 := by
    unfold borellJ
    simp only [not_le.mpr one_pos, or_self, ↓reduceIte, le_refl, and_self, ↓reduceIte]
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Use δ = min(ε/2, 1/2) to ensure x, y > 1/2 > 0
  let δ := min (ε/2) (1/2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num : (0:ℝ) < 1/2)
  use δ
  constructor
  · exact hδ_pos
  · intro ⟨x, y⟩ hxy
    simp only [Prod.dist_eq, Real.dist_eq] at hxy
    have hx_bound : |x - 1| < δ := lt_of_le_of_lt (le_max_left _ _) hxy
    have hy_bound : |y - 1| < δ := lt_of_le_of_lt (le_max_right _ _) hxy
    have hx_lower : x > 1 - δ := by linarith [abs_sub_lt_iff.mp hx_bound]
    have hy_lower : y > 1 - δ := by linarith [abs_sub_lt_iff.mp hy_bound]
    -- Since δ ≤ 1/2, we have x > 1/2 and y > 1/2
    have hx_pos : 0 < x := pos_of_gt_one_sub_half hx_lower (min_le_right _ _)
    have hy_pos : 0 < y := pos_of_gt_one_sub_half hy_lower (min_le_right _ _)
    rw [h_val, Real.dist_eq]
    by_cases hxy_ge : 1 ≤ x ∧ 1 ≤ y
    · -- Both x ≥ 1 and y ≥ 1: borellJ = 1
      have h_borellJ : borellJ x y ρ = 1 := by
        unfold borellJ
        simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, or_self, ↓reduceIte,
                   hxy_ge.1, hxy_ge.2, and_self, ↓reduceIte]
      simp only [h_borellJ, sub_self, abs_zero]
      exact hε
    · push Not at hxy_ge
      by_cases hx_ge1 : 1 ≤ x
      · -- x ≥ 1 but y < 1
        have hy_lt1 : y < 1 := hxy_ge hx_ge1
        have h_borellJ : borellJ x y ρ = y := by
          unfold borellJ
          simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, or_self, ↓reduceIte,
                     hx_ge1, not_le.mpr hy_lt1, and_false, ↓reduceIte]
        rw [h_borellJ]
        calc |y - 1| < δ := hy_bound
          _ ≤ ε/2 := min_le_left _ _
          _ < ε := half_lt_self hε
      · push Not at hx_ge1
        by_cases hy_ge1 : 1 ≤ y
        · -- y ≥ 1 but x < 1
          have h_borellJ : borellJ x y ρ = x := by
            unfold borellJ
            simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, or_self, ↓reduceIte,
                       not_le.mpr hx_ge1, hy_ge1, and_true, ↓reduceIte]
          rw [h_borellJ]
          calc |x - 1| < δ := hx_bound
            _ ≤ ε/2 := min_le_left _ _
            _ < ε := half_lt_self hε
        · -- Both x < 1 and y < 1: interior case
          push Not at hy_ge1
          have hJ := borellJ_range x y ρ ⟨le_of_lt hx_pos, le_of_lt hx_ge1⟩
              ⟨le_of_lt hy_pos, le_of_lt hy_ge1⟩ hρ
          have h_fkg : x * y ≤ borellJ x y ρ := borellJ_fkg_lower_bound hx_pos hx_ge1 hy_pos hy_ge1 hρ
          -- |borellJ - 1| = 1 - borellJ ≤ 1 - x*y = (1-x) + x(1-y) ≤ (1-x) + (1-y)
          have h_diff : 1 - borellJ x y ρ ≤ (1 - x) + (1 - y) := by
            have h1 : 1 - x * y = (1 - x) + x * (1 - y) := by ring
            have h2 : x * (1 - y) ≤ 1 * (1 - y) := by
              apply mul_le_mul_of_nonneg_right (le_of_lt hx_ge1)
              linarith
            linarith
          calc |borellJ x y ρ - 1| = 1 - borellJ x y ρ := by
                rw [abs_sub_comm, abs_of_nonneg]; linarith [hJ.2, min_le_left x y]
            _ ≤ (1 - x) + (1 - y) := h_diff
            _ < δ + δ := by
                have hx_bd : 1 - x < δ := by linarith [hx_lower]
                have hy_bd : 1 - y < δ := by linarith [hy_lower]
                linarith
            _ ≤ ε/2 + ε/2 := by linarith [min_le_left (ε/2) (1/2 : ℝ)]
            _ = ε := by ring

/-- `borellJ` is continuous at `(x₀, 0)` for `x₀ ∈ [0, 1]` and `0 < ρ < 1`.

The value there is `0`, and near `(x₀, 0)` we have `0 ≤ J(x, y; ρ) ≤ min(x, y) ≤ y` when
`y > 0`, and `J(x, y; ρ) = 0` when `y ≤ 0`. -/
lemma borellJ_continuousAt_y_zero (x₀ : ℝ) (hx₀ : 0 ≤ x₀ ∧ x₀ ≤ 1) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (x₀, 0) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- δ = min(ε, 1/2), so that y < 1
  use min ε (1/2)
  constructor
  · exact lt_min hε (by norm_num : (0:ℝ) < 1/2)
  · intro ⟨x, y⟩ hxy
    simp only [Prod.dist_eq, Real.dist_eq] at hxy
    have hx_bound : |x - x₀| < min ε (1/2) := lt_of_le_of_lt (le_max_left _ _) hxy
    have hy_bound : |y - 0| < min ε (1/2) := lt_of_le_of_lt (le_max_right _ _) hxy
    simp only [sub_zero] at hy_bound
    -- The value at (x₀, 0) is 0
    have h_at_zero : borellJ x₀ 0 ρ = 0 := by
      unfold borellJ
      simp only [le_refl, or_true, ↓reduceIte]
    rw [h_at_zero, Real.dist_eq, sub_zero]
    -- From bounds: -1/2 < y < 1/2, so y < 1
    have hy_lt1 : y < 1 := lt_one_of_abs_lt_half (lt_of_lt_of_le hy_bound (min_le_right _ _))
    have hy_lt_eps : |y| < ε := lt_of_lt_of_le hy_bound (min_le_left _ _)
    by_cases hy_neg : y ≤ 0
    · -- y ≤ 0: borellJ(x, y) = 0
      have h_zero : borellJ x y ρ = 0 := by
        unfold borellJ; simp only [hy_neg, or_true, ↓reduceIte]
      rw [h_zero, abs_zero]; exact hε
    · -- y > 0
      push Not at hy_neg
      by_cases hx_neg : x ≤ 0
      · -- x ≤ 0: borellJ = 0
        have h_zero : borellJ x y ρ = 0 := by
          unfold borellJ; simp only [hx_neg, true_or, ↓reduceIte]
        rw [h_zero, abs_zero]; exact hε
      · -- x > 0, y > 0
        push Not at hx_neg
        -- From |x - x₀| < 1/2 and x₀ ∈ [0,1]: x < 3/2
        have hx_lt_3_2 : x < 3/2 := lt_three_halves_of_abs_sub_lt_half
            (lt_of_lt_of_le hx_bound (min_le_right _ _)) hx₀.2
        by_cases hx_le1 : x ≤ 1
        · -- x ∈ (0, 1], y ∈ (0, 1): use borellJ_range
          have hy_le1 : y ≤ 1 := le_of_lt hy_lt1
          have hJ := borellJ_range x y ρ ⟨le_of_lt hx_neg, hx_le1⟩ ⟨le_of_lt hy_neg, hy_le1⟩ hρ
          calc |borellJ x y ρ| = borellJ x y ρ := abs_of_nonneg hJ.1
            _ ≤ min x y := hJ.2
            _ ≤ y := min_le_right x y
            _ = |y| := (abs_of_pos hy_neg).symm
            _ < ε := hy_lt_eps
        · -- x > 1: borellJ(x, y) = y (since y < 1)
          push Not at hx_le1
          have h_ge1 : 1 ≤ x := le_of_lt hx_le1
          have h_borellJ : borellJ x y ρ = y := by
            unfold borellJ
            simp only [not_le.mpr hx_neg, not_le.mpr hy_neg, or_self, ↓reduceIte,
                       h_ge1, not_le.mpr hy_lt1, and_false, ↓reduceIte]
          rw [h_borellJ, abs_of_pos hy_neg]
          exact lt_of_abs_lt hy_lt_eps

/-- `borellJ` is continuous at every point of `[0,1]²`, for `0 < ρ < 1`. -/
lemma borellJ_continuousAt_Icc (x₀ y₀ ρ : ℝ) (hx₀ : 0 ≤ x₀ ∧ x₀ ≤ 1) (hy₀ : 0 ≤ y₀ ∧ y₀ ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (x₀, y₀) := by
  -- Case split based on whether we are in the interior or on the boundary of `[0,1]²`.
  by_cases hx₀_pos : 0 < x₀
  · by_cases hx₀_lt1 : x₀ < 1
    · by_cases hy₀_pos : 0 < y₀
      · by_cases hy₀_lt1 : y₀ < 1
        · -- Interior case: use continuity on `(0,1)×(0,1)`.
          have h_interior : (x₀, y₀) ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := by
            simp [Set.mem_prod, Set.mem_Ioo, hx₀_pos, hx₀_lt1, hy₀_pos, hy₀_lt1]
          exact (borellJ_continuousOn ρ hρ).continuousAt
            (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_Ioo) h_interior)
        · -- `y₀ = 1`
          have hy₀_eq1 : y₀ = 1 := le_antisymm hy₀.2 (not_lt.mp hy₀_lt1)
          simpa [hy₀_eq1] using borellJ_continuousAt_y_one x₀ hx₀_pos hx₀_lt1 ρ hρ
      · -- `y₀ = 0`
        have hy₀_eq0 : y₀ = 0 := le_antisymm (not_lt.mp hy₀_pos) hy₀.1
        simpa [hy₀_eq0] using borellJ_continuousAt_y_zero x₀ ⟨le_of_lt hx₀_pos, le_of_lt hx₀_lt1⟩ ρ hρ
    · -- `x₀ = 1`
      have hx₀_eq1 : x₀ = 1 := le_antisymm hx₀.2 (not_lt.mp hx₀_lt1)
      by_cases hy₀_pos' : 0 < y₀
      · by_cases hy₀_lt1' : y₀ < 1
        · simpa [hx₀_eq1] using borellJ_continuousAt_x_one y₀ hy₀_pos' hy₀_lt1' ρ hρ
        · have hy₀_eq1 : y₀ = 1 := le_antisymm hy₀.2 (not_lt.mp hy₀_lt1')
          simpa [hx₀_eq1, hy₀_eq1] using borellJ_continuousAt_corner_11 ρ hρ
      · have hy₀_eq0 : y₀ = 0 := le_antisymm (not_lt.mp hy₀_pos') hy₀.1
        simpa [hx₀_eq1, hy₀_eq0] using borellJ_continuousAt_y_zero 1 ⟨zero_le_one, le_rfl⟩ ρ hρ
  · -- `x₀ = 0`
    have hx₀_eq0 : x₀ = 0 := le_antisymm (not_lt.mp hx₀_pos) hx₀.1
    simpa [hx₀_eq0] using borellJ_continuousAt_x_zero y₀ hy₀ ρ hρ

end Gaussian
