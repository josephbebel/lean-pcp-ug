import Gaussian.OU.KernelDensity.Basic
import Gaussian.OU.KernelDensity.FirstDeriv
import Gaussian.OU.KernelDensity.SecondDerivContinuity
import Gaussian.OU.KernelDensity.SecondDerivNorms
import Gaussian.OU.KernelDensity.SecondDeriv
import Gaussian.OU.KernelDensity.ThirdCurriedNorm
import Gaussian.OU.KernelDensity.ThirdDeriv
import Gaussian.OU.KernelDensity.PolynomialBounds
import Gaussian.OU.KernelDensity.ThirdDerivBounds
import Gaussian.OU.KernelDensity.Domination
import Gaussian.OU.Smoothness.Basic
import Gaussian.OU.Smoothness.Higher
import Gaussian.OU.Smoothness.GradGrowth
import Gaussian.OU.Smoothness.HessGrowth
import Gaussian.OU.Smoothness.ThirdGrowth
import Gaussian.OU.Regularization.Growth
import Gaussian.OU.Regularization.ApproxL1
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms
import Gaussian.Borell.RtPath.WindowControl
import Gaussian.Borell.RtPath.ConstantControl
import Gaussian.Borell.RtPath.Envelope
import Gaussian.Borell.RtPath.IntegrandBound
import Gaussian.Borell.RtPath.IntegralDeriv
import Gaussian.Borell.J.Range
import Gaussian.Borell.J.Bound
import Gaussian.Bivariate.Marginal

/-!
# Lipschitz bounds for the Borell function `J`

For `0 < ρ < 1`, `borellJ u v ρ = P(X ≤ Φ⁻¹(u), Y ≤ Φ⁻¹(v))` for standard Gaussians `X, Y` with
correlation `ρ`, extended to the boundary of `[0,1]²` by its limits. This file proves the
boundary values of `borellJ`, the Fréchet lower bound `J(u, v) ≥ max(0, u + v - 1)`, and the
Lipschitz bound `|J(u₁, v₁) - J(u₂, v₂)| ≤ |u₁ - u₂| + |v₁ - v₂|` for `u₁, v₁ ∈ (0, 1)` and
`u₂, v₂ ∈ [0, 1]`, including the diagonal bound `|J(a, a) - J(b, b)| ≤ 2|a - b|`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

/-- Diagonal Lipschitz bound: for `0 < ρ < 1`, `a ∈ (0,1)` and `b ∈ [0,1]`,
`|J(a, a) - J(b, b)| ≤ 2|a - b|`. -/
lemma borellJ_diagonal_lipschitz {ρ a b : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (ha : 0 < a ∧ a < 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |borellJ a a ρ - borellJ b b ρ| ≤ 2 * |a - b| := by
  -- When both are in the interior, use the derivative bounds
  -- When b is on the boundary, use the explicit boundary formulas
  by_cases hb_pos : 0 < b
  case pos =>
    by_cases hb_lt1 : b < 1
    case pos =>
      -- Use path (a,a) → (b,a) → (b,b) and derivative bounds
      have hρ_abs : |ρ| < 1 := by rw [abs_lt]; exact ⟨by linarith [hρ.1], hρ.2⟩
      have hb_interior : 0 < b ∧ b < 1 := ⟨hb_pos, hb_lt1⟩
      -- Triangle inequality: |J(a,a) - J(b,b)| ≤ |J(a,a) - J(b,a)| + |J(b,a) - J(b,b)|
      calc |borellJ a a ρ - borellJ b b ρ|
          = |(borellJ a a ρ - borellJ b a ρ) + (borellJ b a ρ - borellJ b b ρ)| := by ring_nf
        _ ≤ |borellJ a a ρ - borellJ b a ρ| + |borellJ b a ρ - borellJ b b ρ| := abs_add_le _ _
        _ ≤ 1 * |a - b| + 1 * |a - b| := by
          gcongr
          · -- |J(a,a) - J(b,a)| ≤ |a - b|: MVT on first argument with second fixed at a
            have hdiff : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (fun u => borellJ u a ρ) t := by
              intro t ⟨ht0, ht1⟩
              exact borellJ_differentiableAt_x t a ρ hρ_abs ⟨ht0, ht1⟩ ha
            have hbound : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖deriv (fun u => borellJ u a ρ) t‖ ≤ 1 := by
              intro t ⟨ht0, ht1⟩
              rw [Real.norm_eq_abs]
              exact borellJ_partial_x_abs_le_one t a ρ hρ_abs ⟨ht0, ht1⟩ ha
            have hconvex : Convex ℝ (Set.Ioo (0:ℝ) 1) := convex_Ioo 0 1
            have ha_mem : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.1, ha.2⟩
            have hb_mem : b ∈ Set.Ioo (0:ℝ) 1 := ⟨hb_pos, hb_lt1⟩
            have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound hconvex ha_mem hb_mem
            rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
            rw [abs_sub_comm (borellJ a a ρ), abs_sub_comm a]
            exact h
          · -- |J(b,a) - J(b,b)| ≤ |a - b|: MVT on second argument with first fixed at b
            have hdiff : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (fun v => borellJ b v ρ) t := by
              intro t ⟨ht0, ht1⟩
              exact borellJ_differentiableAt_y b t ρ hρ_abs hb_interior ⟨ht0, ht1⟩
            have hbound : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖deriv (fun v => borellJ b v ρ) t‖ ≤ 1 := by
              intro t ⟨ht0, ht1⟩
              rw [Real.norm_eq_abs]
              exact borellJ_partial_y_abs_le_one b t ρ hρ_abs hb_interior ⟨ht0, ht1⟩
            have hconvex : Convex ℝ (Set.Ioo (0:ℝ) 1) := convex_Ioo 0 1
            have ha_mem : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.1, ha.2⟩
            have hb_mem : b ∈ Set.Ioo (0:ℝ) 1 := ⟨hb_pos, hb_lt1⟩
            have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound hconvex ha_mem hb_mem
            rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
            rw [abs_sub_comm (borellJ b a ρ), abs_sub_comm a]
            exact h
        _ = 2 * |a - b| := by ring
    case neg =>
      -- b = 1: borellJ(1,1) = 1
      have hb_eq1 : b = 1 := le_antisymm hb.2 (not_lt.mp hb_lt1)
      simp only [hb_eq1]
      have hJ11 : borellJ 1 1 ρ = 1 := by unfold borellJ; simp
      rw [hJ11]
      have ha_range : 0 ≤ a ∧ a ≤ 1 := ⟨le_of_lt ha.1, le_of_lt ha.2⟩
      have hJ_range := borellJ_range a a ρ ha_range ha_range hρ
      have hJ_nonneg : 0 ≤ borellJ a a ρ := hJ_range.1
      have hJ_le_a : borellJ a a ρ ≤ a := by
        have h := hJ_range.2
        simp only [min_self] at h
        exact h
      have h_sub_nonneg : 0 ≤ 1 - borellJ a a ρ := by linarith
      rw [abs_sub_comm, abs_of_nonneg h_sub_nonneg]
      -- Use FKG: borellJ(a,a) ≥ a², so 1 - borellJ(a,a) ≤ 1 - a² = (1-a)(1+a) ≤ 2(1-a)
      have hFKG : a^2 ≤ borellJ a a ρ := borellJ_ge_sq a ρ ha_range hρ
      have h_one_minus_a_nonneg : 0 ≤ 1 - a := by linarith [ha.2]
      have h_abs_eq : |a - 1| = 1 - a := by rw [abs_sub_comm, abs_of_nonneg h_one_minus_a_nonneg]
      rw [h_abs_eq]
      calc 1 - borellJ a a ρ ≤ 1 - a^2 := by linarith [hFKG]
        _ = (1 - a) * (1 + a) := by ring
        _ ≤ (1 - a) * 2 := by gcongr; linarith [ha.2]
        _ = 2 * (1 - a) := by ring
  case neg =>
    -- b = 0: borellJ(0,0) = 0
    have hb_eq0 : b = 0 := le_antisymm (not_lt.mp hb_pos) hb.1
    simp only [hb_eq0]
    have hJ00 : borellJ 0 0 ρ = 0 := by unfold borellJ; simp
    rw [hJ00, sub_zero]
    have ha_range : 0 ≤ a ∧ a ≤ 1 := ⟨le_of_lt ha.1, le_of_lt ha.2⟩
    have hJ_range := borellJ_range a a ρ ha_range ha_range hρ
    have hJ_nonneg : 0 ≤ borellJ a a ρ := hJ_range.1
    have hJ_le_a : borellJ a a ρ ≤ a := by
      have h := hJ_range.2
      simp only [min_self] at h
      exact h
    rw [abs_of_nonneg hJ_nonneg]
    have ha_pos : 0 < a := ha.1
    calc borellJ a a ρ ≤ a := hJ_le_a
      _ = |a| := (abs_of_pos ha_pos).symm
      _ = |a - 0| := by simp
      _ ≤ 2 * |a - 0| := by linarith [abs_nonneg (a - 0)]

/-- Lipschitz bound for borellJ in the first argument: interior to interior case.

For u₁, u₂ ∈ (0,1) and v ∈ (0,1): |J(u₁,v) - J(u₂,v)| ≤ |u₁ - u₂| -/
lemma borellJ_lipschitz_first_arg_interior {ρ u₁ u₂ v : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu₁ : 0 < u₁ ∧ u₁ < 1) (hu₂ : 0 < u₂ ∧ u₂ < 1) (hv : 0 < v ∧ v < 1) :
    |borellJ u₁ v ρ - borellJ u₂ v ρ| ≤ |u₁ - u₂| := by
  have hρ_abs : |ρ| < 1 := by rw [abs_lt]; exact ⟨by linarith [hρ.1], hρ.2⟩
  have hdiff : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (fun u => borellJ u v ρ) t := by
    intro t ⟨ht0, ht1⟩
    exact borellJ_differentiableAt_x t v ρ hρ_abs ⟨ht0, ht1⟩ hv
  have hbound : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖deriv (fun u => borellJ u v ρ) t‖ ≤ 1 := by
    intro t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs]
    exact borellJ_partial_x_abs_le_one t v ρ hρ_abs ⟨ht0, ht1⟩ hv
  have hconvex : Convex ℝ (Set.Ioo (0:ℝ) 1) := convex_Ioo 0 1
  have hu₁_mem : u₁ ∈ Set.Ioo (0:ℝ) 1 := ⟨hu₁.1, hu₁.2⟩
  have hu₂_mem : u₂ ∈ Set.Ioo (0:ℝ) 1 := ⟨hu₂.1, hu₂.2⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound hconvex hu₁_mem hu₂_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |borellJ u₁ v ρ - borellJ u₂ v ρ|
      = |borellJ u₂ v ρ - borellJ u₁ v ρ| := abs_sub_comm _ _
    _ ≤ 1 * |u₂ - u₁| := h
    _ = |u₂ - u₁| := one_mul _
    _ = |u₁ - u₂| := abs_sub_comm _ _

/-- Lipschitz bound for borellJ in the second argument: interior to interior case. -/
lemma borellJ_lipschitz_second_arg_interior {ρ u v₁ v₂ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu : 0 < u ∧ u < 1) (hv₁ : 0 < v₁ ∧ v₁ < 1) (hv₂ : 0 < v₂ ∧ v₂ < 1) :
    |borellJ u v₁ ρ - borellJ u v₂ ρ| ≤ |v₁ - v₂| := by
  have hρ_abs : |ρ| < 1 := by rw [abs_lt]; exact ⟨by linarith [hρ.1], hρ.2⟩
  have hdiff : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (fun v => borellJ u v ρ) t := by
    intro t ⟨ht0, ht1⟩
    exact borellJ_differentiableAt_y u t ρ hρ_abs hu ⟨ht0, ht1⟩
  have hbound : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖deriv (fun v => borellJ u v ρ) t‖ ≤ 1 := by
    intro t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs]
    exact borellJ_partial_y_abs_le_one u t ρ hρ_abs hu ⟨ht0, ht1⟩
  have hconvex : Convex ℝ (Set.Ioo (0:ℝ) 1) := convex_Ioo 0 1
  have hv₁_mem : v₁ ∈ Set.Ioo (0:ℝ) 1 := ⟨hv₁.1, hv₁.2⟩
  have hv₂_mem : v₂ ∈ Set.Ioo (0:ℝ) 1 := ⟨hv₂.1, hv₂.2⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound hconvex hv₁_mem hv₂_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |borellJ u v₁ ρ - borellJ u v₂ ρ|
      = |borellJ u v₂ ρ - borellJ u v₁ ρ| := abs_sub_comm _ _
    _ ≤ 1 * |v₂ - v₁| := h
    _ = |v₂ - v₁| := one_mul _
    _ = |v₁ - v₂| := abs_sub_comm _ _

/-- borellJ(0, v) = 0 for all v. -/
lemma borellJ_zero_left (v ρ : ℝ) : borellJ 0 v ρ = 0 := by unfold borellJ; simp

/-- borellJ(u, 0) = 0 for all u. -/
lemma borellJ_zero_right (u ρ : ℝ) : borellJ u 0 ρ = 0 := by unfold borellJ; simp

/-- borellJ(1, 1) = 1. -/
lemma borellJ_one_one (ρ : ℝ) : borellJ 1 1 ρ = 1 := by unfold borellJ; simp

/-- borellJ(1, v) = v for v ∈ (0, 1). -/
lemma borellJ_one_left {v ρ : ℝ} (hv : 0 < v ∧ v < 1) : borellJ 1 v ρ = v := by
  unfold borellJ
  split_ifs with h1 h2 h3
  · -- branch `1 ≤ 0 ∨ v ≤ 0`: impossible since `v > 0`
    cases h1 with
    | inl h => linarith
    | inr h => linarith [hv.1]
  · -- branch `1 ≥ 1 ∧ v ≥ 1`: impossible since `v < 1`
    linarith [h2.2, hv.2]
  · -- branch `1 ≥ 1`, `v < 1`: the value is `v`
    rfl
  · -- branch `¬(1 ≥ 1)`: impossible
    linarith
  · -- remaining branch: impossible since `1 ≥ 1`
    linarith

/-- borellJ(u, 1) = u for u ∈ (0, 1). -/
lemma borellJ_one_right {u ρ : ℝ} (hu : 0 < u ∧ u < 1) : borellJ u 1 ρ = u := by
  unfold borellJ
  split_ifs with h1 h2 h3 h4
  · -- branch `u ≤ 0 ∨ 1 ≤ 0`: impossible since `u > 0`
    cases h1 with
    | inl h => linarith [hu.1]
    | inr h => linarith
  · -- branch `u ≥ 1 ∧ 1 ≥ 1`: impossible since `u < 1`
    linarith [h2.1, hu.2]
  · -- branch `u ≥ 1`: impossible since `u < 1`
    linarith
  · -- branch `1 ≥ 1`: the value is `u`
    rfl
  · -- remaining branch: impossible since `1 ≥ 1`
    linarith

/-- Lipschitz bound for borellJ in first arg: interior to boundary case (u₂ = 0). -/
lemma borellJ_lipschitz_first_arg_to_zero {ρ u v : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    |borellJ u v ρ - borellJ 0 v ρ| ≤ |u - 0| := by
  rw [borellJ_zero_left, sub_zero, sub_zero]
  have hu_range : 0 ≤ u ∧ u ≤ 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hv_range : 0 ≤ v ∧ v ≤ 1 := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
  have hJ_range := borellJ_range u v ρ hu_range hv_range hρ
  rw [abs_of_nonneg hJ_range.1, abs_of_pos hu.1]
  exact le_trans hJ_range.2 (min_le_left _ _)

/-- Fréchet lower bound for `borellJ`: for `u, v ∈ [0,1]`, `J(u,v) ≥ max(0, u + v - 1)`.

For any joint distribution, `P(X ≤ a, Y ≤ b) ≥ P(X ≤ a) + P(Y ≤ b) - 1`. -/
lemma borellJ_frechet_lower {u v ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    borellJ u v ρ ≥ max 0 (u + v - 1) := by
  have hJ_range := borellJ_range u v ρ hu hv hρ
  have h_ge_zero : borellJ u v ρ ≥ 0 := hJ_range.1
  by_cases h_sum : u + v ≤ 1
  · -- `u + v ≤ 1`: the maximum is `0`
    simp only [max_eq_left (by linarith : u + v - 1 ≤ 0)]
    exact h_ge_zero
  · -- `u + v > 1`: the maximum is `u + v - 1`
    push Not at h_sum
    simp only [max_eq_right (by linarith : 0 ≤ u + v - 1)]
    -- Fréchet bound: `P(A ∩ B) = P(A) + P(B) - P(A ∪ B) ≥ P(A) + P(B) - 1`
    unfold borellJ
    split_ifs with h1 h2 h3 h4
    · -- branch `u ≤ 0 ∨ v ≤ 0`
      cases h1 with
      | inl h => linarith [hu.1]
      | inr h => linarith [hv.1]
    · -- branch `u ≥ 1 ∧ v ≥ 1`
      linarith
    · -- branch `u ≥ 1`: the value is `v`
      linarith
    · -- branch `v ≥ 1`: the value is `u`
      linarith
    · -- interior case
      -- P(Iic a × Iic b) ≥ P(Iic a) + P(Iic b) - 1 = u + v - 1
      have h_u_pos : 0 < u := by
        by_contra h; push Not at h
        exact h1 (Or.inl h)
      have h_v_pos : 0 < v := by
        by_contra h; push Not at h
        exact h1 (Or.inr h)
      have h_u_lt1 : u < 1 := by
        by_contra h; push Not at h
        exact h3 h
      have h_v_lt1 : v < 1 := by
        by_contra h; push Not at h
        exact h4 h
      have h_fst_marginal : (bivariateGaussian ρ).real (Set.Iic (stdNormalQuantile u) ×ˢ (Set.univ : Set ℝ)) = u := by
        have h_eq : Set.Iic (stdNormalQuantile u) ×ˢ (Set.univ : Set ℝ) =
            (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (stdNormalQuantile u) := by
          ext ⟨x, y⟩
          simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage, Set.mem_Iic]
        rw [h_eq, ← MeasureTheory.map_measureReal_apply measurable_fst measurableSet_Iic]
        show (bivariateGaussian ρ).fst.real (Set.Iic (stdNormalQuantile u)) = u
        rw [bivariateGaussian_fst_marginal, ← ProbabilityTheory.cdf_eq_real]
        show stdNormalCDF (stdNormalQuantile u) = u
        exact stdNormalQuantile_spec u h_u_pos h_u_lt1
      have h_snd_marginal : (bivariateGaussian ρ).real ((Set.univ : Set ℝ) ×ˢ Set.Iic (stdNormalQuantile v)) = v := by
        have h_eq : (Set.univ : Set ℝ) ×ˢ Set.Iic (stdNormalQuantile v) =
            (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Iic (stdNormalQuantile v) := by
          ext ⟨x, y⟩
          simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_Iic]
        rw [h_eq, ← MeasureTheory.map_measureReal_apply measurable_snd measurableSet_Iic]
        show (bivariateGaussian ρ).snd.real (Set.Iic (stdNormalQuantile v)) = v
        rw [bivariateGaussian_snd_marginal ρ (by
          rw [abs_of_pos hρ.1]
          exact hρ.2.le), ← ProbabilityTheory.cdf_eq_real]
        show stdNormalCDF (stdNormalQuantile v) = v
        exact stdNormalQuantile_spec v h_v_pos h_v_lt1
      have h_inter_eq : (Set.Iic (stdNormalQuantile u) ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.Iic (stdNormalQuantile v)) =
          Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v) := by
        ext ⟨x, y⟩
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, true_and]
      have h_meas1 : MeasurableSet (Set.Iic (stdNormalQuantile u) ×ˢ Set.univ : Set (ℝ × ℝ)) :=
        measurableSet_Iic.prod MeasurableSet.univ
      have h_meas2 : MeasurableSet (Set.univ ×ˢ Set.Iic (stdNormalQuantile v) : Set (ℝ × ℝ)) :=
        MeasurableSet.univ.prod measurableSet_Iic
      have h_union_le : (bivariateGaussian ρ).real
          ((Set.Iic (stdNormalQuantile u) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic (stdNormalQuantile v))) ≤ 1 := by
        let S := (Set.Iic (stdNormalQuantile u) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic (stdNormalQuantile v))
        have h_le : (bivariateGaussian ρ).real S ≤ (bivariateGaussian ρ).real Set.univ :=
          measureReal_mono (Set.subset_univ S) (measure_ne_top _ _)
        rw [probReal_univ] at h_le
        exact h_le
      let A : Set (ℝ × ℝ) := Set.Iic (stdNormalQuantile u) ×ˢ Set.univ
      let B : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iic (stdNormalQuantile v)
      have h_incl_excl := measureReal_union_add_inter₀ (s := A) (t := B) h_meas2.nullMeasurableSet
        (measure_ne_top (bivariateGaussian ρ) A) (measure_ne_top (bivariateGaussian ρ) B)
      rw [h_inter_eq, h_fst_marginal, h_snd_marginal] at h_incl_excl
      linarith

/-- Lipschitz bound for borellJ in first arg: interior to boundary case (u₂ = 1). -/
lemma borellJ_lipschitz_first_arg_to_one {ρ u v : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    |borellJ u v ρ - borellJ 1 v ρ| ≤ |u - 1| := by
  rw [borellJ_one_left hv]
  have hu_range : 0 ≤ u ∧ u ≤ 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hv_range : 0 ≤ v ∧ v ≤ 1 := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
  have hJ_range := borellJ_range u v ρ hu_range hv_range hρ
  have hJ_le_v : borellJ u v ρ ≤ v := le_trans hJ_range.2 (min_le_right _ _)
  -- |J(u,v) - v| = v - J(u,v) since J ≤ v
  rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ v - borellJ u v ρ)]
  rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
  -- Use Fréchet bound: J(u,v) ≥ max(0, u+v-1) ≥ u+v-1
  have hFrechet := borellJ_frechet_lower hρ hu_range hv_range
  have hJ_ge : borellJ u v ρ ≥ u + v - 1 := by
    calc borellJ u v ρ ≥ max 0 (u + v - 1) := hFrechet
      _ ≥ u + v - 1 := le_max_right _ _
  linarith

/-- Lipschitz bound for borellJ in second arg: interior to boundary case (v₂ = 0). -/
lemma borellJ_lipschitz_second_arg_to_zero {ρ u v : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    |borellJ u v ρ - borellJ u 0 ρ| ≤ |v - 0| := by
  rw [borellJ_zero_right, sub_zero, sub_zero]
  have hu_range : 0 ≤ u ∧ u ≤ 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hv_range : 0 ≤ v ∧ v ≤ 1 := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
  have hJ_range := borellJ_range u v ρ hu_range hv_range hρ
  rw [abs_of_nonneg hJ_range.1, abs_of_pos hv.1]
  exact le_trans hJ_range.2 (min_le_right _ _)

/-- Lipschitz bound for borellJ in second arg: interior to boundary case (v₂ = 1). -/
lemma borellJ_lipschitz_second_arg_to_one {ρ u v : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    |borellJ u v ρ - borellJ u 1 ρ| ≤ |v - 1| := by
  rw [borellJ_one_right hu]
  have hu_range : 0 ≤ u ∧ u ≤ 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hv_range : 0 ≤ v ∧ v ≤ 1 := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
  have hJ_range := borellJ_range u v ρ hu_range hv_range hρ
  have hJ_le_u : borellJ u v ρ ≤ u := le_trans hJ_range.2 (min_le_left _ _)
  rw [abs_sub_comm (borellJ u v ρ) u, abs_of_nonneg (by linarith : 0 ≤ u - borellJ u v ρ)]
  rw [abs_sub_comm v 1, abs_of_nonneg (by linarith : 0 ≤ 1 - v)]
  -- Use Fréchet bound: J(u,v) ≥ max(0, u+v-1) ≥ u+v-1
  -- Therefore u - J(u,v) ≤ u - (u + v - 1) = 1 - v
  have hFrechet := borellJ_frechet_lower hρ hu_range hv_range
  have hJ_ge : borellJ u v ρ ≥ u + v - 1 := by
    calc borellJ u v ρ ≥ max 0 (u + v - 1) := hFrechet
      _ ≥ u + v - 1 := le_max_right _ _
  linarith

/-- General Lipschitz bound for borellJ: changing both arguments.

For u₁, v₁ ∈ (0,1) and u₂, v₂ ∈ [0,1]:
|borellJ(u₁,v₁) - borellJ(u₂,v₂)| ≤ |u₁ - u₂| + |v₁ - v₂|

This follows from the triangle inequality and the component Lipschitz bounds. -/
lemma borellJ_lipschitz_general {ρ u₁ v₁ u₂ v₂ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hu₁ : 0 < u₁ ∧ u₁ < 1) (hv₁ : 0 < v₁ ∧ v₁ < 1)
    (hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 1) (hv₂ : 0 ≤ v₂ ∧ v₂ ≤ 1) :
    |borellJ u₁ v₁ ρ - borellJ u₂ v₂ ρ| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  -- Triangle inequality: go via (u₂, v₁)
  calc |borellJ u₁ v₁ ρ - borellJ u₂ v₂ ρ|
      = |(borellJ u₁ v₁ ρ - borellJ u₂ v₁ ρ) + (borellJ u₂ v₁ ρ - borellJ u₂ v₂ ρ)| := by ring_nf
    _ ≤ |borellJ u₁ v₁ ρ - borellJ u₂ v₁ ρ| + |borellJ u₂ v₁ ρ - borellJ u₂ v₂ ρ| := abs_add_le _ _
    _ ≤ |u₁ - u₂| + |v₁ - v₂| := by
      apply add_le_add
      · -- First term: |J(u₁,v₁) - J(u₂,v₁)| ≤ |u₁ - u₂|
        by_cases hu₂_pos : 0 < u₂
        · by_cases hu₂_lt1 : u₂ < 1
          · exact borellJ_lipschitz_first_arg_interior hρ hu₁ ⟨hu₂_pos, hu₂_lt1⟩ hv₁
          · -- u₂ = 1
            have hu₂_eq1 : u₂ = 1 := le_antisymm hu₂.2 (not_lt.mp hu₂_lt1)
            rw [hu₂_eq1]
            exact borellJ_lipschitz_first_arg_to_one hρ hu₁ hv₁
        · -- u₂ = 0
          have hu₂_eq0 : u₂ = 0 := le_antisymm (not_lt.mp hu₂_pos) hu₂.1
          rw [hu₂_eq0]
          exact borellJ_lipschitz_first_arg_to_zero hρ hu₁ hv₁
      · -- Second term: |J(u₂,v₁) - J(u₂,v₂)| ≤ |v₁ - v₂|
        by_cases hv₂_pos : 0 < v₂
        · by_cases hv₂_lt1 : v₂ < 1
          · -- v₂ ∈ (0,1)
            by_cases hu₂_int : 0 < u₂ ∧ u₂ < 1
            · exact borellJ_lipschitz_second_arg_interior hρ hu₂_int hv₁ ⟨hv₂_pos, hv₂_lt1⟩
            · -- u₂ on boundary
              push Not at hu₂_int
              cases' (le_or_gt u₂ 0) with h h
              · -- u₂ = 0
                have hu₂_eq0 : u₂ = 0 := le_antisymm h hu₂.1
                simp [hu₂_eq0, borellJ_zero_left]
              · -- u₂ = 1
                have hu₂_eq1 : u₂ = 1 := le_antisymm hu₂.2 (hu₂_int h)
                rw [hu₂_eq1, borellJ_one_left hv₁, borellJ_one_left ⟨hv₂_pos, hv₂_lt1⟩]
          · -- v₂ = 1
            have hv₂_eq1 : v₂ = 1 := le_antisymm hv₂.2 (not_lt.mp hv₂_lt1)
            rw [hv₂_eq1]
            by_cases hu₂_int : 0 < u₂ ∧ u₂ < 1
            · exact borellJ_lipschitz_second_arg_to_one hρ hu₂_int hv₁
            · push Not at hu₂_int
              cases' (le_or_gt u₂ 0) with h h
              · have hu₂_eq0 : u₂ = 0 := le_antisymm h hu₂.1
                simp [hu₂_eq0, borellJ_zero_left]
              · have hu₂_eq1 : u₂ = 1 := le_antisymm hu₂.2 (hu₂_int h)
                simp only [hu₂_eq1, borellJ_one_left hv₁, borellJ_one_one, le_refl]
        · -- v₂ = 0
          have hv₂_eq0 : v₂ = 0 := le_antisymm (not_lt.mp hv₂_pos) hv₂.1
          rw [hv₂_eq0]
          by_cases hu₂_int : 0 < u₂ ∧ u₂ < 1
          · exact borellJ_lipschitz_second_arg_to_zero hρ hu₂_int hv₁
          · push Not at hu₂_int
            cases' (le_or_gt u₂ 0) with h h
            · have hu₂_eq0 : u₂ = 0 := le_antisymm h hu₂.1
              simp [hu₂_eq0, borellJ_zero_left]
            · have hu₂_eq1 : u₂ = 1 := le_antisymm hu₂.2 (hu₂_int h)
              simp only [hu₂_eq1, borellJ_one_left hv₁, borellJ_zero_right, sub_zero, le_refl]

end Regularization

end
end Gaussian
