import Gaussian.Borell.J.Derivatives

/-!
# Continuity of `borellJ` on the open square

`borellJ · · ρ` is continuous on `(0, 1) × (0, 1)` for `0 < ρ < 1`, since there it is
continuous in `y` and `1`-Lipschitz in `x` (its `x`-derivative is a normal CDF value).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

/-- For `0 < ρ < 1`, `borellJ` is continuous on the open square `(0,1) × (0,1)`.

The proof combines continuity in `y` (from differentiability) with the bound `0 ≤ ∂J/∂x ≤ 1`,
which makes `J` `1`-Lipschitz in `x`. -/
lemma borellJ_continuousOn (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousOn (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  have hρ_abs : |ρ| < 1 := by rw [abs_lt]; constructor <;> linarith [hρ.1, hρ.2]
  rw [IsOpen.continuousOn_iff (isOpen_Ioo.prod isOpen_Ioo)]
  intro ⟨x, y⟩ ⟨hx_Ioo, hy_Ioo⟩
  have hx : 0 < x ∧ x < 1 := ⟨hx_Ioo.1, hx_Ioo.2⟩
  have hy : 0 < y ∧ y < 1 := ⟨hy_Ioo.1, hy_Ioo.2⟩
  -- y ↦ borellJ x y ρ is differentiable, hence continuous
  have h_contAt_y : ContinuousAt (fun v => borellJ x v ρ) y :=
    (borellJ_hasDerivAt_y x y ρ hρ_abs hx hy).differentiableAt.continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- δ₁ from continuity of y ↦ borellJ x y ρ
  have h1 := Metric.continuousAt_iff.mp h_contAt_y (ε/2) (by linarith : 0 < ε/2)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h1
  -- ∂J/∂x is a normal CDF value, so lies in [0,1]
  have h_deriv_bound : ∀ y', 0 < y' → y' < 1 → ∀ u, 0 < u → u < 1 →
      ‖deriv (fun u => borellJ u y' ρ) u‖ ≤ 1 := by
    intro y' hy'0 hy'1 u hu0 hu1
    have := borellJ_partial_x u y' ρ hρ_abs ⟨hu0, hu1⟩ ⟨hy'0, hy'1⟩
    rw [this]
    have hcdf_pos := stdNormalCDF_pos ((stdNormalQuantile y' - ρ * stdNormalQuantile u) /
                                        Real.sqrt (1 - ρ^2))
    have hcdf_lt := stdNormalCDF_lt_one ((stdNormalQuantile y' - ρ * stdNormalQuantile u) /
                                          Real.sqrt (1 - ρ^2))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- Pick δ = min(δ₁, ε/2, x/2, (1-x)/2, y/2, (1-y)/2) to stay in (0,1)×(0,1)
  set δ := min (min δ₁ (ε/2)) (min (min (x/2) ((1-x)/2)) (min (y/2) ((1-y)/2))) with hδ_def
  rw [Metric.eventually_nhds_iff]
  use δ
  have hδ_pos : 0 < δ := by
    simp only [hδ_def]
    apply lt_min
    · apply lt_min hδ₁_pos
      linarith
    · apply lt_min
      · apply lt_min <;> linarith
      · apply lt_min <;> linarith
  refine ⟨hδ_pos, fun ⟨x', y'⟩ hxy' => ?_⟩
  simp only [Prod.dist_eq, max_lt_iff] at hxy'
  have hx'_close : dist x' x < δ := hxy'.1
  have hy'_close : dist y' y < δ := hxy'.2
  have hy'_in_nhds : dist y' y < δ₁ := by
    calc dist y' y < δ := hy'_close
      _ ≤ min δ₁ (ε/2) := min_le_left _ _
      _ ≤ δ₁ := min_le_left _ _
  have h_step1 : dist (borellJ x y' ρ) (borellJ x y ρ) < ε/2 := hδ₁ hy'_in_nhds
  have hy'_in : 0 < y' ∧ y' < 1 := by
    have hdy : |y' - y| < δ := by rw [← Real.dist_eq]; exact hy'_close
    have hδ_y1 : δ ≤ y/2 := by
      calc δ ≤ min (min (x/2) ((1-x)/2)) (min (y/2) ((1-y)/2)) := min_le_right _ _
        _ ≤ min (y/2) ((1-y)/2) := min_le_right _ _
        _ ≤ y/2 := min_le_left _ _
    have hδ_y2 : δ ≤ (1-y)/2 := by
      calc δ ≤ min (min (x/2) ((1-x)/2)) (min (y/2) ((1-y)/2)) := min_le_right _ _
        _ ≤ min (y/2) ((1-y)/2) := min_le_right _ _
        _ ≤ (1-y)/2 := min_le_right _ _
    constructor
    · have : y' > y - δ := by linarith [abs_sub_lt_iff.mp hdy]
      linarith
    · have : y' < y + δ := by linarith [abs_sub_lt_iff.mp hdy]
      linarith
  have hx'_in : 0 < x' ∧ x' < 1 := by
    have hdx : |x' - x| < δ := by rw [← Real.dist_eq]; exact hx'_close
    have hδ_x1 : δ ≤ x/2 := by
      calc δ ≤ min (min (x/2) ((1-x)/2)) (min (y/2) ((1-y)/2)) := min_le_right _ _
        _ ≤ min (x/2) ((1-x)/2) := min_le_left _ _
        _ ≤ x/2 := min_le_left _ _
    have hδ_x2 : δ ≤ (1-x)/2 := by
      calc δ ≤ min (min (x/2) ((1-x)/2)) (min (y/2) ((1-y)/2)) := min_le_right _ _
        _ ≤ min (x/2) ((1-x)/2) := min_le_left _ _
        _ ≤ (1-x)/2 := min_le_right _ _
    constructor
    · have : x' > x - δ := by linarith [abs_sub_lt_iff.mp hdx]
      linarith
    · have : x' < x + δ := by linarith [abs_sub_lt_iff.mp hdx]
      linarith
  -- |borellJ x' y' - borellJ x y'| ≤ |x' - x|, since |∂J/∂x| ≤ 1
  have h_lip : dist (borellJ x' y' ρ) (borellJ x y' ρ) ≤ dist x' x := by
    have h_deriv : ∀ u ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun u => borellJ u y' ρ) u := by
      intro u hu
      exact (borellJ_hasDerivAt_x u y' ρ hρ_abs ⟨hu.1, hu.2⟩ hy'_in).differentiableAt
    have h_mvt :=
      Convex.norm_image_sub_le_of_norm_deriv_le h_deriv
        (fun u hu => h_deriv_bound y' hy'_in.1 hy'_in.2 u hu.1 hu.2) (convex_Ioo 0 1)
        ⟨hx.1, hx.2⟩ ⟨hx'_in.1, hx'_in.2⟩
    simpa [Real.dist_eq, Real.norm_eq_abs, mul_one] using h_mvt
  have h_step2 : dist (borellJ x' y' ρ) (borellJ x y' ρ) < ε/2 := by
    calc dist (borellJ x' y' ρ) (borellJ x y' ρ)
        ≤ dist x' x := h_lip
      _ < δ := hx'_close
      _ ≤ min δ₁ (ε/2) := min_le_left _ _
      _ ≤ ε/2 := min_le_right _ _
  calc dist (borellJ x' y' ρ) (borellJ x y ρ)
      ≤ dist (borellJ x' y' ρ) (borellJ x y' ρ) + dist (borellJ x y' ρ) (borellJ x y ρ) :=
        dist_triangle _ _ _
    _ < ε/2 + ε/2 := add_lt_add h_step2 h_step1
    _ = ε := by ring

end Gaussian
