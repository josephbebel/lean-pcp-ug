import Gaussian.RobustBorell.Slope.Basics

/-!
# From a CDF-affine approximation to a smoothed halfspace

If `P_t f` is `ε`-close in `L²` to `Φ(⟨g,x⟩ + m)` with `g = E[∇v_t] ≠ 0`, then `P_t f` is `ε`-close
to `P_{t'} 1_B` for a halfspace `B` at the matching-slope time `t' := timeOfSlope ‖g‖₂`
(`cdfAffine_to_smoothedHalfspace_at_timeOfSlope`); no estimate on `|t' - t|` is needed. If
moreover `|t' - t|` is small, the time shift gives an approximation at time `t`
(`cdfAffine_to_smoothedHalfspace_via_timeShift`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- If `P_t f` is `ε`-close in Gaussian `L²` to `Φ(⟨g, x⟩ + E[v_t])` with `g = E[∇v_t] ≠ 0`,
then there are a unit vector `a` and a threshold `b` such that `P_t f` is `ε`-close to
`P_{t'} 1_{⟨a, x⟩ ≥ b}` at the matching-slope time `t' = timeOfSlope ‖g‖₂`. -/
lemma cdfAffine_to_smoothedHalfspace_at_timeOfSlope
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ)
    -- `P_t f` is `ε`-close in `L²` to `Φ(⟨g, x⟩ + E[v_t])`, where `g = E[∇v_t]`:
    (ε : ℝ)
    (h_cdf_close :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤ ε)
    -- `g ≠ 0`, so `t' = timeOfSlope ‖g‖₂` is positive and `k_t t' = ‖g‖₂`:
    (hg_nonzero : (expectedGradient (n := n) (v_t t f)) ≠ 0) :
    ∃ (t' : ℝ) (a : Fin n → ℝ) (b : ℝ),
      (∑ i : Fin n, (a i) ^ 2 = 1) ∧
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t f))) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ ε := by
  classical
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t f)
  let L : ℝ := slopeNorm (n := n) g
  let t' : ℝ := timeOfSlope L
  have hL_pos : 0 < L := slopeNorm_pos_of_ne_zero (n := n) g hg_nonzero
  have ht'_pos : 0 < t' := timeOfSlope_pos hL_pos
  have hk_t' : k_t t' = L := k_t_timeOfSlope hL_pos

  let a : Fin n → ℝ := slopeUnit (n := n) g
  have ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1 := slopeUnit_sum_sq (n := n) g hg_nonzero
  let m : ℝ := expectedValue (n := n) (v_t t f)
  obtain ⟨b, hB_eq⟩ := stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace (n := n)
    (t := t') ht'_pos a ha_norm m

  have h_aff :
      affineOfExpectedGradient (n := n) (v_t t f) =
        fun x => k_t t' * (∑ i : Fin n, a i * x i) + m := by
    funext x
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hlin : (∑ i : Fin n, x i * g i) = L * (∑ i : Fin n, a i * x i) := by
      simpa [a, slopeUnit, L] using
        sum_mul_div_eq_mul_sum_div (n := n) (x := x) (g := g) (L := L) hL_ne
    simp only [affineOfExpectedGradient, g, m, hlin, hk_t', add_comm]

  have h_cdf_eq_halfspace :
      (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) =
        ornsteinUhlenbeck' n t' (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b}) := by
    simp only [h_aff]
    exact hB_eq

  refine ⟨t', a, b, ha_norm, rfl, ?_⟩
  simpa [h_cdf_eq_halfspace] using h_cdf_close

/-- The same approximation at time `t` itself. Assume `0 < t`, `P_t f` takes values in `(0,1)`,
`v_t` is measurable, `P_t f` is `ε`-close in `L²` to `Φ(⟨g, x⟩ + E[v_t])` with
`g = E[∇v_t] ≠ 0`, and `t' = timeOfSlope ‖g‖₂` satisfies `|t' - t| ≤ min (t/2) (1/2)`. Then
for some halfspace `{⟨a, x⟩ ≥ b}`,
`‖P_t f - P_t 1_{⟨a, x⟩ ≥ b}‖₂ ≤ ε + C · |t' - t|` with
`C = (2π)^{-1/2} (2e^{2t} / (e^t - 1)^{3/2} + |b̂| · 2 / (1 - e^{-t})^{3/2})`, where
`b̂ = halfspaceThreshold a b`. -/
lemma cdfAffine_to_smoothedHalfspace_via_timeShift
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    (hv_meas : Measurable (v_t t f))
    -- `P_t f` is `ε`-close in `L²` to `Φ(⟨g, x⟩ + E[v_t])`, where `g = E[∇v_t]`:
    (ε : ℝ)
    (h_cdf_close :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤ ε)
    -- `g ≠ 0`, and the matching-slope time `t' = timeOfSlope ‖g‖₂` is close to `t`.
    (hg_nonzero : (expectedGradient (n := n) (v_t t f)) ≠ 0)
    (ht_shift_small :
      ∀ t' : ℝ, t' = timeOfSlope (slopeNorm (expectedGradient (n := n) (v_t t f))) →
        |t' - t| ≤ min (t / 2) (1 / 2)) :
    ∃ (a : Fin n → ℝ) (b : ℝ),
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        ε +
          ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) *
            |(timeOfSlope (slopeNorm (expectedGradient (n := n) (v_t t f)))) - t| := by
  classical
  -- Step 1: `g = E[∇v]`, `L = ‖g‖`, `t' = timeOfSlope L`, and the unit direction `a = g/L`.
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t f)
  let L : ℝ := slopeNorm (n := n) g
  let t' : ℝ := timeOfSlope L
  have hL_pos : 0 < L := slopeNorm_pos_of_ne_zero (n := n) g hg_nonzero
  have ht'_pos : 0 < t' := timeOfSlope_pos hL_pos
  have hk_t' : k_t t' = L := k_t_timeOfSlope hL_pos

  let a : Fin n → ℝ := slopeUnit (n := n) g
  have ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1 := slopeUnit_sum_sq (n := n) g hg_nonzero

  -- Step 2: the affine CDF equals `P_{t'} 1_B` for a halfspace `B`
  -- (`stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace`).
  -- `⟨g, x⟩ + m = L ⟨a, x⟩ + m = k_t(t') ⟨a, x⟩ + m`
  let m : ℝ := expectedValue (n := n) (v_t t f)
  obtain ⟨b, hB_eq⟩ := stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace (n := n)
    (t := t') ht'_pos a ha_norm m

  have h_aff :
      affineOfExpectedGradient (n := n) (v_t t f) =
        fun x => k_t t' * (∑ i : Fin n, a i * x i) + m := by
    funext x
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hlin : (∑ i : Fin n, x i * g i) = L * (∑ i : Fin n, a i * x i) := by
      simpa [a, slopeUnit, L] using
        sum_mul_div_eq_mul_sum_div (n := n) (x := x) (g := g) (L := L) hL_ne
    simp only [affineOfExpectedGradient, g, m, hlin, hk_t', add_comm]

  have h_cdf_eq_halfspace :
      (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) =
        ornsteinUhlenbeck' n t' (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b}) := by
    simp only [h_aff]
    exact hB_eq

  -- Step 3: the time-shift bound `‖P_{t'} 1_B - P_t 1_B‖ ≤ C |t' - t|`
  have hs_small : |t' - t| ≤ min (t / 2) (1 / 2) := ht_shift_small t' rfl
  have h_timeshift :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b}))
        (ornsteinUhlenbeck' n t' (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b})) ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ *
            ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
              |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) *
          |t' - t| := by
    -- `a ≠ 0`, since `∑ a_i² = 1`
    have ha_ne : a ≠ 0 := by
      intro h_eq
      have : ∑ i : Fin n, (a i) ^ 2 = 0 := by simp [h_eq]
      rw [ha_norm] at this
      norm_num at this
    have h_t'_eq : t' = t + (t' - t) := by ring
    rw [h_t'_eq]
    have h_bound := l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_of_nonzero (n := n)
      a b t (t' - t) ha_ne ht hs_small
    simpa [halfspaceSet] using h_bound

  -- Step 4: the triangle inequality.
  refine ⟨a, b, ?_⟩
  have h_l2_symm :
      l2Dist (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) =
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := by
    simp only [l2Dist, gaussianL2Distance']
    apply congrArg Real.sqrt
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    ring

  have h_tri :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t f)
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
      gaussianL2Distance' n (ornsteinUhlenbeck' n t f)
        (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) +
      gaussianL2Distance' n (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := by
    -- Apply the `L²` triangle inequality for `[0,1]`-bounded functions.
    let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
    have hB_meas : MeasurableSet B := by
      simpa [B] using measurableSet_halfspace_ge' (n := n) a b
    have hPtf_range : ∀ x, 0 ≤ ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x ≤ 1 := by
      intro x
      have hx := hPt_interior x
      exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hPtB_range : ∀ x, 0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator B) x ∧
        ornsteinUhlenbeck' n t (gaussianIndicator B) x ≤ 1 := by
      exact range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) B t
    have hPt'B_range : ∀ x, 0 ≤ ornsteinUhlenbeck' n t' (gaussianIndicator B) x ∧
        ornsteinUhlenbeck' n t' (gaussianIndicator B) x ≤ 1 := by
      exact range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) B t'

    have hPt_meas_int :=
      measurable_integrable_ornsteinUhlenbeck_of_v_t (n := n) f t hPt_interior hv_meas
    have hPt_meas : Measurable (ornsteinUhlenbeck' n t f) := hPt_meas_int.1
    have hPt_int :
        MeasureTheory.Integrable (ornsteinUhlenbeck' n t f) (gaussianPi n) := hPt_meas_int.2
    have hPtB_int :
        MeasureTheory.Integrable (ornsteinUhlenbeck' n t (gaussianIndicator B)) (gaussianPi n) := by
      simpa [gaussianPi] using
        (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) B hB_meas t)
    have hPt'B_int :
        MeasureTheory.Integrable (ornsteinUhlenbeck' n t' (gaussianIndicator B)) (gaussianPi n) := by
      simpa [gaussianPi] using
        (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) B hB_meas t')

    simpa [B] using
      gaussianL2Distance'_triangle_of_range01 (n := n)
        (f := ornsteinUhlenbeck' n t f)
        (g := ornsteinUhlenbeck' n t' (gaussianIndicator B))
        (h := ornsteinUhlenbeck' n t (gaussianIndicator B))
        hPt_int hPt'B_int hPtB_int hPtf_range hPt'B_range hPtB_range

  calc
    gaussianL2Distance' n (ornsteinUhlenbeck' n t f)
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
      ≤ gaussianL2Distance' n (ornsteinUhlenbeck' n t f)
            (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) +
          gaussianL2Distance' n (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := h_tri
    _ = gaussianL2Distance' n (ornsteinUhlenbeck' n t f)
            (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) +
          l2Dist (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := by
          have hset :
              ({y : Fin n → ℝ | ∑ i : Fin n, a i * y i ≥ b} : Set (Fin n → ℝ)) =
                {y : Fin n → ℝ | b ≤ ∑ i : Fin n, a i * y i} := by
            ext y
            simp [ge_iff_le]
          -- First term: rewrite the halfspace at `t'` to `Φ(affine)`.
          have h_first :
              gaussianL2Distance' n (ornsteinUhlenbeck' n t f)
                  (ornsteinUhlenbeck' n t' (gaussianIndicator {y : Fin n → ℝ | b ≤ ∑ i : Fin n, a i * y i})) =
                gaussianL2Distance' n (ornsteinUhlenbeck' n t f)
                  (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) := by
            have :
                ornsteinUhlenbeck' n t' (gaussianIndicator {y : Fin n → ℝ | b ≤ ∑ i : Fin n, a i * y i}) =
                  ornsteinUhlenbeck' n t' (gaussianIndicator {y : Fin n → ℝ | ∑ i : Fin n, a i * y i ≥ b}) := by
              simp
            have hPt' :
                ornsteinUhlenbeck' n t' (gaussianIndicator {y : Fin n → ℝ | b ≤ ∑ i : Fin n, a i * y i}) =
                  fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x) := by
              funext x
              have hx := congrArg (fun F => F x) h_cdf_eq_halfspace.symm
              simpa [hset] using hx
            simp [gaussianL2Distance', hPt']
          -- Second term: rewrite `gaussianL2Distance'` as `l2Dist`.
          have h_second :
              gaussianL2Distance' n (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
                  (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) =
                l2Dist (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
                  (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := by
            simp [l2Dist]
          simp [h_first, h_second]
    _ ≤ ε +
          ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) *
            |t' - t| := by
          refine add_le_add h_cdf_close ?_
          simpa [h_l2_symm] using h_timeshift
    _ = ε +
          ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) *
            |(timeOfSlope (slopeNorm (expectedGradient (n := n) (v_t t f)))) - t| := by
          simp [t', g, L]


end
end Gaussian.RobustBorell
