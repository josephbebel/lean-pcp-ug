import Gaussian.RobustBorell.PerLevel.Approximation.ThresholdDistance
import Gaussian.RobustBorell.PerLevel.Approximation.Concrete
import Gaussian.RobustBorell.PerLevel.Approximation.MeanMatching
import Gaussian.Perimeter.Approximation.Superlevel
import Gaussian.Perimeter.Approximation.HalfspaceSets

/-!
# Concrete approximant inequality (strict superlevels, smooth-step approximants)

This file proves the concrete “approximant inequality” used in the Section 6 GMT/per-level
pipeline:

* Start with smooth-step approximants `v_k := superlevelApprox u t k` to the strict indicator
  `1_{u > t}`.
* Compare them to smooth-step halfspace approximants `w_k := halfspaceApprox a b k` for a strict
  halfspace `{⟨a,x⟩ > b}`.
* Use the threshold-extraction splitting lemma
  `BV.gaussianMeasure'_symmDiff_thresholdSet_le_eight_mul_integral_sq_split`
  to reduce set-level symmDiff to `L²` errors.

The output is a quantitative set-level bound with an explicit `L²` error term for the halfspace
approximant; this is the exact “concrete approximant inequality” needed before taking limits.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

noncomputable section

namespace BV

/-! ## Halfspace smooth-step L² convergence (strict halfspace) -/

lemma tendsto_integral_sq_halfspaceApprox_sub_indicator_strict (a : Fin n → ℝ) (b : ℝ) :
    Tendsto
        (fun k : ℕ =>
          ∫ x : Rn(n),
            (halfspaceApprox (n := n) a b k x -
                gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
            ∂gaussianPi n)
        atTop (nhds (0 : ℝ)) := by
  -- Direct dominated convergence (the integrand is bounded by `1`).
  classical
  let μ : MeasureTheory.Measure (Rn(n)) := gaussianPi n
  let H : Set (Rn(n)) := {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}
  have hmeasF :
      ∀ k : ℕ,
        MeasureTheory.AEStronglyMeasurable
          (fun x : Rn(n) =>
            (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2) μ := by
    intro k
    have hmeas1 : Measurable (halfspaceApprox (n := n) a b k) :=
      halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)
    have hmeas2 : Measurable (gaussianIndicator (n := n) H) := by
      classical
      have hcont : Continuous fun x : Rn(n) => (∑ i : Fin n, a i * x i) := by
        classical
        simpa using
          (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
            (fun i _ => (continuous_const.mul (continuous_apply i))))
      have hHmeas : MeasurableSet H := by
        -- `H = {x | b < sum}`
        simpa [H, gt_iff_lt] using (isOpen_lt continuous_const hcont).measurableSet
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite hHmeas measurable_const measurable_const
    exact ((hmeas1.sub hmeas2).pow_const 2).aestronglyMeasurable
  have hbound :
      ∀ᶠ k : ℕ in atTop, ∀ᵐ x ∂μ,
        ‖(halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2‖ ≤
          (fun _x : Rn(n) => (1 : ℝ)) x := by
    refine Filter.Eventually.of_forall ?_
    intro k
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx0 : 0 ≤ halfspaceApprox (n := n) a b k x :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
    have hx1 : halfspaceApprox (n := n) a b k x ≤ 1 :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
    have hsq :
        (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2 ≤ 1 :=
      sq_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) H x ⟨hx0, hx1⟩
    have hnonneg : 0 ≤ (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2 :=
      sq_nonneg _
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
  have hbound_int : MeasureTheory.Integrable (fun _x : Rn(n) => (1 : ℝ)) μ := by
    simp [μ]
  have hlim :
      ∀ᵐ x : Rn(n) ∂μ,
        Tendsto
            (fun k : ℕ =>
              (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2)
            atTop (nhds (0 : ℝ)) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have ht : Tendsto (fun k : ℕ => halfspaceApprox (n := n) a b k x) atTop
        (nhds (gaussianIndicator (n := n) H x)) :=
      tendsto_halfspaceApprox_pointwise_indicator_strict (n := n) (a := a) (b := b) x
    have hcont : Continuous fun y : ℝ => (y - gaussianIndicator (n := n) H x) ^ 2 := by
      exact (continuous_id.sub continuous_const).pow 2
    have ht' : Tendsto (fun k : ℕ => (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2)
        atTop (nhds ((gaussianIndicator (n := n) H x - gaussianIndicator (n := n) H x) ^ 2)) :=
      (hcont.tendsto _).comp ht
    simpa using ht'
  have htend :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (bound := fun _x : Rn(n) => (1 : ℝ))
      (F := fun k x =>
        (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2)
      (f := fun _x : Rn(n) => (0 : ℝ))
      (hF_meas := Filter.Eventually.of_forall hmeasF)
      (h_bound := hbound)
      (bound_integrable := hbound_int)
      (h_lim := by simpa using hlim)
  simpa [μ] using htend

/-! ## The concrete approximant inequality -/

/--
Concrete approximant inequality for strict-superlevel smooth-step approximants:
reduce `γ({v_k ≥ 1/2} △ H)` to an `L²` term `∫ (v_k - w_k)^2` plus the halfspace-approximation
error `∫ (w_k - 1_H)^2`.

This lemma is the “finite-k” inequality used before passing to limits.
-/
theorem gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : ρ < 1)
    (energy : ℝ)
    (hL2 :
      (∫ x : Rn(n),
          (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2
          ∂gaussianPi n) ≤
        (1 / (1 - ρ)) * energy) :
    gaussianMeasure' n
        (symmDiff (superlevelApproxSet (n := n) u t k)
          {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
      (8 / (1 - ρ)) * energy +
        8 *
          (∫ x : Rn(n),
            (halfspaceApprox (n := n) a b k x -
                gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
            ∂gaussianPi n) := by
  classical
  let H : Set (Rn(n)) := {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}
  have hu_meas : Measurable u := hu_smooth.continuous.measurable
  have hv_meas : Measurable (superlevelApprox (n := n) u t k) :=
    superlevelApprox_measurable (n := n) (u := u) (t := t) (k := k) hu_smooth
  have hw_meas : Measurable (halfspaceApprox (n := n) a b k) :=
    halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)
  have hv01 : ∀ x, superlevelApprox (n := n) u t k x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    simpa using superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x
  have hw01 : ∀ x, halfspaceApprox (n := n) a b k x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    simpa using halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x
  -- Apply the threshold-extraction splitting lemma with `A = H`, `v = superlevelApprox`, `w = halfspaceApprox`.
  have hsplit :=
    gaussianMeasure'_symmDiff_thresholdSet_le_eight_mul_integral_sq_split (n := n)
      (A := H) (v := superlevelApprox (n := n) u t k) (w := halfspaceApprox (n := n) a b k)
      (hA := by
        -- strict halfspace is open
        have hcont : Continuous fun x : Rn(n) => (∑ i : Fin n, a i * x i) := by
          classical
          simpa using
            (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
              (fun i _ => (continuous_const.mul (continuous_apply i))))
        -- `{x | (∑ i, a i * x i) > b}` is `{x | b < (∑ i, a i * x i)}`.
        simpa [H, gt_iff_lt] using (isOpen_lt continuous_const hcont).measurableSet)
      (hv := hv_meas) (hw := hw_meas)
      (hv01 := hv01) (hw01 := hw01)
  -- Rewrite `thresholdSet` as `superlevelApproxSet`.
  -- Then substitute the `L²` bound for the first term.
  have h1mρ : (1 - ρ) ≠ 0 := by linarith
  have hscale : 8 * (∫ x : Rn(n),
        (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2 ∂gaussianPi n) ≤
      (8 / (1 - ρ)) * energy := by
    have hnonneg : 0 ≤ (8 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_left hL2 hnonneg
    -- normalize constants
    -- `8 * ((1/(1-ρ))*E) = (8/(1-ρ))*E`.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  -- finish
  have :
      gaussianMeasure' n (symmDiff (superlevelApproxSet (n := n) u t k) H) ≤
        8 * (∫ x : Rn(n),
          (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2 ∂gaussianPi n) +
        8 * (∫ x : Rn(n),
          (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2 ∂gaussianPi n) := by
    simpa [superlevelApproxSet, GaussianThreshold.thresholdSet, H] using hsplit
  have h2 :
      8 * (∫ x : Rn(n),
          (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2 ∂gaussianPi n) +
        8 * (∫ x : Rn(n),
          (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2 ∂gaussianPi n) ≤
      (8 / (1 - ρ)) * energy +
        8 * (∫ x : Rn(n),
          (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2 ∂gaussianPi n) := by
    linarith [hscale]
  have hfinal : gaussianMeasure' n (symmDiff (superlevelApproxSet (n := n) u t k) H) ≤
      (8 / (1 - ρ)) * energy +
        8 *
          (∫ x : Rn(n),
            (halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x) ^ 2
            ∂gaussianPi n) :=
    le_trans this h2
  simpa [H] using hfinal

/-!
## Concrete approximant inequality via correlated Poincaré (`borell.tex`, Lemma 2-funcs-poincare)

This is the same finite-`k` inequality as
`gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le`, but with the `L²` bound
discharged from the correlated Poincaré inequality in `SetLevelPoincareFromGMTPaperL2.lean`.
-/

theorem gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le_of_gradDiffEnergy
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hv_L2 : MeasureTheory.MemLp (superlevelApprox (n := n) u t k) 2 (gaussianPi n))
    (hw_L2 : MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) u t k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hmean :
      expectedValue (n := n) (superlevelApprox (n := n) u t k) =
        expectedValue (n := n) (halfspaceApprox (n := n) a b k)) :
    gaussianMeasure' n
        (symmDiff (superlevelApproxSet (n := n) u t k)
          {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
      (8 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) u t k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) +
        8 *
          (∫ x : Rn(n),
            (halfspaceApprox (n := n) a b k x -
                gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
            ∂gaussianPi n) := by
  have hρ' : ρ < 1 := hρ.2
  -- `L²` control from correlated Poincaré.
  have hL2_ev :
      expectedValue (n := n)
          (fun x => (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) u t k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) :=
    l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
      (n := n) (u := u) (t := t) (k := k) (a := a) (b := b) (ρ := ρ) (hρ := hρ)
      (hu_smooth := hu_smooth) (hu_grad_growth := hu_grad_growth)
      (hv_L2 := hv_L2) (hw_L2 := hw_L2) (hgradv_L2 := hgradv_L2) (hgradw_L2 := hgradw_L2)
      (hmean := hmean)
  have hL2 :
      (∫ x : Rn(n),
          (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2
          ∂gaussianPi n) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) u t k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) := by
    simpa [expectedValue, gaussianMean] using hL2_ev
  -- Plug into the concrete approximant inequality.
  simpa using
    (gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le (n := n)
      (u := u) (t := t) (k := k) (hu_smooth := hu_smooth)
      (a := a) (b := b) (ρ := ρ) (hρ := hρ')
      (energy := gaussianExpectation ρ (fun x y => ∑ i,
        (gradient' (superlevelApprox (n := n) u t k) x i -
          gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2))
      (hL2 := hL2))

/--
Mean-matched variant of the concrete approximant inequality:
choose a threshold `b` so that the Gaussian means of `superlevelApprox u t k` and
`halfspaceApprox a b k` coincide, then apply the correlated Poincaré bound.

This removes the ad hoc `hmean` input from the finite-`k` inequality, at the cost of producing
`b` existentially.
-/
theorem exists_b_gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le_of_gradDiffEnergy_meanMatched
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (a : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hv_L2 : MeasureTheory.MemLp (superlevelApprox (n := n) u t k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) u t k) x i) 2 (gaussianPi n))
    (hm0 : 0 < expectedValue (n := n) (superlevelApprox (n := n) u t k))
    (hm1 : expectedValue (n := n) (superlevelApprox (n := n) u t k) < 1) :
    ∃ b : ℝ,
      gaussianMeasure' n
          (symmDiff (superlevelApproxSet (n := n) u t k)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
        (8 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i,
              (gradient' (superlevelApprox (n := n) u t k) x i -
                gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) +
          8 *
            (∫ x : Rn(n),
              (halfspaceApprox (n := n) a b k x -
                  gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
              ∂gaussianPi n) := by
  -- Apply the mean-matching construction and the `L²` Poincaré bound.
  set m : ℝ := expectedValue (n := n) (superlevelApprox (n := n) u t k)
  have hm : expectedValue (n := n) (superlevelApprox (n := n) u t k) = m := by
    simp [m]
  rcases exists_b_l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
      (n := n) (u := u) (t := t) (k := k) (a := a) (ρ := ρ) (hρ := hρ)
      (hu_smooth := hu_smooth) (hu_grad_growth := hu_grad_growth)
      (hv_L2 := hv_L2) (hgradv_L2 := hgradv_L2)
      (m := m) (hm0 := by simpa [m] using hm0) (hm1 := by simpa [m] using hm1)
      (hm := hm) with ⟨b, hbmean, hL2_ev⟩
  have hL2 :
      (∫ x : Rn(n),
          (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2
          ∂gaussianPi n) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) u t k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) := by
    simpa [expectedValue, gaussianMean] using hL2_ev
  -- Plug into the concrete approximant inequality.
  have hρ' : ρ < 1 := hρ.2
  have hmain :=
    gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le (n := n)
      (u := u) (t := t) (k := k) (hu_smooth := hu_smooth)
      (a := a) (b := b) (ρ := ρ) (hρ := hρ')
      (energy := gaussianExpectation ρ (fun x y => ∑ i,
        (gradient' (superlevelApprox (n := n) u t k) x i -
          gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2))
      (hL2 := hL2)
  exact ⟨b, by simpa using hmain⟩

theorem eventually_integral_sq_halfspaceApprox_sub_indicator_strict_le
    (a : Fin n → ℝ) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (∫ x : Rn(n),
          (halfspaceApprox (n := n) a b k x -
              gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
          ∂gaussianPi n) ≤ ε := by
  have htend := tendsto_integral_sq_halfspaceApprox_sub_indicator_strict (n := n) a b
  have hmem : Set.Iio ε ∈ nhds (0 : ℝ) := Iio_mem_nhds hε
  -- `htend` gives eventual strict inequality `< ε`, then we weaken to `≤ ε`.
  have hev : ∀ᶠ k : ℕ in atTop,
      (∫ x : Rn(n),
          (halfspaceApprox (n := n) a b k x -
              gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
          ∂gaussianPi n) < ε := by
    simpa [Filter.eventually_map] using (htend hmem)
  exact hev.mono (fun _ hk => le_of_lt hk)

theorem eventually_gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le
    (u : Rn(n) → ℝ) (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : ρ < 1)
    (energy : ℝ)
    (hL2 :
      ∀ k : ℕ,
        (∫ x : Rn(n),
            (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2
            ∂gaussianPi n) ≤
          (1 / (1 - ρ)) * energy)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      gaussianMeasure' n
          (symmDiff (superlevelApproxSet (n := n) u t k)
            {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}) ≤
        (8 / (1 - ρ)) * energy + ε := by
  classical
  -- Use the finite-`k` inequality, then drive the halfspace `L²` error to `0`.
  have hev_half :
      ∀ᶠ k : ℕ in atTop,
        8 *
            (∫ x : Rn(n),
              (halfspaceApprox (n := n) a b k x -
                  gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
              ∂gaussianPi n) ≤ ε := by
    -- First make the integral `≤ ε/8`.
    have hε8 : 0 < ε / 8 := by nlinarith
    have hev :=
      eventually_integral_sq_halfspaceApprox_sub_indicator_strict_le (n := n) a b (ε := ε / 8) hε8
    refine hev.mono ?_
    intro k hk
    have h8 : (0 : ℝ) ≤ 8 := by norm_num
    have hmul : (8 : ℝ) *
          (∫ x : Rn(n),
            (halfspaceApprox (n := n) a b k x -
                gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
            ∂gaussianPi n) ≤ (8 : ℝ) * (ε / 8) :=
      mul_le_mul_of_nonneg_left hk h8
    have hεdiv : (8 : ℝ) * (ε / 8) = ε := by
      have : (8 : ℝ) ≠ 0 := by norm_num
      field_simp [this]
    simpa [hεdiv, mul_assoc] using hmul
  filter_upwards [hev_half] with k hk_half
  have hk_main :=
    gaussianMeasure'_symmDiff_superlevelApproxSet_halfspace_strict_le
      (n := n) (u := u) (t := t) (k := k) (hu_smooth := hu_smooth)
      (a := a) (b := b) (ρ := ρ) (hρ := hρ) (energy := energy) (hL2 := hL2 k)
  have hk' :
      (8 / (1 - ρ)) * energy +
          8 *
            (∫ x : Rn(n),
              (halfspaceApprox (n := n) a b k x -
                  gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x) ^ 2
              ∂gaussianPi n) ≤
        (8 / (1 - ρ)) * energy + ε := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (add_le_add_left hk_half ((8 / (1 - ρ)) * energy))
  exact le_trans hk_main hk'

end BV

end

end Gaussian
