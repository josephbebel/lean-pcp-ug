import Gaussian.Halfspace.MassTransportBound

/-!
# Crossflow algebra for the time-reversal step

The algebra behind the time-reversal proposition of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*, which bounds `γ(A △ B)` by the `L¹` distance `δ` of the smoothed indicators.
Given the mass-transport bounds for the two parts `1_{A∖B}` and `1_{B∖A}` of `1_A - 1_B`, with
total mass `S`, the quantity `S - 2 E[min]` is at least `min(c S²/D, S/8)`
(`crossflow_bound_full_cases`, `crossflow_lower_bound_of_min_bound`), and such a bound inverts to
`S ≤ 8 max(δ, √D √δ)` (`crossflow_inversion`). The file also expresses symmetric-difference
measure and the `L¹` distance of smoothed indicators through Gaussian means.
-/

open Finset

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- If `δ_min ≤ max (S/2 - c S²/D) (3S/8)`, then `S - 2 δ_min ≥ min (2c S²/D) (S/4)`. -/
lemma crossflow_deficit_bound {S δ_min c D : ℝ}
    (h_min_bound : δ_min ≤ max ((1/2) * S - c * S^2 / D) ((3/8) * S)) :
    S - 2 * δ_min ≥ min (2 * c * S^2 / D) (S / 4) := by
  rcases le_max_iff.mp h_min_bound with h_deficit | h_linear
  · -- deficit case: `δ_min ≤ S/2 - c S²/D`, so `S - 2 δ_min ≥ 2c S²/D`
    have h1 : S - 2 * δ_min ≥ S - 2 * ((1/2) * S - c * S^2 / D) := by linarith
    have h2 : S - 2 * ((1/2) * S - c * S^2 / D) = 2 * c * S^2 / D := by ring
    rw [h2] at h1
    calc min (2 * c * S^2 / D) (S / 4) ≤ 2 * c * S^2 / D := min_le_left _ _
      _ ≤ S - 2 * δ_min := h1
  · -- linear case: `δ_min ≤ (3/8) S`, so `S - 2 δ_min ≥ S/4`
    have h1 : S - 2 * δ_min ≥ S - 2 * ((3/8) * S) := by linarith
    have h2 : S - 2 * ((3/8) * S) = S / 4 := by ring
    rw [h2] at h1
    calc min (2 * c * S^2 / D) (S / 4) ≤ S / 4 := min_le_right _ _
      _ ≤ S - 2 * δ_min := h1

/-- The four-case crossflow bound. Let `E_f, E_g ≥ 0`, `S = E_f + E_g`, `c, D > 0`, and
`bound_f = max (E_f/2 - c E_f²/D) (3E_f/8)`, `bound_g = max (E_g/2 - c E_g²/D) (3E_g/8)` (the
mass-transport bounds for the parts of `1_A - 1_B` supported on `Bᶜ` and on `B`). If
`E_min ≤ bound_f + bound_g`, then `S - 2 E_min ≥ min ((c/2) S²/D) (S/8)`.

The proof splits on which term attains each maximum:

* both linear: `E_min ≤ 3S/8`, so `S - 2 E_min ≥ S/4`;
* both quadratic: `E_f² + E_g² ≥ S²/2` gives `E_min ≤ S/2 - c S²/(2D)`, so
  `S - 2 E_min ≥ c S²/D`;
* mixed (`f` linear, `g` quadratic, and symmetrically): `S - 2 E_min ≥ E_f/4 + 2c E_g²/D`,
  which is at least `S/8` if `E_f ≥ S/2` and at least `(c/2) S²/D` otherwise. -/
lemma crossflow_bound_full_cases {E_f E_g c D : ℝ}
    (hEf_nonneg : 0 ≤ E_f) (hEg_nonneg : 0 ≤ E_g)
    (hD_pos : 0 < D) (hc_pos : 0 < c) :
    let S := E_f + E_g
    let bound_f := max ((1/2) * E_f - c * E_f^2 / D) ((3/8) * E_f)
    let bound_g := max ((1/2) * E_g - c * E_g^2 / D) ((3/8) * E_g)
    ∀ E_min, E_min ≤ bound_f + bound_g →
      S - 2 * E_min ≥ min ((c/2) * S^2 / D) (S / 8) := by
  intro S bound_f bound_g E_min h_bound

  rcases le_or_gt ((1/2) * E_f - c * E_f^2 / D) ((3/8) * E_f) with hf_linear | hf_deficit
  · -- `f` linear: `bound_f = (3/8) E_f`
    have hbf : bound_f = (3/8) * E_f := max_eq_right hf_linear
    rcases le_or_gt ((1/2) * E_g - c * E_g^2 / D) ((3/8) * E_g) with hg_linear | hg_deficit
    · -- both linear
      have hbg : bound_g = (3/8) * E_g := max_eq_right hg_linear
      have hE_min_bound : E_min ≤ (3/8) * S := by
        calc E_min ≤ bound_f + bound_g := h_bound
          _ = (3/8) * E_f + (3/8) * E_g := by rw [hbf, hbg]
          _ = (3/8) * S := by ring
      have hδ : S - 2 * E_min ≥ S / 4 := by linarith
      calc min ((c/2) * S^2 / D) (S / 8) ≤ S / 8 := min_le_right _ _
        _ ≤ S / 4 := by linarith
        _ ≤ S - 2 * E_min := hδ

    · -- `f` linear, `g` deficit
      have hbf' : bound_f = (3/8) * E_f := hbf
      have hbg : bound_g = (1/2) * E_g - c * E_g^2 / D := max_eq_left (le_of_lt hg_deficit)
      have hE_min_bound : E_min ≤ (3/8) * E_f + ((1/2) * E_g - c * E_g^2 / D) := by
        calc E_min ≤ bound_f + bound_g := h_bound
          _ ≤ (3/8) * E_f + ((1/2) * E_g - c * E_g^2 / D) := by rw [hbg]; linarith [hbf']
      -- `δ ≥ E_f/4 + 2c E_g²/D`
      have hδ_form : S - 2 * E_min ≥ (1/4) * E_f + 2 * c * E_g^2 / D := by
        have h1 : S - 2 * E_min ≥ S - 2 * ((3/8) * E_f + ((1/2) * E_g - c * E_g^2 / D)) := by linarith
        have h2 : S - 2 * ((3/8) * E_f + ((1/2) * E_g - c * E_g^2 / D)) = (1/4) * E_f + 2 * c * E_g^2 / D := by
          simp only [S]; ring
        linarith

      by_cases hcase : E_f ≥ S / 2
      · -- subcase `E_f ≥ S/2`: `δ ≥ S/8`
        have hδ : S - 2 * E_min ≥ S / 8 := by
          have h1 : (1/4) * E_f ≥ (1/4) * (S / 2) := by linarith
          have h2 : (1/4) * (S / 2) = S / 8 := by ring
          have h3 : 2 * c * E_g^2 / D ≥ 0 := by positivity
          linarith
        calc min ((c/2) * S^2 / D) (S / 8) ≤ S / 8 := min_le_right _ _
          _ ≤ S - 2 * E_min := hδ

      · -- subcase `E_f < S/2`: then `E_g > S/2` and `δ ≥ (c/2) S²/D`
        push Not at hcase
        have hEg_large : E_g > S / 2 := by simp only [S] at hcase ⊢; linarith
        have hδ : S - 2 * E_min > (c/2) * S^2 / D := by
          have h1 : 2 * c * E_g^2 / D > 2 * c * (S/2)^2 / D := by
            have hEg_sq : E_g^2 > (S/2)^2 := sq_lt_sq' (by linarith) hEg_large
            have : 2 * c * E_g^2 > 2 * c * (S/2)^2 := by nlinarith
            exact div_lt_div_of_pos_right this hD_pos
          have h2 : 2 * c * (S/2)^2 / D = (c/2) * S^2 / D := by ring
          have h3 : (1/4) * E_f ≥ 0 := by linarith
          linarith
        have hfinal : S - 2 * E_min ≥ min ((c/2) * S^2 / D) (S / 8) := by
          have h1 : min ((c/2) * S^2 / D) (S / 8) ≤ (c/2) * S^2 / D := min_le_left _ _
          linarith
        exact hfinal

  · -- `f` deficit: `bound_f = E_f/2 - c E_f²/D`
    have hbf : bound_f = (1/2) * E_f - c * E_f^2 / D := max_eq_left (le_of_lt hf_deficit)
    rcases le_or_gt ((1/2) * E_g - c * E_g^2 / D) ((3/8) * E_g) with hg_linear | hg_deficit
    · -- `f` deficit, `g` linear (symmetric to the previous case)
      have hbf' : bound_f = (1/2) * E_f - c * E_f^2 / D := hbf
      have hbg : bound_g = (3/8) * E_g := max_eq_right hg_linear
      have hE_min_bound : E_min ≤ ((1/2) * E_f - c * E_f^2 / D) + (3/8) * E_g := by
        calc E_min ≤ bound_f + bound_g := h_bound
          _ = ((1/2) * E_f - c * E_f^2 / D) + (3/8) * E_g := by rw [hbf', hbg]
      -- `δ ≥ 2c E_f²/D + E_g/4`
      have hδ_form : S - 2 * E_min ≥ 2 * c * E_f^2 / D + (1/4) * E_g := by
        have h1 : S - 2 * E_min ≥ S - 2 * (((1/2) * E_f - c * E_f^2 / D) + (3/8) * E_g) := by linarith
        have h2 : S - 2 * (((1/2) * E_f - c * E_f^2 / D) + (3/8) * E_g) = 2 * c * E_f^2 / D + (1/4) * E_g := by
          simp only [S]; ring
        linarith

      by_cases hcase : E_g ≥ S / 2
      · -- subcase `E_g ≥ S/2`: `δ ≥ S/8`
        have hδ : S - 2 * E_min ≥ S / 8 := by
          have h1 : (1/4) * E_g ≥ (1/4) * (S / 2) := by linarith
          have h2 : (1/4) * (S / 2) = S / 8 := by ring
          have h3 : 2 * c * E_f^2 / D ≥ 0 := by positivity
          linarith
        calc min ((c/2) * S^2 / D) (S / 8) ≤ S / 8 := min_le_right _ _
          _ ≤ S - 2 * E_min := hδ

      · -- subcase `E_g < S/2`: then `E_f > S/2` and `δ ≥ (c/2) S²/D`
        push Not at hcase
        have hEf_large : E_f > S / 2 := by simp only [S] at hcase ⊢; linarith
        have hδ : S - 2 * E_min > (c/2) * S^2 / D := by
          have h1 : 2 * c * E_f^2 / D > 2 * c * (S/2)^2 / D := by
            have hEf_sq : E_f^2 > (S/2)^2 := sq_lt_sq' (by linarith) hEf_large
            have : 2 * c * E_f^2 > 2 * c * (S/2)^2 := by nlinarith
            exact div_lt_div_of_pos_right this hD_pos
          have h2 : 2 * c * (S/2)^2 / D = (c/2) * S^2 / D := by ring
          have h3 : (1/4) * E_g ≥ 0 := by linarith
          linarith
        have hfinal : S - 2 * E_min ≥ min ((c/2) * S^2 / D) (S / 8) := by
          have h1 : min ((c/2) * S^2 / D) (S / 8) ≤ (c/2) * S^2 / D := min_le_left _ _
          linarith
        exact hfinal

    · -- both deficit
      have hbg : bound_g = (1/2) * E_g - c * E_g^2 / D := max_eq_left (le_of_lt hg_deficit)
      have hE_min_bound : E_min ≤ ((1/2) * E_f - c * E_f^2 / D) + ((1/2) * E_g - c * E_g^2 / D) := by
        calc E_min ≤ bound_f + bound_g := h_bound
          _ = _ := by rw [hbf, hbg]
      have hE_min_bound' : E_min ≤ (1/2) * S - c * (E_f^2 + E_g^2) / D := by
        simp only [S] at hE_min_bound ⊢
        have h_add : (1/2) * E_f - c * E_f^2 / D + ((1/2) * E_g - c * E_g^2 / D) =
                     (1/2) * (E_f + E_g) - c * (E_f^2 + E_g^2) / D := by ring
        linarith
      -- `E_f² + E_g² ≥ S²/2`
      have h_sq : E_f^2 + E_g^2 ≥ S^2 / 2 := sum_sq_ge_half_sum_sq E_f E_g
      have hE_min_bound'' : E_min ≤ (1/2) * S - (c/2) * S^2 / D := by
        have h1 : c * (E_f^2 + E_g^2) / D ≥ c * (S^2 / 2) / D := by
          apply div_le_div_of_le_of_pos _ hD_pos
          nlinarith [h_sq]
        have h2 : c * (S^2 / 2) / D = (c/2) * S^2 / D := by ring
        linarith
      have hδ : S - 2 * E_min ≥ c * S^2 / D := by
        have h1 : S - 2 * E_min ≥ S - 2 * ((1/2) * S - (c/2) * S^2 / D) := by linarith
        have h2 : S - 2 * ((1/2) * S - (c/2) * S^2 / D) = c * S^2 / D := by ring
        linarith
      have h_half_le : (c/2) * S^2 / D ≤ c * S^2 / D := by
        have h1 : c / 2 ≤ c := by linarith
        have h2 : 0 ≤ S^2 / D := div_nonneg (sq_nonneg S) (le_of_lt hD_pos)
        calc (c/2) * S^2 / D = (c/2) * (S^2 / D) := by ring
          _ ≤ c * (S^2 / D) := mul_le_mul_of_nonneg_right h1 h2
          _ = c * S^2 / D := by ring
      calc min ((c/2) * S^2 / D) (S / 8) ≤ (c/2) * S^2 / D := min_le_left _ _
        _ ≤ c * S^2 / D := h_half_le
        _ ≤ S - 2 * E_min := hδ

/-- `γ(A △ B) = E[1_{A∖B}] + E[1_{B∖A}]` for measurable `A, B`. -/
lemma symmDiff_measure_eq_gaussianMean (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gaussianMeasure' n (symmDiff A B) =
    gaussianMean n (gaussianIndicator (A \ B)) + gaussianMean n (gaussianIndicator (B \ A)) := by
  rw [symmDiff_measure_eq_sum A B hA hB]
  -- `γ(S)` is the Gaussian mean of the indicator `1_S`
  simp only [gaussianMeasure', gaussianMean, gaussianIndicator]
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hAB_meas : MeasurableSet (A \ B) := hA.diff hB
  have hBA_meas : MeasurableSet (B \ A) := hB.diff hA
  have h1 : (γn (A \ B)).toReal = ∫ x, (if x ∈ (A \ B) then (1 : ℝ) else 0) ∂γn := by
    have : (γn (A \ B)).toReal = γn.real (A \ B) := rfl
    rw [this, ← MeasureTheory.integral_indicator_one hAB_meas]
    congr 1; ext x; simp only [Set.indicator]; split_ifs <;> rfl
  have h2 : (γn (B \ A)).toReal = ∫ x, (if x ∈ (B \ A) then (1 : ℝ) else 0) ∂γn := by
    have : (γn (B \ A)).toReal = γn.real (B \ A) := rfl
    rw [this, ← MeasureTheory.integral_indicator_one hBA_meas]
    congr 1; ext x; simp only [Set.indicator]; split_ifs <;> rfl
  rw [h1, h2]
  rw [_root_.gaussianMean, _root_.gaussianMean]
  simp [γn, setIndicator']

/-- `‖P_t 1_A - P_t 1_B‖₁ = ‖P_t 1_{A∖B} - P_t 1_{B∖A}‖₁`, from the pointwise identity
`ornsteinUhlenbeck_indicator_diff`. -/
lemma l1Dist_ornsteinUhlenbeck_indicators (A B : Set (Fin n → ℝ)) (t : ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
           (ornsteinUhlenbeck' n t (gaussianIndicator B)) =
    l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (A \ B)))
           (ornsteinUhlenbeck' n t (gaussianIndicator (B \ A))) := by
  simp only [l1Dist, gaussianL1Distance']
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [ornsteinUhlenbeck_indicator_diff A B t x hA hB]

/-- Inversion of the crossflow bound: if `δ ≥ min (c S²/D) (S/8)` with `c ≥ 1/64`, `D > 0` and
`S, δ ≥ 0`, then `S ≤ 8 max(δ, √D √δ)`.

If `c S²/D ≤ S/8`, then `S² ≤ D δ / c ≤ 64 D δ`, so `S ≤ 8 √D √δ`; otherwise `δ ≥ S/8`. -/
lemma crossflow_inversion (δ S D c : ℝ) (hc : 0 < c) (hS : 0 ≤ S) (hD : 0 < D) (hδ : 0 ≤ δ)
    (h : δ ≥ min (c * S^2 / D) (S / 8))
    (hc_bound : c ≥ 1/64) :
    S ≤ 8 * max δ (Real.sqrt D * Real.sqrt δ) := by
  by_cases hcase : c * S^2 / D ≤ S / 8
  · -- quadratic regime: the minimum is `c S²/D`
    have hmin : min (c * S^2 / D) (S / 8) = c * S^2 / D := min_eq_left hcase
    rw [hmin] at h
    -- `δ ≥ c S²/D` gives `S² ≤ D δ / c`
    have h1 : S^2 ≤ D * δ / c := by
      rw [le_div_iff₀ hc]
      have h' : c * S^2 / D ≤ δ := h
      rw [div_le_iff₀ hD] at h'
      linarith
    -- `c ≥ 1/64`, so `D/c ≤ 64 D`
    have h2 : D / c ≤ 64 * D := by
      rw [div_le_iff₀ hc]
      have hD_nonneg : 0 ≤ D := le_of_lt hD
      nlinarith [hc_bound, hD_nonneg]
    -- `S² ≤ 64 D δ`, hence `S ≤ 8 √(D δ) = 8 √D √δ`
    have h3 : S^2 ≤ 64 * D * δ := by
      calc S^2 ≤ D * δ / c := h1
        _ = D / c * δ := by ring
        _ ≤ 64 * D * δ := by nlinarith
    have h_nonneg : 0 ≤ 64 * D * δ := by nlinarith
    have h4 : S ≤ 8 * Real.sqrt D * Real.sqrt δ := by
      have h4a : S ≤ Real.sqrt (64 * D * δ) := by
        rw [Real.le_sqrt hS h_nonneg]
        exact h3
      have h4b : Real.sqrt (64 * D * δ) = 8 * Real.sqrt D * Real.sqrt δ := by
        have : 64 * D * δ = 64 * (D * δ) := by ring
        rw [this, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64)]
        have : Real.sqrt 64 = 8 := by norm_num
        rw [this, Real.sqrt_mul (le_of_lt hD)]
        ring
      linarith [h4a, h4b.symm ▸ h4a]
    -- `8 √D √δ ≤ 8 max(δ, √D √δ)`
    have h5 : Real.sqrt D * Real.sqrt δ ≤ max δ (Real.sqrt D * Real.sqrt δ) := le_max_right _ _
    calc S ≤ 8 * Real.sqrt D * Real.sqrt δ := h4
      _ = 8 * (Real.sqrt D * Real.sqrt δ) := by ring
      _ ≤ 8 * max δ (Real.sqrt D * Real.sqrt δ) := by nlinarith [h5]
  · -- linear regime: the minimum is `S/8`
    push Not at hcase
    have hmin : min (c * S^2 / D) (S / 8) = S / 8 := min_eq_right (le_of_lt hcase)
    rw [hmin] at h
    have h1 : S ≤ 8 * δ := by linarith
    have h2 : δ ≤ max δ (Real.sqrt D * Real.sqrt δ) := le_max_left _ _
    calc S ≤ 8 * δ := h1
      _ ≤ 8 * max δ (Real.sqrt D * Real.sqrt δ) := by nlinarith [h2]

/-- If `m ≤ max (E_f/2 - c₁ E_f²/D) (3E_f/8) + max (E_g/2 - c₂ E_g²/D) (3E_g/8)` with
`E_f, E_g ≥ 0`, `D > 0` and `c₁, c₂ ≥ 1/32`, then there is `c ≥ 1/64` (namely
`min c₁ c₂ / 2`) with `S - 2m ≥ min (c S²/D) (S/8)`, where `S = E_f + E_g`. -/
lemma crossflow_lower_bound_of_min_bound
    {E_f E_g D c₁ c₂ m : ℝ}
    (hE_f_nonneg : 0 ≤ E_f) (hE_g_nonneg : 0 ≤ E_g)
    (hD_pos : 0 < D)
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hc₁_ge : c₁ ≥ 1 / 32) (hc₂_ge : c₂ ≥ 1 / 32)
    (h_min_bound :
      m ≤ max ((1 / 2) * E_f - c₁ * E_f ^ 2 / D) ((3 / 8) * E_f) +
        max ((1 / 2) * E_g - c₂ * E_g ^ 2 / D) ((3 / 8) * E_g)) :
    ∃ c : ℝ, 0 < c ∧ c ≥ 1 / 64 ∧
      (E_f + E_g) - 2 * m ≥ min (c * (E_f + E_g) ^ 2 / D) ((E_f + E_g) / 8) := by
  let c := min c₁ c₂
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  have h_bound_f_with_c :
      max ((1 / 2) * E_f - c₁ * E_f ^ 2 / D) ((3 / 8) * E_f) ≤
        max ((1 / 2) * E_f - c * E_f ^ 2 / D) ((3 / 8) * E_f) := by
    apply max_le_max_right
    have hc_le_c1 : c ≤ c₁ := min_le_left c₁ c₂
    have h1 : c * E_f ^ 2 ≤ c₁ * E_f ^ 2 :=
      mul_le_mul_of_nonneg_right hc_le_c1 (sq_nonneg E_f)
    have h2 : c₁ * E_f ^ 2 / D ≥ c * E_f ^ 2 / D :=
      div_le_div_of_nonneg_right h1 (le_of_lt hD_pos)
    linarith
  have h_bound_g_with_c :
      max ((1 / 2) * E_g - c₂ * E_g ^ 2 / D) ((3 / 8) * E_g) ≤
        max ((1 / 2) * E_g - c * E_g ^ 2 / D) ((3 / 8) * E_g) := by
    apply max_le_max_right
    have hc_le_c2 : c ≤ c₂ := min_le_right c₁ c₂
    have h1 : c * E_g ^ 2 ≤ c₂ * E_g ^ 2 :=
      mul_le_mul_of_nonneg_right hc_le_c2 (sq_nonneg E_g)
    have h2 : c₂ * E_g ^ 2 / D ≥ c * E_g ^ 2 / D :=
      div_le_div_of_nonneg_right h1 (le_of_lt hD_pos)
    linarith
  have h_min_bound_c :
      m ≤ max ((1 / 2) * E_f - c * E_f ^ 2 / D) ((3 / 8) * E_f) +
        max ((1 / 2) * E_g - c * E_g ^ 2 / D) ((3 / 8) * E_g) := by
    calc
      m ≤ max ((1 / 2) * E_f - c₁ * E_f ^ 2 / D) ((3 / 8) * E_f) +
            max ((1 / 2) * E_g - c₂ * E_g ^ 2 / D) ((3 / 8) * E_g) := h_min_bound
      _ ≤ max ((1 / 2) * E_f - c * E_f ^ 2 / D) ((3 / 8) * E_f) +
            max ((1 / 2) * E_g - c * E_g ^ 2 / D) ((3 / 8) * E_g) := by
          exact add_le_add h_bound_f_with_c h_bound_g_with_c
  have h_crossflow :=
    crossflow_bound_full_cases hE_f_nonneg hE_g_nonneg hD_pos hc_pos m h_min_bound_c
  use c / 2
  refine ⟨by linarith, ?_, ?_⟩
  · have hc_ge : c ≥ 1 / 32 := le_min hc₁_ge hc₂_ge
    linarith
  · simpa [c] using h_crossflow

end Gaussian.RobustBorell
