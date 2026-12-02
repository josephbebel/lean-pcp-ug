import Mathlib

/-!
# Lyapunov inequality for a finite weight

For nonnegative measurable `F`, `u` with `F` and `F u` integrable and `0 < θ ≤ 1`,
`∫ F u^θ ≤ (∫ F u)^θ (∫ F)^(1-θ)`. Proved by the tangent-line bound `u^θ ≤ l^θ (θ u/l + 1 - θ)`
at `l = ∫ F u / ∫ F`.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory

noncomputable section

/-- Tangent-line bound for `u ↦ u^θ`, `0 ≤ θ ≤ 1`. -/
theorem rpow_le_tangent {u l θ : ℝ} (hu : 0 ≤ u) (hl : 0 < l) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    u ^ θ ≤ l ^ θ * (θ * (u / l) + (1 - θ)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := θ) (w₂ := 1 - θ) (p₁ := u / l)
    (p₂ := 1) hθ0 (by linarith) (by positivity) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  calc u ^ θ = l ^ θ * (u / l) ^ θ := by
        rw [Real.div_rpow hu hl.le]; field_simp [(Real.rpow_pos_of_pos hl θ).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hl.le _)

/-- Lyapunov inequality for a finite weight `F`: `∫ F u^θ ≤ (∫ F u)^θ (∫ F)^(1-θ)`. -/
theorem lyapunov_weighted {α : Type*} [MeasureSpace α] {F u : α → ℝ} (hFm : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z) (hFint : Integrable F)
    (huint : Integrable (fun z => F z * u z)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ z, F z * u z ^ θ ≤ (∫ z, F z * u z) ^ θ * (∫ z, F z) ^ (1 - θ) := by
  have hI0 : 0 ≤ ∫ z, F z := integral_nonneg hF0
  have hM0 : 0 ≤ ∫ z, F z * u z := integral_nonneg fun z => mul_nonneg (hF0 z) (hu0 z)
  rcases hM0.eq_or_lt with hM | hM
  · -- `∫ F u = 0`
    have hae : (fun z => F z * u z) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (hF0 z) (hu0 z)) huint).mp hM.symm
    have hz : ∫ z, F z * u z ^ θ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have : F z = 0 ∨ u z = 0 := mul_eq_zero.mp hz
      rcases this with h | h
      · simp [h]
      · simp [h, Real.zero_rpow hθ0.ne']
    rw [hz, ← hM]
    positivity
  · have hI : 0 < ∫ z, F z := by
      rcases hI0.eq_or_lt with h | h
      · exfalso
        have hae : F =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hF0 hFint).mp h.symm
        have : ∫ z, F z * u z = 0 := integral_eq_zero_of_ae (by
          filter_upwards [hae] with z hz; simp [hz])
        linarith
      · exact h
    set I := ∫ z, F z
    set M := ∫ z, F z * u z
    set lam := M / I with hlam
    have hlpos : 0 < lam := div_pos hM hI
    have hpt : ∀ z, F z * u z ^ θ ≤ lam ^ θ * (θ / lam * (F z * u z) + (1 - θ) * F z) := by
      intro z
      have := rpow_le_tangent (hu0 z) hlpos hθ0.le hθ1
      calc F z * u z ^ θ ≤ F z * (lam ^ θ * (θ * (u z / lam) + (1 - θ))) :=
            mul_le_mul_of_nonneg_left this (hF0 z)
        _ = _ := by field_simp
    have hint2 : Integrable (fun z => lam ^ θ * (θ / lam * (F z * u z) + (1 - θ) * F z)) :=
      ((huint.const_mul (θ / lam)).add (hFint.const_mul (1 - θ))).const_mul _
    have hint1 : Integrable (fun z => F z * u z ^ θ) := by
      refine hint2.mono' (hFm.mul (hum.pow_const θ)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 z) (Real.rpow_nonneg (hu0 z) _))]
      exact hpt z
    calc ∫ z, F z * u z ^ θ ≤ ∫ z, lam ^ θ * (θ / lam * (F z * u z) + (1 - θ) * F z) :=
          integral_mono hint1 hint2 hpt
      _ = lam ^ θ * (θ / lam * M + (1 - θ) * I) := by
          rw [integral_const_mul, integral_add (huint.const_mul _) (hFint.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = lam ^ θ * I := by
          have : θ / lam * M = θ * I := by rw [hlam]; field_simp
          rw [this]; ring
      _ = M ^ θ * I ^ (1 - θ) := by
          rw [hlam, Real.div_rpow hM.le hI.le, Real.rpow_sub hI, Real.rpow_one]
          field_simp

end

end CarberyWright
end
end Gaussian
