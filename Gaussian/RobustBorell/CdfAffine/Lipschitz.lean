import Gaussian.NoiseStability.BorellDefs
import Gaussian.CDF.Lipschitz

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

local notation3 "γn" => (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-!
# Transferring Gaussian `L²` distance through `stdNormalCDF`

Since `Φ = stdNormalCDF` is `1/√(2π)`-Lipschitz, `‖Φ ∘ u - Φ ∘ v‖_{L²(γ)} ≤ ‖u - v‖_{L²(γ)} / √(2π)`
whenever `(u - v)²` is integrable. In Section 6 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*, this is applied with `v` affine: if `u` is `L²`-close to an affine
function, then `Φ ∘ u` is `L²`-close to the corresponding smoothed halfspace `Φ(⟪a, ·⟫ - b)`.
-/

/-- `‖Φ ∘ u - Φ ∘ v‖_{L²(γ)} ≤ ‖u - v‖_{L²(γ)} / √(2π)` for measurable `u`, `v` with
`(u - v)²` integrable. -/
lemma gaussianL2Distance'_stdNormalCDF_comp_le
    (u v : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hL2 : MeasureTheory.Integrable (fun x : Fin n → ℝ => (u x - v x) ^ 2) γn) :
    gaussianL2Distance' n (fun x => stdNormalCDF (u x)) (fun x => stdNormalCDF (v x)) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * gaussianL2Distance' n u v := by
  classical
  -- Lipschitz constant for `stdNormalCDF`.
  have hLip := (lipschitzWith_stdNormalCDF : LipschitzWith
    (NNReal.mk (Real.sqrt (2 * Real.pi))⁻¹ (by positivity : (0 : ℝ) ≤ _)) stdNormalCDF)
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc0 : 0 ≤ c := by
    have : 0 < c := by
      have : 0 < Real.sqrt (2 * Real.pi) := by
        apply Real.sqrt_pos.2
        positivity
      simpa [c] using inv_pos_of_pos this
    exact this.le
  have hc_factor : c = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹ := by
    dsimp [c]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    field_simp

  -- Pointwise Lipschitz bound.
  have h_abs : ∀ x : Fin n → ℝ,
      |stdNormalCDF (u x) - stdNormalCDF (v x)| ≤ c * |u x - v x| := by
    intro x
    have h := hLip.norm_sub_le (u x) (v x)
    norm_cast at h

  have h_sq : ∀ x : Fin n → ℝ,
      (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2 ≤ c ^ 2 * (u x - v x) ^ 2 := by
    intro x
    have hbc0 : 0 ≤ c * |u x - v x| := mul_nonneg hc0 (abs_nonneg _)
    have habs' : |stdNormalCDF (u x) - stdNormalCDF (v x)| ≤ |c * (|u x - v x|)| := by
      simpa [abs_of_nonneg hbc0] using h_abs x
    have hsq' :
        |stdNormalCDF (u x) - stdNormalCDF (v x)| ^ 2 ≤ (c * |u x - v x|) ^ 2 := by
      simpa [pow_two] using (sq_le_sq.2 habs')
    have hmul : (c * |u x - v x|) ^ 2 = c ^ 2 * (u x - v x) ^ 2 := by
      have hpow : (c * |u x - v x|) ^ 2 = c ^ 2 * |u x - v x| ^ 2 := by
        simpa using (mul_pow c (|u x - v x|) 2)
      simpa [sq_abs] using hpow
    simpa [sq_abs, hmul] using hsq'

  -- Integrability of the LHS square from the pointwise bound and integrability of the RHS square.
  have hL2' :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2)
        γn := by
    -- `c^2 * (u-v)^2` is integrable, and dominates the target.
    have hdom : MeasureTheory.Integrable (fun x : Fin n → ℝ => c ^ 2 * (u x - v x) ^ 2) γn := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hL2.mul_const (c ^ 2))
    refine MeasureTheory.Integrable.mono' hdom ?_ ?_
    · have hmeas : Measurable fun x : Fin n → ℝ => (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2 := by
        have h1 : Measurable fun x : Fin n → ℝ => stdNormalCDF (u x) :=
          (stdNormalCDF_continuous.measurable.comp hu_meas)
        have h2 : Measurable fun x : Fin n → ℝ => stdNormalCDF (v x) :=
          (stdNormalCDF_continuous.measurable.comp hv_meas)
        simpa using (h1.sub h2).pow_const (2 : ℕ)
      exact hmeas.aestronglyMeasurable
    · filter_upwards with x
      have h0 : 0 ≤ (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2 := by positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h_sq x

  -- Compare integrals.
  have h_int_le :
      (∫ x : Fin n → ℝ, (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2 ∂γn) ≤
        ∫ x : Fin n → ℝ, c ^ 2 * (u x - v x) ^ 2 ∂γn := by
    have hdom : MeasureTheory.Integrable (fun x : Fin n → ℝ => c ^ 2 * (u x - v x) ^ 2) γn := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hL2.mul_const (c ^ 2))
    exact MeasureTheory.integral_mono hL2' hdom (fun x => h_sq x)

  have h0 :
      0 ≤ ∫ x : Fin n → ℝ, (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun _x => sq_nonneg _)
  have h0' :
      0 ≤ ∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun _x => sq_nonneg _)

  -- Main inequality on square roots.
  have hsqrt :
      Real.sqrt (∫ x : Fin n → ℝ, (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2 ∂γn) ≤
        c * Real.sqrt (∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn) := by
    have h2 :
        Real.sqrt (∫ x : Fin n → ℝ, (stdNormalCDF (u x) - stdNormalCDF (v x)) ^ 2 ∂γn) ≤
          Real.sqrt (∫ x : Fin n → ℝ, c ^ 2 * (u x - v x) ^ 2 ∂γn) :=
      Real.sqrt_le_sqrt h_int_le
    have h3 :
        Real.sqrt (∫ x : Fin n → ℝ, c ^ 2 * (u x - v x) ^ 2 ∂γn) =
          c * Real.sqrt (∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn) := by
      have hconst :
          (∫ x : Fin n → ℝ, c ^ 2 * (u x - v x) ^ 2 ∂γn) =
            c ^ 2 * ∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn := by
        simpa [mul_assoc] using
          (MeasureTheory.integral_const_mul (μ := γn) (c ^ 2)
            (fun x : Fin n → ℝ => (u x - v x) ^ 2))
      calc
        Real.sqrt (∫ x : Fin n → ℝ, c ^ 2 * (u x - v x) ^ 2 ∂γn)
            = Real.sqrt (c ^ 2 * ∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn) := by
                simp [hconst]
        _ = Real.sqrt (c ^ 2) * Real.sqrt (∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn) := by
              simpa [mul_assoc] using
                (Real.sqrt_mul' (c ^ 2) (y := ∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn) h0')
        _ = c * Real.sqrt (∫ x : Fin n → ℝ, (u x - v x) ^ 2 ∂γn) := by
              simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hc0]
    exact h2.trans_eq h3

  simpa [gaussianL2Distance', c, mul_assoc] using hsqrt

end Gaussian.RobustBorell
