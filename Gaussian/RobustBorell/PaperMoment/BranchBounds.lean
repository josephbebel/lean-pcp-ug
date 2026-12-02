import Gaussian.RobustBorell.PaperMoment.BranchExponent

/-!
# A numerical lower bound for the Section 6 constant `K(t)`

For a correlation `0 < θ ≤ 1/4`, with the exponent `r = section6_paperR θ`, the base time
`section6_paperBaseTime θ` and variance lower bound `1/4`, the lower bound
`section6_K_paperMoment_simplified_lower` for the Section 6 constant `K(t)` of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*, is at least `(θ / 2π) · (√6)⁻¹ · (c/4)^24`,
where `c = reverseHolderConst` (`section6_K_paperMoment_simplified_lower_ge_window_simple`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

/-- For `0 < θ ≤ 1/4`, `section6_K_paperMoment_simplified_lower` at `ρ = θ`,
`r = section6_paperR θ`, the base time `section6_paperBaseTime θ` and variance bound `1/4` is at
least `(θ / 2π) · (√6)⁻¹ · (c/4)^24`. -/
lemma section6_K_paperMoment_simplified_lower_ge_window_simple
    {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ (1 / 4 : ℝ)) :
    section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
        (section6_paperBaseTime θ) ((1 / 4 : ℝ)) ≥
      (θ / (2 * Real.pi)) *
        ((Real.sqrt 6) ^ (-(1 : ℝ))) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) := by
  have hθ1 : θ < 1 := by linarith [hθ_le]
  have hr_half : (1 / 2 : ℝ) ≤ section6_paperR θ :=
    paperR_half_of_theta_le_quarter (θ := θ) hθ hθ_le
  have hr_pos : 0 < section6_paperR θ :=
    BorellTexUniform.paperR_pos (ρ := θ) hθ hθ1
  have hsqrt_le_one : Real.sqrt (1 - θ ^ 2) ≤ 1 := by
    have : (1 - θ ^ 2 : ℝ) ≤ 1 := by nlinarith
    simpa [Real.sqrt_le_one] using this
  have hlead_le :
      θ / (2 * Real.pi) ≤ θ / (2 * Real.pi * Real.sqrt (1 - θ ^ 2)) := by
    have hmul_pos : (0 : ℝ) < (2 * Real.pi * Real.sqrt (1 - θ ^ 2)) := by
      have : (0 : ℝ) < 1 - θ ^ 2 := by nlinarith
      positivity
    have hmul_le :
        (2 * Real.pi * Real.sqrt (1 - θ ^ 2)) ≤ (2 * Real.pi) := by
      have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsqrt_le_one hpi_nonneg
    have hinv_le :
        (1 / (2 * Real.pi)) ≤ (1 / (2 * Real.pi * Real.sqrt (1 - θ ^ 2))) := by
      have hpos : (0 : ℝ) < (2 * Real.pi * Real.sqrt (1 - θ ^ 2)) := hmul_pos
      exact one_div_le_one_div_of_le hpos hmul_le
    have := mul_le_mul_of_nonneg_left hinv_le hθ.le
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hsqrt6_one_le : (1 : ℝ) ≤ Real.sqrt 6 := by
    have : (1 : ℝ) ≤ (6 : ℝ) := by norm_num
    exact (Real.one_le_sqrt).2 (by nlinarith)
  have hexp_ge : (-(1 : ℝ)) ≤ (-(1 - section6_paperR θ) / section6_paperR θ) := by
    have hrewrite : (-(1 - section6_paperR θ) / section6_paperR θ) = (section6_paperR θ - 1) / section6_paperR θ := by
      ring
    rw [hrewrite]
    refine (le_div_iff₀ hr_pos).2 ?_
    nlinarith [hr_half]
  have hsqrt6_rpow_le :
      (Real.sqrt 6) ^ (-(1 : ℝ)) ≤ (Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) := by
    exact Real.rpow_le_rpow_of_exponent_le hsqrt6_one_le hexp_ge
  have hexpUpper_le :
      section6_paperMomentExponentUpper θ (section6_paperBaseTime θ) ≤ (24 : ℝ) :=
    paperMomentExponentUpper_baseTime_le_twentyFour (θ := θ) hθ hθ_le
  have hexpUpper_nonneg :
      (0 : ℝ) ≤ section6_paperMomentExponentUpper θ (section6_paperBaseTime θ) := by
    unfold section6_paperMomentExponentUpper
    refine mul_nonneg (sq_nonneg _) ?_
    have : (0 : ℝ) < 1 + θ := by linarith [hθ]
    exact div_nonneg (by norm_num) this.le
  have hcV_nonneg : (0 : ℝ) ≤ c * (1 / 4 : ℝ) := by
    have : (0 : ℝ) ≤ c := reverseHolderConst_pos.le
    nlinarith
  have hcV_le_one : (c * (1 / 4 : ℝ) : ℝ) ≤ 1 :=
    reverseHolder_variance_base_le_one_of_variance_le_quarter (V := (1 / 4 : ℝ)) (by rfl)
  have hcV_pow_le :
      (c * (1 / 4 : ℝ)) ^ (24 : ℝ) ≤
        (c * (1 / 4 : ℝ)) ^
          (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) := by
    exact Real.rpow_le_rpow_of_exponent_ge' hcV_nonneg hcV_le_one hexpUpper_nonneg hexpUpper_le
  unfold section6_K_paperMoment_simplified_lower
  have htail_le :
      (Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) ≤
        (Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
          (c * (1 / 4 : ℝ)) ^
            (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) := by
    have hsqrt6_nonneg :
        (0 : ℝ) ≤ (Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hsqrt6_nonneg' : (0 : ℝ) ≤ (Real.sqrt 6) ^ (-(1 : ℝ)) :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hpow_nonneg :
        (0 : ℝ) ≤
          (c * (1 / 4 : ℝ)) ^
            (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) :=
      Real.rpow_nonneg hcV_nonneg _
    have h1 :
        (Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) ≤
          (Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt6_rpow_le (Real.rpow_nonneg hcV_nonneg _)
    have h2 :
        (Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) ≤
          (Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
            (c * (1 / 4 : ℝ)) ^
              (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) :=
      mul_le_mul_of_nonneg_left hcV_pow_le hsqrt6_nonneg
    exact le_trans h1 h2
  have hnonneg_tail :
      (0 : ℝ) ≤
        (Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
          (c * (1 / 4 : ℝ)) ^
            (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) := by
    refine mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hcV_nonneg _)
  have hmain :
      (θ / (2 * Real.pi)) * ((Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ)) ≤
        (θ / (2 * Real.pi * Real.sqrt (1 - θ ^ 2))) *
          ((Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
            (c * (1 / 4 : ℝ)) ^
              (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ))) := by
    have hhead_mul :
        (θ / (2 * Real.pi)) *
            ((Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
              (c * (1 / 4 : ℝ)) ^
                (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ))) ≤
          (θ / (2 * Real.pi * Real.sqrt (1 - θ ^ 2))) *
            ((Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
              (c * (1 / 4 : ℝ)) ^
                (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ))) :=
      mul_le_mul_of_nonneg_right hlead_le hnonneg_tail
    have htail_mul :
        (θ / (2 * Real.pi)) * ((Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ)) ≤
          (θ / (2 * Real.pi)) *
            ((Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
              (c * (1 / 4 : ℝ)) ^
                (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ))) :=
      mul_le_mul_of_nonneg_left htail_le (by positivity)
    exact le_trans htail_mul hhead_mul
  have hmain' :
      (θ / (2 * Real.pi)) * (Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) ≤
        (θ / (2 * Real.pi * Real.sqrt (1 - θ ^ 2))) *
          ((Real.sqrt 6) ^ (-(1 - section6_paperR θ) / section6_paperR θ) *
            (c * (1 / 4 : ℝ)) ^
              (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ))) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
  exact hmain'

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
