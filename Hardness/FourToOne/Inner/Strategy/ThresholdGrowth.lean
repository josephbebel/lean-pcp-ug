import Hardness.FourToOne.Prelim.Parameters

/-!
# Two steps of the threshold recursion give `ℓ₁ ≥ C³·q₀^C`

In TR26-179 ("On the Hardness of 4-to-1 Games with Perfect Completeness"), two steps of
Condition 3.9's threshold recursion `τ(i-1) ≤ C⁻¹·τ(i)^C`, together with the other rows of
Table 1, give `C³·q₀^C ≤ ℓ₁`, already at `q₀ = 1`. As a consequence the exponent
`3C·q₀²·ℓ₁` of the inner decoding strategy's success probability is at most `ℓ₁²/100`; the
soundness analysis in `Hardness.FourToOne.Inner.Strategy.Soundness` uses this to compare that
probability with the middle game's soundness bound.

## Main results

* `C_cubed_mul_q₀_rpow_le_ell₁`: `C³·q₀^C ≤ ℓ₁`.
* `private_cost_le_hundredth`: `3C·q₀²·ℓ₁ ≤ ℓ₁²/100`.
-/

noncomputable section
namespace Hardness.FourToOne.Inner.Params67

/-- Under Condition 3.9, `C³·q₀^C ≤ ℓ₁`: two steps of `τ(i-1) ≤ C⁻¹·τ(i)^C` from
`τ(2q₀) ≤ exp(-q₀^C)` give `τ₀ ≤ exp(-C²·q₀^C)`, and `ℓ₁ ≥ C·log₂(1/τ₀)`. -/
theorem C_cubed_mul_q₀_rpow_le_ell₁ {C : ℝ} (P : Condition39 C) :
    C^3 * (P.q₀ : ℝ)^C ≤ (P.ell₁ : ℝ) := by
  have hCpos := P.C_pos
  have hCinv : C⁻¹ ≤ 1 := (inv_le_one₀ hCpos).mpr P.one_le_C
  have hstep (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ 2*P.q₀) (a : ℝ)
      (ha : P.τ i ≤ Real.exp (-a)) : P.τ (i-1) ≤ Real.exp (-(C*a)) := by
    calc
      _ ≤ C⁻¹ * (P.τ i)^C := P.τ_rec i hi hit
      _ ≤ 1 * (Real.exp (-a))^C :=
        mul_le_mul hCinv
          (Real.rpow_le_rpow (P.τ_pos i hit).le ha hCpos.le)
          (Real.rpow_nonneg (P.τ_pos i hit).le _) zero_le_one
      _ = _ := by
        rw [one_mul, ← Real.exp_mul]
        congr 1
        ring
  have hlast : 2 ≤ 2*P.q₀ := by have := P.q₀_pos; omega
  have h₁ := hstep (2*P.q₀) (by omega) le_rfl ((P.q₀ : ℝ)^C) P.τ_top_le
  have h₂ := hstep (2*P.q₀-1) (by omega) (by omega) (C*(P.q₀ : ℝ)^C) h₁
  have hτ0 : P.τ 0 ≤ Real.exp (-(C*(C*(P.q₀ : ℝ)^C))) := by
    have hm := P.τ_zero_le (i := 2*P.q₀-2) (by omega)
    have hidx : 2*P.q₀-1-1 = 2*P.q₀-2 := by omega
    rw [hidx] at h₂
    exact hm.trans h₂
  have hτpos := P.τ_pos 0 (by omega)
  have hlog : C*(C*(P.q₀ : ℝ)^C) ≤ Real.log (1/P.τ 0) := by
    have hh := Real.log_le_log hτpos hτ0
    rw [Real.log_exp] at hh
    rw [Real.log_div one_ne_zero (ne_of_gt hτpos), Real.log_one]
    linarith only [hh]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hnn : 0 ≤ C*(C*(P.q₀ : ℝ)^C) := by positivity
  have hlogb : C*(C*(P.q₀ : ℝ)^C) ≤ Real.logb 2 (1/P.τ 0) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    exact (mul_le_of_le_one_right hnn hlog2le).trans hlog
  calc
    _ = C*(C*(C*(P.q₀ : ℝ)^C)) := by ring
    _ ≤ C*Real.logb 2 (1/P.τ 0) := mul_le_mul_of_nonneg_left hlogb hCpos.le
    _ ≤ _ := P.ell₁_ge

/-- Under Condition 3.9, `3C·q₀²·ℓ₁ ≤ ℓ₁²/100`, from `300·C·q₀² ≤ C³·q₀^C ≤ ℓ₁`. -/
theorem private_cost_le_hundredth {C : ℝ} (P : Condition39 C) :
    3*C*(P.q₀ : ℝ)^2*P.ell₁ ≤ (P.ell₁ : ℝ)^2/100 := by
  have hq1 : (1 : ℝ) ≤ P.q₀ := by exact_mod_cast P.q₀_pos
  have hqpow : (P.q₀ : ℝ)^2 ≤ (P.q₀ : ℝ)^C := by
    rw [← Real.rpow_natCast (P.q₀ : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num; linarith [P.hC])
  have hC2 : (300 : ℝ) ≤ C^2 := by nlinarith [P.hC]
  have hbase : 300*C*(P.q₀ : ℝ)^2 ≤ (P.ell₁ : ℝ) := by
    calc
      _ = C*(300*(P.q₀ : ℝ)^2) := by ring
      _ ≤ C*(C^2*(P.q₀ : ℝ)^C) := mul_le_mul_of_nonneg_left
        (mul_le_mul hC2 hqpow (sq_nonneg _) (sq_nonneg _)) P.C_pos.le
      _ = C^3*(P.q₀ : ℝ)^C := by ring
      _ ≤ _ := C_cubed_mul_q₀_rpow_le_ell₁ P
  have hh := mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg P.ell₁)
  nlinarith only [hh]

end Hardness.FourToOne.Inner.Params67
