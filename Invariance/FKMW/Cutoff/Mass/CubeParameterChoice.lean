import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.Helpers.LinearArith

/-!
# Parameter choice for the cube cutoff mass

With the smoothing index `k = ⌈128/σ²⌉` and `0 < σ ≤ 1`, the error term of the cube-side cutoff
mass bound (the Lindeberg replacement error for the mollified test function plus twice the
mollification error) is at most `σ/32` once `√n` exceeds an explicit multiple of `σ⁻⁷`
(`triBump_error_budget_le_sigma_div_thirtytwo_of_large_n`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

local notation "Measure" => MeasureTheory.Measure
local notation "volume" => MeasureTheory.volume

section

open LipschitzSmoothApprox1D

noncomputable section

namespace CutoffMassCube

lemma pow_three_le_pow_three_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hsq : a ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := by
    simpa [pow_two] using (mul_le_mul hab hab ha hb)
  simpa [pow_succ, pow_two, mul_assoc] using (mul_le_mul hsq hab ha (by positivity : 0 ≤ b ^ (2 : ℕ)))

/-- Let `0 < p < 1`, `0 < σ ≤ 1`, `n > 0`, `k = ⌈128/σ²⌉`, and write
`I_j = ∫ |(mollifierKernel j)'''|` and `C_p = 1/√(p(1-p)) + 3`. If
`64 · (130³ · I_0 / 6) · C_p · σ⁻⁷ ≤ √n`, then
`(I_k / 6) · C_p / √n + 2 · σ⁻¹ · rOut(mollifierBump k) ≤ σ/32`; each of the two terms is at most
`σ/64`. -/
lemma triBump_error_budget_le_sigma_div_thirtytwo_of_large_n
    {n : ℕ}
    (hn_pos : 0 < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (hn_large :
      (64 : ℝ) *
          ((130 : ℝ) ^ (3 : ℕ) *
              (∫ t, |iteratedDeriv 3 (mollifierKernel 0) t|
                ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            (σ⁻¹ ^ (7 : ℕ))
        ≤ Real.sqrt (n : ℝ)) :
    let k : ℕ := Nat.ceil (128 / (σ ^ (2 : ℕ)))
    (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
        2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut) ≤ σ / 32 := by
  intro k
  have hk_nonneg : 0 ≤ (128 / (σ ^ (2 : ℕ)) : ℝ) := by
    have : 0 ≤ (σ ^ (2 : ℕ)) := by positivity
    positivity
  have hk_lower : (128 / (σ ^ (2 : ℕ)) : ℝ) ≤ (k : ℝ) := by
    simpa [k] using (Nat.le_ceil (128 / (σ ^ (2 : ℕ)) : ℝ))
  have hk_upper_lt : (k : ℝ) < (128 / (σ ^ (2 : ℕ)) : ℝ) + 1 := by
    simpa [k] using (Nat.ceil_lt_add_one (R := ℝ) hk_nonneg)
  have hk1_le : (k : ℝ) + 1 ≤ (130 : ℝ) / (σ ^ (2 : ℕ)) := by
    have hk1_lt : (k : ℝ) + 1 < (128 / (σ ^ (2 : ℕ)) : ℝ) + 2 := by
      linarith
    have htwo_le : (2 : ℝ) ≤ (2 : ℝ) / (σ ^ (2 : ℕ)) := by
      have hσ2_le_one : σ ^ (2 : ℕ) ≤ 1 := by
        exact Invariance.FKMW.sq_le_one_of_nonneg_of_le_one hσ_pos.le hσ_le_one
      have hσ2_pos : 0 < (σ ^ (2 : ℕ)) := by positivity
      have : (2 : ℝ) * (σ ^ (2 : ℕ)) ≤ (2 : ℝ) := by
        simpa [two_mul] using mul_le_mul_of_nonneg_left hσ2_le_one (by norm_num : (0 : ℝ) ≤ 2)
      have := (le_div_iff₀ hσ2_pos).2 this
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    have hk1_le' : (128 / (σ ^ (2 : ℕ)) : ℝ) + 2 ≤ (130 : ℝ) / (σ ^ (2 : ℕ)) := by
      have hσ2_pos : 0 < (σ ^ (2 : ℕ)) := by positivity
      calc
        (128 / (σ ^ (2 : ℕ)) : ℝ) + 2
            ≤ (128 / (σ ^ (2 : ℕ)) : ℝ) + (2 / (σ ^ (2 : ℕ))) := by gcongr
        _ = (130 : ℝ) / (σ ^ (2 : ℕ)) := by
              field_simp [hσ2_pos.ne']
              ring
    exact le_trans (le_of_lt hk1_lt) hk1_le'

  have hrOut_le : (mollifierBump k).rOut ≤ (σ ^ (2 : ℕ)) / 128 := by
    have hA_pos : 0 < (128 / (σ ^ (2 : ℕ)) : ℝ) := by
      have : 0 < (σ ^ (2 : ℕ)) := by positivity
      positivity
    have hk1_ge : (128 / (σ ^ (2 : ℕ)) : ℝ) ≤ (k : ℝ) + 1 := by
      have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by
        exact le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)
      exact le_trans hk_lower hk_le
    have h1div : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / (128 / (σ ^ (2 : ℕ))) :=
      one_div_le_one_div_of_le hA_pos hk1_ge
    have hrOut : (mollifierBump k).rOut = (1 : ℝ) / ((k : ℝ) + 1) := by
      simp [LipschitzSmoothApprox1D.mollifierBump_rOut, LipschitzSmoothApprox1D.mollifierRadius,
        div_eq_mul_inv]
    rw [hrOut]
    have hσ2_ne : (σ ^ (2 : ℕ) : ℝ) ≠ 0 := by positivity
    simpa [div_eq_mul_inv, one_div, hσ2_ne] using h1div

  have hdelta_le : 2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut) ≤ σ / 64 := by
    have hnorm : ((‖((1 / σ : ℝ))‖₊ : ℝ)) = (1 / σ : ℝ) := by
      have hcoe : ((‖((1 / σ : ℝ))‖₊ : ℝ)) = ‖(1 / σ : ℝ)‖ := by simp
      have hpos : 0 < (1 / σ : ℝ) := by positivity
      have hnorm' : ‖(1 / σ : ℝ)‖ = (1 / σ : ℝ) := by
        have hnonneg : 0 ≤ (1 / σ : ℝ) := le_of_lt hpos
        simpa using (Real.norm_of_nonneg hnonneg)
      exact hcoe.trans hnorm'
    have hmul :
        ((1 / σ : ℝ) * (mollifierBump k).rOut) ≤ (1 / σ : ℝ) * ((σ ^ (2 : ℕ)) / 128) :=
      mul_le_mul_of_nonneg_left hrOut_le (by positivity : 0 ≤ (1 / σ : ℝ))
    have hmul' :
        2 * ((1 / σ : ℝ) * (mollifierBump k).rOut) ≤ 2 * ((1 / σ : ℝ) * ((σ ^ (2 : ℕ)) / 128)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 : ℝ))
    have : 2 * ((1 / σ : ℝ) * ((σ ^ (2 : ℕ)) / 128)) = (σ / 64 : ℝ) := by
      field_simp [hσ_pos.ne']
      ring
    calc
      2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut)
          = 2 * ((1 / σ : ℝ) * (mollifierBump k).rOut) := by rw [hnorm]
      _ ≤ 2 * ((1 / σ : ℝ) * ((σ ^ (2 : ℕ)) / 128)) := hmul'
      _ = σ / 64 := this

  have hBE_le : (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ))
        ≤ σ / 64 := by
    have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by
      have : 0 < (n : ℝ) := by exact_mod_cast hn_pos
      exact Real.sqrt_pos.2 this
    set I0 : ℝ := (∫ t, |iteratedDeriv 3 (mollifierKernel 0) t| ∂(volume : Measure ℝ))
    set Cp : ℝ := ((1 / Real.sqrt (p * (1 - p))) + 3)
    have hCp_nonneg : 0 ≤ Cp := by
      have hp_mul : 0 < p * (1 - p) := Invariance.FKMW.p_mul_one_sub_p_pos hp_pos hp_lt_one
      have : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hp_mul
      positivity
    have hI0_nonneg : 0 ≤ I0 := by
      refine MeasureTheory.integral_nonneg ?_
      intro t
      exact abs_nonneg _
    have hker :
        (∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) =
          ((k + 1 : ℝ) ^ (3 : ℕ)) * I0 := by
      simpa [I0] using
        (LipschitzSmoothApprox1D.integral_abs_iteratedDeriv_three_mollifierKernel_eq (k := k))
    have hk1_nonneg : 0 ≤ (k : ℝ) + 1 := by positivity
    have hk1_pow3_le :
        ((k + 1 : ℝ) ^ (3 : ℕ)) ≤ ((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ) :=
      pow_three_le_pow_three_of_le hk1_nonneg hk1_le
    have hnum_le :
        (∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ))
          ≤ ((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ) * I0 := by
      have := mul_le_mul_of_nonneg_right hk1_pow3_le hI0_nonneg
      simpa [hker, mul_assoc, mul_left_comm, mul_comm] using this
    set A : ℝ := ((130 : ℝ) ^ (3 : ℕ) * I0 / 6) * Cp
    have hn_largeA : (64 : ℝ) * A * (σ⁻¹ ^ (7 : ℕ)) ≤ Real.sqrt (n : ℝ) := by
      simpa [A, I0, Cp, mul_assoc, mul_left_comm, mul_comm] using hn_large
    have hpow :
        ((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ) = (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) := by
      have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
      calc
        ((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ)
            = ((130 : ℝ) ^ (3 : ℕ)) / ((σ ^ (2 : ℕ)) ^ (3 : ℕ)) := by simp [div_pow]
        _ = ((130 : ℝ) ^ (3 : ℕ)) / (σ ^ (6 : ℕ)) := by
              have : (σ ^ (2 : ℕ)) ^ (3 : ℕ) = σ ^ (6 : ℕ) := by
                simpa using (pow_mul σ 2 3).symm
              simp only [this]
        _ = (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) := by
              simp only [div_eq_mul_inv, inv_pow]
    have hAσ :
        A * (σ⁻¹ ^ (6 : ℕ)) / Real.sqrt (n : ℝ) ≤ (σ / 64 : ℝ) := by
      set c : ℝ := (64 : ℝ) / σ
      have hc_pos : 0 < c := by
        have h64 : 0 < (64 : ℝ) := by norm_num
        dsimp [c]
        exact div_pos h64 hσ_pos
      have hcsigma : c * (σ / 64 : ℝ) = 1 := by
        simp only [div_eq_mul_inv, mul_comm, mul_left_comm, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, mul_inv_cancel_right₀, hσ_pos.ne', mul_inv_cancel₀, c]
      have hright : c * ((σ / 64 : ℝ) * Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) := by
        calc
          c * ((σ / 64 : ℝ) * Real.sqrt (n : ℝ))
              = (c * (σ / 64 : ℝ)) * Real.sqrt (n : ℝ) := by
                    simpa using (mul_assoc c (σ / 64 : ℝ) (Real.sqrt (n : ℝ))).symm
          _ = Real.sqrt (n : ℝ) := by simp [hcsigma]
      have hleft : c * (A * (σ⁻¹ ^ (6 : ℕ))) ≤ Real.sqrt (n : ℝ) := by
        have : c * (A * (σ⁻¹ ^ (6 : ℕ))) = (64 : ℝ) * A * (σ⁻¹ ^ (7 : ℕ)) := by
          simp [c, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, pow_succ]
        rw [this]
        exact hn_largeA
      have hmul : c * (A * (σ⁻¹ ^ (6 : ℕ))) ≤ c * ((σ / 64 : ℝ) * Real.sqrt (n : ℝ)) := by
        simpa [hright] using hleft
      have hmain : A * (σ⁻¹ ^ (6 : ℕ)) ≤ (σ / 64 : ℝ) * Real.sqrt (n : ℝ) := by
        have hc_inv_pos : 0 < c⁻¹ := inv_pos.2 hc_pos
        have := mul_le_mul_of_nonneg_left hmul (le_of_lt hc_inv_pos)
        simpa [mul_assoc, hc_pos.ne'] using this
      exact (div_le_iff₀ hn_sqrt_pos).2 hmain
    have hBE0 :
        (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) * Cp) /
            Real.sqrt (n : ℝ)
          ≤ (A * (σ⁻¹ ^ (6 : ℕ))) / Real.sqrt (n : ℝ) := by
      have h1 :
          ((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6)
            ≤ ((((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ)) * I0) / 6 :=
        div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ (6 : ℝ))
      have h2 :
          ((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) * Cp
            ≤ ((((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ) * I0) / 6) * Cp :=
        mul_le_mul_of_nonneg_right h1 hCp_nonneg
      have h3 :
          (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) * Cp) /
              Real.sqrt (n : ℝ)
            ≤ (((((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ) * I0) / 6) * Cp) /
              Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ Real.sqrt (n : ℝ))
      have hR :
          ((((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (3 : ℕ) * I0) / 6) * Cp =
              A * (σ⁻¹ ^ (6 : ℕ)) := by
        simp only [div_eq_mul_inv, inv_pow, A]
        ring_nf
      simpa [hR] using h3
    have hform :
        (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) * Cp) /
            Real.sqrt (n : ℝ)
          =
        (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) *
            Cp / Real.sqrt (n : ℝ)) := by
      simp only [div_eq_mul_inv, mul_comm, mul_left_comm]
    have : (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) * Cp) /
            Real.sqrt (n : ℝ) ≤ (σ / 64 : ℝ) :=
      le_trans hBE0 (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hAσ)
    simpa [Cp, hform] using this

  have hErr :
      (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
          2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut) ≤ σ / 32 := by
    have : (σ / 64 : ℝ) + (σ / 64) = σ / 32 := by ring
    have hsum : (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
          2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut)
        ≤ (σ / 64 : ℝ) + (σ / 64) := by
      exact add_le_add hBE_le hdelta_le
    simpa [this] using hsum
  exact hErr

end CutoffMassCube

end

end

end Invariance.FKMW
