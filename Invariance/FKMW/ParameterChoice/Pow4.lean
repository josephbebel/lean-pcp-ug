import Invariance.FKMW.ParameterChoice.Basic
open Finset

/-!
# The smoothing index `k = ⌈128/σ⁴⌉`

An alternative parameter choice for the cutoff argument in the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer: the larger smoothing index `k = ⌈128/σ⁴⌉` instead of
`⌈128/σ²⌉` (`kFromSigma`).

Mollifying the cutoff `triBump σ` introduces the error `δχ = ‖1/σ‖₊ * rOut(k)`. With `k ≍ σ⁻²`
this is `δχ = O(σ)`; with `k ≍ σ⁻⁴` it is `δχ = O(σ³)`, the order used in the paper's choice
of `σ`. The price is a stronger largeness condition on `n` (`σ⁻¹³` in place of `σ⁻⁷`) for the
denominator error to be at most `σ/32`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean

/-- The smoothing index `k = ⌈128/σ⁴⌉`. -/
noncomputable def kFromSigmaPow4 (σ : ℝ) : ℕ :=
  Nat.ceil (128 / (σ ^ (4 : ℕ)))

lemma rOut_kFromSigmaPow4_le_sigma_pow_four_div_128 {σ : ℝ} (hσ_pos : 0 < σ) :
    (LipschitzSmoothApprox1D.mollifierBump (kFromSigmaPow4 σ)).rOut ≤ (σ ^ (4 : ℕ)) / 128 := by
  classical
  set k : ℕ := kFromSigmaPow4 σ
  have hA_pos : 0 < (128 / (σ ^ (4 : ℕ)) : ℝ) := by positivity
  have hk1_ge : (128 / (σ ^ (4 : ℕ)) : ℝ) ≤ (k : ℝ) + 1 := by
    have hk_lower : (128 / (σ ^ (4 : ℕ)) : ℝ) ≤ (k : ℝ) := by
      simpa [k, kFromSigmaPow4] using (Nat.le_ceil (128 / (σ ^ (4 : ℕ)) : ℝ))
    exact le_trans hk_lower (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
  have h1div :
      (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / (128 / (σ ^ (4 : ℕ))) :=
    one_div_le_one_div_of_le hA_pos hk1_ge
  have hrOut : (LipschitzSmoothApprox1D.mollifierBump k).rOut = (1 : ℝ) / ((k : ℝ) + 1) := by
    simp [LipschitzSmoothApprox1D.mollifierBump_rOut, LipschitzSmoothApprox1D.mollifierRadius,
      div_eq_mul_inv]
  have hσ4_pos : 0 < (σ ^ (4 : ℕ) : ℝ) := by positivity
  have hσ4_ne : (σ ^ (4 : ℕ) : ℝ) ≠ 0 := hσ4_pos.ne'
  -- simplify `1 / (128 / σ^4) = σ^4 / 128`
  simpa [k, hrOut, div_eq_mul_inv, one_div, hσ4_ne] using h1div

lemma deltaChi_kFromSigmaPow4_le_sigma_pow_three_div_128 {σ : ℝ} (hσ_pos : 0 < σ) :
    ((‖(1 / σ : ℝ)‖₊ : ℝ) *
        (LipschitzSmoothApprox1D.mollifierBump (kFromSigmaPow4 σ)).rOut) ≤
      (σ ^ (3 : ℕ)) / 128 := by
  have hrOut :
      (LipschitzSmoothApprox1D.mollifierBump (kFromSigmaPow4 σ)).rOut ≤ (σ ^ (4 : ℕ)) / 128 :=
    rOut_kFromSigmaPow4_le_sigma_pow_four_div_128 (σ := σ) hσ_pos
  have hnorm :
      ((‖(1 / σ : ℝ)‖₊ : ℝ)) = (1 / σ) := by
    have hnonneg : 0 ≤ (1 / σ : ℝ) := (one_div_pos.mpr hσ_pos).le
    calc
      (‖(1 / σ : ℝ)‖₊ : ℝ) = ‖(1 / σ : ℝ)‖ := by simp
      _ = (1 / σ : ℝ) := by simpa using Real.norm_of_nonneg hnonneg
  have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
  calc
    (‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump (kFromSigmaPow4 σ)).rOut
        ≤ (‖(1 / σ : ℝ)‖₊ : ℝ) * ((σ ^ (4 : ℕ)) / 128) := by
              gcongr
    _ = (1 / σ) * ((σ ^ (4 : ℕ)) / 128) := by
          rw [hnorm]
    _ = (σ ^ (3 : ℕ)) / 128 := by
      have hmul : (1 / σ : ℝ) * (σ ^ (4 : ℕ) : ℝ) = (σ ^ (3 : ℕ) : ℝ) := by
        calc
          (1 / σ : ℝ) * (σ ^ (4 : ℕ) : ℝ)
              = (1 / σ : ℝ) * (σ * (σ ^ (3 : ℕ) : ℝ)) := by
                  simp [pow_succ, mul_assoc, mul_comm]
          _ = ((1 / σ : ℝ) * σ) * (σ ^ (3 : ℕ) : ℝ) := by
                  simp [mul_assoc]
          _ = (σ ^ (3 : ℕ) : ℝ) := by
                simp [one_div, hσ_ne]
      have hmul' : (1 / σ : ℝ) * ((σ ^ (4 : ℕ)) / 128) = (σ ^ (3 : ℕ)) / 128 := by
        calc
          (1 / σ : ℝ) * ((σ ^ (4 : ℕ)) / 128)
              = ((1 / σ : ℝ) * (σ ^ (4 : ℕ))) / 128 := by ring
          _ = (σ ^ (3 : ℕ)) / 128 := by rw [hmul]
      exact hmul'

/-- With `k = ceil(128/σ^4)` and `σ ≤ 1`, we have `k+1 ≤ 130/σ^4`. -/
lemma kFromSigmaPow4_add_one_le_130_div_sigma_pow_four
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (4 : ℕ)) := by
  have hσ4_pos : 0 < (σ ^ (4 : ℕ) : ℝ) := by positivity
  have hA_nonneg : 0 ≤ (128 / (σ ^ (4 : ℕ)) : ℝ) := by positivity
  have hceil_lt : (kFromSigmaPow4 σ : ℝ) < (128 / (σ ^ (4 : ℕ)) : ℝ) + 1 := by
    simpa [kFromSigmaPow4] using (Nat.ceil_lt_add_one (a := (128 / (σ ^ (4 : ℕ)) : ℝ)) hA_nonneg)
  have hk1_le : ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (128 / (σ ^ (4 : ℕ)) : ℝ) + 2 := by
    have hk1_lt : ((kFromSigmaPow4 σ : ℝ) + 1) < (128 / (σ ^ (4 : ℕ)) : ℝ) + 2 := by
      linarith
    exact le_of_lt hk1_lt
  have hσ4_le_one : (σ ^ (4 : ℕ) : ℝ) ≤ 1 := by
    have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
    have : (σ ^ (4 : ℕ) : ℝ) ≤ (1 : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hσ_nonneg hσ_le_one (4 : ℕ)
    simpa using this
  have h128_2 : (128 / (σ ^ (4 : ℕ)) : ℝ) + 2 ≤ (130 : ℝ) / (σ ^ (4 : ℕ)) := by
    have hσ4_ne : (σ ^ (4 : ℕ) : ℝ) ≠ 0 := hσ4_pos.ne'
    have h1 : (1 : ℝ) ≤ (1 : ℝ) / (σ ^ (4 : ℕ)) := by
      have := one_div_le_one_div_of_le hσ4_pos hσ4_le_one
      simpa using this
    have h2 : (2 : ℝ) ≤ (2 : ℝ) / (σ ^ (4 : ℕ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      simpa [two_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (128 / (σ ^ (4 : ℕ)) : ℝ) + 2
          ≤ (128 / (σ ^ (4 : ℕ)) : ℝ) + (2 / (σ ^ (4 : ℕ)) : ℝ) := by
                simpa [add_assoc, add_left_comm, add_comm] using
                  (add_le_add_left h2 (128 / (σ ^ (4 : ℕ)) : ℝ))
      _ = (130 : ℝ) / (σ ^ (4 : ℕ)) := by
            field_simp [hσ4_ne]
            ring
  exact le_trans hk1_le h128_2

/-- Kernel-derivative integral bound for `k = ceil(128/σ^4)`. -/
lemma integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigmaPow4_le
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) t|) ≤
      (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) * mollifierI3 0 := by
  have hσ4_pos : 0 < (σ ^ (4 : ℕ) : ℝ) := by positivity
  have hk1_le' :
      ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (4 : ℕ)) :=
    kFromSigmaPow4_add_one_le_130_div_sigma_pow_four (σ := σ) hσ_pos hσ_le_one
  have hk1_pow3_le :
      ((kFromSigmaPow4 σ : ℝ) + 1) ^ (3 : ℕ) ≤ (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) := by
    have hpow3' :
        ((kFromSigmaPow4 σ : ℝ) + 1) ^ (3 : ℕ) ≤ ((130 : ℝ) / (σ ^ (4 : ℕ))) ^ (3 : ℕ) :=
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (kFromSigmaPow4 σ : ℝ) + 1) hk1_le' (3 : ℕ))
    have hbpow :
        ((130 : ℝ) / (σ ^ (4 : ℕ))) ^ (3 : ℕ) =
          (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) := by
      have hσ4_ne : (σ ^ (4 : ℕ) : ℝ) ≠ 0 := hσ4_pos.ne'
      -- Expand `(130 / σ^4)^3` and rewrite the denominator as `σ⁻¹ ^ 12`.
      calc
        ((130 : ℝ) / (σ ^ (4 : ℕ))) ^ (3 : ℕ)
            = ((130 : ℝ) * (σ ^ (4 : ℕ))⁻¹) ^ (3 : ℕ) := by
                  simp [div_eq_mul_inv]
        _ = (130 : ℝ) ^ (3 : ℕ) * ((σ ^ (4 : ℕ))⁻¹) ^ (3 : ℕ) := by
                  simp [mul_pow]
        _ = (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) := by
                  -- `((σ^4)⁻¹)^3 = (σ^12)⁻¹ = (σ⁻¹)^12`.
                  have hpow : (σ ^ (4 : ℕ) : ℝ) ^ (3 : ℕ) = (σ : ℝ) ^ (12 : ℕ) := by
                    simpa using (pow_mul (σ : ℝ) (4 : ℕ) (3 : ℕ)).symm
                  simp [inv_pow, hpow, mul_comm]
    exact le_trans hpow3' (by simp [hbpow])
  have hscale :
      (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) t|) =
        ((kFromSigmaPow4 σ : ℝ) + 1) ^ (3 : ℕ) * mollifierI3 0 := by
    simpa [mollifierI3] using
      (LipschitzSmoothApprox1D.integral_abs_iteratedDeriv_three_mollifierKernel_eq (k := kFromSigmaPow4 σ))
  have hI0_nonneg : 0 ≤ mollifierI3 0 := mollifierI3_nonneg 0
  -- Multiply the `k`-bound by the nonnegative integral.
  have := mul_le_mul_of_nonneg_right hk1_pow3_le hI0_nonneg
  simpa [hscale, mul_assoc, mul_left_comm, mul_comm] using this

/-- With `k = ⌈128/σ⁴⌉` and `0 < σ ≤ 1`, the Berry–Esseen-type denominator error `Ed` is at most
`σ/32`, under a largeness hypothesis on `n` with `σ⁻¹ ^ 13` (in place of the `σ⁻¹ ^ 7` used for
`kFromSigma`). -/
lemma Ed_kFromSigmaPow4_le_sigma_div_32
    {n : ℕ} (hn_pos : 0 < n)
    {p σ : ℝ}
    (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ (13 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    let k : ℕ := kFromSigmaPow4 σ
    let Ed : ℝ :=
      (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
        2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
    Ed ≤ σ / 32 := by
  classical
  intro k Ed
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by
    have : 0 < (n : ℝ) := by exact_mod_cast hn_pos
    positivity

  -- Bound the mollification term using `rOut ≤ σ^4/128`, giving `≤ σ/64` (since `σ ≤ 1`).
  have hrOut : (LipschitzSmoothApprox1D.mollifierBump k).rOut ≤ (σ ^ (4 : ℕ)) / 128 := by
    simpa [k] using rOut_kFromSigmaPow4_le_sigma_pow_four_div_128 (σ := σ) hσ_pos
  have hnorm_inv : ((‖(1 / σ : ℝ)‖₊ : ℝ)) = (1 / σ) := by
    have hnonneg : 0 ≤ (1 / σ : ℝ) := (one_div_pos.mpr hσ_pos).le
    calc
      (‖(1 / σ : ℝ)‖₊ : ℝ) = ‖(1 / σ : ℝ)‖ := by simp
      _ = (1 / σ : ℝ) := by simpa using Real.norm_of_nonneg hnonneg
  have hδ :
      2 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) ≤ σ / 64 := by
    have hδχ :
        (‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut ≤
          (σ ^ (3 : ℕ)) / 128 := by
      simpa [k] using deltaChi_kFromSigmaPow4_le_sigma_pow_three_div_128 (σ := σ) hσ_pos
    have hσ3_le : (σ ^ (3 : ℕ) : ℝ) ≤ σ := by
      have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
      have hpow : (σ ^ (3 : ℕ) : ℝ) ≤ (σ ^ (1 : ℕ) : ℝ) :=
        pow_le_pow_of_le_one (a := σ) hσ_nonneg hσ_le_one (by decide : (1 : ℕ) ≤ 3)
      simpa using hpow
    calc
      2 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
          ≤ 2 * ((σ ^ (3 : ℕ)) / 128) := by
                gcongr
      _ = (σ ^ (3 : ℕ)) / 64 := by ring
      _ ≤ σ / 64 := by
            gcongr

  -- Bound the Berry–Esseen term using the `kFromSigmaPow4` scaling lemma and `hMass_large`.
  have hI_le :
      (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) ≤
        (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) * mollifierI3 0 := by
    simpa [k] using integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigmaPow4_le
      (σ := σ) hσ_pos hσ_le_one
  let const : ℝ :=
    ((130 : ℝ) ^ (3 : ℕ) * mollifierI3 0 / 6) *
      ((1 / Real.sqrt (p * (1 - p))) + 3)
  have hBE :
      (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) ≤ σ / 64 := by
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
    have hσinv_pow13_pos : 0 < (σ⁻¹ ^ (13 : ℕ) : ℝ) := by positivity
    have hconst_nonneg : 0 ≤ const := by
      have hfac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
        have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
        positivity
      have : 0 ≤ ((130 : ℝ) ^ (3 : ℕ) *
          mollifierI3 0 / 6) := by
        have : 0 ≤ (130 : ℝ) ^ (3 : ℕ) * mollifierI3 0 := by
          exact mul_nonneg (by positivity) (mollifierI3_nonneg 0)
        exact div_nonneg this (by norm_num)
      exact mul_nonneg this hfac_nonneg
    have hMass_large' :
        (64 : ℝ) * (const * (σ⁻¹ ^ (13 : ℕ))) ≤ Real.sqrt (n : ℝ) := by
      have hMass_large_expanded :=
        massLarge_expanded_of_berryEsseenKernelConst_pow (n := n) (m := 13)
          (p := p) (σ := σ) hMass_large
      convert hMass_large_expanded using 1
      simp [const, mollifierI3]
      ring
    have hcore : const * (σ⁻¹ ^ (13 : ℕ)) / Real.sqrt (n : ℝ) ≤ (1 / 64 : ℝ) := by
      refine (div_le_iff₀ hsqrt_pos).2 ?_
      have : const * (σ⁻¹ ^ (13 : ℕ)) ≤ Real.sqrt (n : ℝ) / 64 := by
        refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).2 ?_
        simpa [mul_assoc, mul_left_comm, mul_comm] using hMass_large'
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    -- Use the integral bound to upper bound the prefactor by `const * σ⁻¹^12`.
    have hmain :
        (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) ≤
          (const * (σ⁻¹ ^ (12 : ℕ))) / Real.sqrt (n : ℝ) := by
      have hσinv12_nonneg : 0 ≤ (σ⁻¹ ^ (12 : ℕ) : ℝ) := by positivity
      have hfac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
        have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
        positivity
      have h6pos : (0 : ℝ) < 6 := by norm_num
      calc
        (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ))
            ≤
            ((((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) * mollifierI3 0) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) := by
                gcongr
        _ = (const * (σ⁻¹ ^ (12 : ℕ))) / Real.sqrt (n : ℝ) := by
              simp [const, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
    -- Now convert `σ⁻¹^12` to `σ * σ⁻¹^13`.
    have hσmul : (const * (σ⁻¹ ^ (12 : ℕ))) / Real.sqrt (n : ℝ) ≤ σ / 64 := by
      have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
      -- Work in the simp-normal form `(σ ^ 13)⁻¹` rather than `σ⁻¹ ^ 13`.
      have hcore' : const * (σ ^ (13 : ℕ) : ℝ)⁻¹ / Real.sqrt (n : ℝ) ≤ (1 / 64 : ℝ) := by
        simpa [inv_pow] using hcore
      have h := mul_le_mul_of_nonneg_left hcore' hσ_nonneg
      have hleft :
          σ * (const * (σ ^ (13 : ℕ) : ℝ)⁻¹ / Real.sqrt (n : ℝ)) =
            (const * (σ ^ (12 : ℕ) : ℝ)⁻¹) / Real.sqrt (n : ℝ) := by
        -- Use `σ * (σ^13)⁻¹ = (σ^12)⁻¹` via `pow_succ`.
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, pow_succ, hσ_ne]
      have hright : σ * (1 / 64 : ℝ) = σ / 64 := by ring
      rw [hleft, hright] at h; simpa [inv_pow] using h
    exact le_trans hmain hσmul

  have : Ed ≤ σ / 32 := by
    -- `Ed = BE + 2*δ ≤ σ/64 + σ/64`.
    have : (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
        2 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) ≤
        σ / 64 + σ / 64 := by
      exact add_le_add hBE hδ
    have hsum : σ / 64 + σ / 64 = σ / 32 := by ring
    rw [hsum] at this
    exact this
  simpa [Ed] using this

/-- With `k = ⌈128/σ⁴⌉` and `n` large enough (`hMass_large`, with `σ⁻¹ ^ 13`), the cube and
Gaussian means of the cutoff `triBump σ` of the standardized sum differ by at most `σ/32`. -/
lemma abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_sigma_div_32_of_kFromSigmaPow4
    {n r : ℕ} (hn_pos : 0 < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hrp : p = (r : ℝ) / n)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ (13 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ => CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
      σ / 32 := by
  classical
  let k : ℕ := kFromSigmaPow4 σ
  -- Start from the Berry–Esseen-type comparison bound at `k`.
  have hBE :
      |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
        (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
          2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) := by
    simpa [StandardizedWeight.SBool] using
      (Invariance.FKMW.CutoffMassCubeLowerBound.abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_BE_add_two_delta
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hrp (σ := σ) hσ_pos (k := k))
  have hEd :
      let Ed : ℝ :=
        (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
          2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
      Ed ≤ σ / 32 := by
    have := Ed_kFromSigmaPow4_le_sigma_div_32 (n := n) hn_pos (p := p)
      (σ := σ) hσ_pos hσ_le_one (by simpa [k] using hMass_large)
    simpa [k] using this
  exact le_trans hBE (by simpa using hEd)

end

end

end

end Invariance.FKMW
