import Invariance.FKMW.SmoothError.BoundCutoffPow4
import Invariance.FKMW.SmoothError.SqrtOverSigmaBoundCutoffPow4
open Finset

/-!
# Splitting the `EnSmooth` main term

The main term of the smooth-error bound `EnSmooth` in the invariance principle on the slice
(Filmus–Kindler–Mossel–Wimmer, CCC 2016), in the cutoffPow4 regime. This module names the `main`
term appearing in `sqrt_EnSmooth_over_sigma_le_of_parameterBounds_cutoffPow4` as
`enSmoothMainTerm = pref · (T₁ + T₂ + T₃ + T₄)` and proves that `√main / σ` splits into four
pieces via `sqrt_add_le`.

The four pieces are bounded in `Invariance.FKMW.SmoothError.SplitTermAssemblyK120`, and the
combined estimate is used in `Invariance.FKMW.SmoothError.Main.ContributionBoundK120` to bound
the Gaussian smooth-error contribution at the paper's parameters, before absorbing it into `δ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open ForMathlib

open CubeGaussian LipschitzSmoothApprox1D

/-- The prefactor in the definition of `enSmoothMainTerm`. -/
noncomputable def enSmoothMainPref (p : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ((1 / Real.sqrt (p * (1 - p))) + 3)

/-- First summand in `enSmoothMainTerm`. -/
noncomputable def enSmoothMainT1 (p τ σ : ℝ) (d : ℕ) : ℝ :=
  ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
    magTerm p τ d

/-- Second summand in `enSmoothMainTerm`. -/
noncomputable def enSmoothMainT2 (n : ℕ) (p σ : ℝ) (d : ℕ) : ℝ :=
  (3 *
        (((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
          (130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
    |(1 / Real.sqrt (n : ℝ))| * (magTerm_twoThird p d)

/-- Third summand in `enSmoothMainTerm`. -/
noncomputable def enSmoothMainT3 (n : ℕ) (p σ : ℝ) (d : ℕ) : ℝ :=
  (3 *
        (((130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
          (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
    (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (magTerm_oneThird n p d)

/-- Fourth summand in `enSmoothMainTerm`. -/
noncomputable def enSmoothMainT4 (n : ℕ) (σ : ℝ) : ℝ :=
  ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
    (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)

/-- The main term `pref · (T₁ + T₂ + T₃ + T₄)` of the cutoffPow4 `EnSmooth` bound: the part that
does not come from the cutoff tail `σ^3/64`. -/
noncomputable def enSmoothMainTerm (n : ℕ) (p τ σ : ℝ) (d : ℕ) : ℝ :=
  enSmoothMainPref p *
    (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
      enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)

lemma enSmoothMainTerm_nonneg
    (n : ℕ) (p τ σ : ℝ) (d : ℕ)
    (hσ_pos : 0 < σ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ enSmoothMainTerm n p τ σ d := by
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  have hσ_inv_nonneg : 0 ≤ (σ⁻¹ : ℝ) := by
    have : 0 ≤ (σ : ℝ) := hσ_nonneg
    simpa using inv_nonneg.2 this
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have habs_nonneg : 0 ≤ |(1 / Real.sqrt (n : ℝ))| := abs_nonneg _
  have hmag_nonneg : 0 ≤ magTerm p τ d :=
    magTerm_nonneg  (p := p) (τ := τ) (d := d) hp_pos hp_lt_one
  have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
  have hmag_twoThird_nonneg : 0 ≤ magTerm_twoThird p d := by
    dsimp [magTerm_twoThird]
    exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hT_nonneg
  have hmag_oneThird_nonneg : 0 ≤ magTerm_oneThird n p d := by
    dsimp [magTerm_oneThird]
    have hn_sqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hT_sqrt_nonneg : 0 ≤ Real.sqrt (enSmoothT p d) := Real.sqrt_nonneg _
    have hA_rpow_nonneg : 0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hab_nonneg :
        0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) :=
      mul_nonneg hA_rpow_nonneg hn_sqrt_nonneg
    exact mul_nonneg hab_nonneg hT_sqrt_nonneg
  have hI1_nonneg : 0 ≤ (∫ t : ℝ, |deriv (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hI2_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hI3_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hp_fac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
    have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
    exact add_nonneg this (by positivity)
  dsimp [enSmoothMainTerm, enSmoothMainPref, enSmoothMainT1, enSmoothMainT2, enSmoothMainT3, enSmoothMainT4]
  positivity [hσ_nonneg, hσ_inv_nonneg, hn_nonneg, habs_nonneg, hmag_nonneg, hmag_twoThird_nonneg,
    hmag_oneThird_nonneg, hI1_nonneg,
    hI2_nonneg, hI3_nonneg, hp_fac_nonneg]

/-- `√(enSmoothMainTerm) / σ ≤ √pref · (√T₁/σ + √T₂/σ + √T₃/σ + √T₄/σ)`, for `σ > 0` and
`0 < p < 1`. -/
lemma sqrt_enSmoothMainTerm_over_sigma_le_sum
    {n : ℕ} {p τ σ : ℝ} {d : ℕ}
    (hσ_pos : 0 < σ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    Real.sqrt (enSmoothMainTerm n p τ σ d) / σ ≤
      Real.sqrt (enSmoothMainPref p) *
        (Real.sqrt (enSmoothMainT1 p τ σ d) / σ +
          Real.sqrt (enSmoothMainT2 n p σ d) / σ +
          Real.sqrt (enSmoothMainT3 n p σ d) / σ +
          Real.sqrt (enSmoothMainT4 n σ) / σ) := by
  have hpref_nonneg : 0 ≤ enSmoothMainPref p := by
    dsimp [enSmoothMainPref]
    have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
    positivity
  have ht1_nonneg : 0 ≤ enSmoothMainT1 p τ σ d := by
    dsimp [enSmoothMainT1]
    positivity [magTerm_nonneg (p := p) (τ := τ) (d := d) hp_pos hp_lt_one]
  have ht2_nonneg : 0 ≤ enSmoothMainT2 n p σ d := by
    dsimp [enSmoothMainT2]
    have hmag_twoThird_nonneg : 0 ≤ magTerm_twoThird p d := by
      dsimp [magTerm_twoThird]
      have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
      exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hT_nonneg
    positivity [hmag_twoThird_nonneg]
  have ht3_nonneg : 0 ≤ enSmoothMainT3 n p σ d := by
    dsimp [enSmoothMainT3]
    have hmag_oneThird_nonneg : 0 ≤ magTerm_oneThird n p d := by
      dsimp [magTerm_oneThird]
      have hn_sqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hT_sqrt_nonneg : 0 ≤ Real.sqrt (enSmoothT p d) := Real.sqrt_nonneg _
      have hA_rpow_nonneg : 0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_nonneg (Real.sqrt_nonneg _) _
      have hab_nonneg :
          0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) :=
        mul_nonneg hA_rpow_nonneg hn_sqrt_nonneg
      exact mul_nonneg hab_nonneg hT_sqrt_nonneg
    positivity [hmag_oneThird_nonneg]
  have ht4_nonneg : 0 ≤ enSmoothMainT4 n σ := by
    have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    dsimp [enSmoothMainT4]
    positivity [hn_nonneg]

  -- Subadditivity over the 4-term sum.
  have hsum_sqrt :
      Real.sqrt
          (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
            (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)) ≤
        (Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
          (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ)) := by
    have h12 :
        Real.sqrt (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d) ≤
          Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d) :=
      sqrt_add_le ht1_nonneg ht2_nonneg
    have h34 :
        Real.sqrt (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ) ≤
          Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ) :=
      sqrt_add_le ht3_nonneg ht4_nonneg
    have h1234 :
        Real.sqrt ((enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d) +
              (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)) ≤
          Real.sqrt (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d) +
            Real.sqrt (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ) :=
      sqrt_add_le (add_nonneg ht1_nonneg ht2_nonneg) (add_nonneg ht3_nonneg ht4_nonneg)
    calc
      Real.sqrt
          (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
            (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)) =
        Real.sqrt ((enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d) +
              (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)) := by ring
      _ ≤ Real.sqrt (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d) +
            Real.sqrt (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ) := h1234
      _ ≤ (Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
            (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ)) := by
            gcongr

  have hmain :
      Real.sqrt (enSmoothMainTerm n p τ σ d) ≤
        Real.sqrt (enSmoothMainPref p) *
          ((Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
            (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ))) := by
    -- `enSmoothMainTerm = pref * sum`
    have hsum_nonneg :
        0 ≤
          (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
            (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)) := by
      exact add_nonneg (add_nonneg ht1_nonneg ht2_nonneg) (add_nonneg ht3_nonneg ht4_nonneg)
    have hmul :
        Real.sqrt (enSmoothMainTerm n p τ σ d) =
          Real.sqrt (enSmoothMainPref p) *
            Real.sqrt
              (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
                (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)) := by
      -- unfold and use `sqrt_mul`
      have :=
        (Real.sqrt_mul hpref_nonneg
          (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
            (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)))
      simpa [enSmoothMainTerm, add_assoc, add_left_comm, add_comm, mul_assoc] using this
    -- apply subadditivity to the inner sqrt
    have hinner :
        Real.sqrt
            (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
              (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ))
          ≤
        (Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
          (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ)) := by
      simpa using hsum_sqrt
    calc
      Real.sqrt (enSmoothMainTerm n p τ σ d)
          = Real.sqrt (enSmoothMainPref p) *
              Real.sqrt
                (enSmoothMainT1 p τ σ d + enSmoothMainT2 n p σ d +
                  (enSmoothMainT3 n p σ d + enSmoothMainT4 n σ)) := hmul
      _ ≤ Real.sqrt (enSmoothMainPref p) *
              ((Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
                (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ))) := by
            have := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ Real.sqrt (enSmoothMainPref p))
            simpa [mul_assoc] using this

  -- Divide by `σ > 0` and expand the sum.
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  have hdiv :
      Real.sqrt (enSmoothMainTerm n p τ σ d) / σ ≤
        (Real.sqrt (enSmoothMainPref p) *
            ((Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
              (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ)))) / σ := by
    exact div_le_div_of_nonneg_right hmain hσ_nonneg
  -- Distribute `/σ` over the product and the sum.
  calc
    Real.sqrt (enSmoothMainTerm n p τ σ d) / σ
        ≤ (Real.sqrt (enSmoothMainPref p) *
            ((Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
              (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ)))) / σ := hdiv
    _ = Real.sqrt (enSmoothMainPref p) *
          (((Real.sqrt (enSmoothMainT1 p τ σ d) + Real.sqrt (enSmoothMainT2 n p σ d)) +
                (Real.sqrt (enSmoothMainT3 n p σ d) + Real.sqrt (enSmoothMainT4 n σ))) / σ) := by
          simp [div_eq_mul_inv, mul_left_comm, mul_comm]
    _ = Real.sqrt (enSmoothMainPref p) *
          (Real.sqrt (enSmoothMainT1 p τ σ d) / σ +
            Real.sqrt (enSmoothMainT2 n p σ d) / σ +
            Real.sqrt (enSmoothMainT3 n p σ d) / σ +
            Real.sqrt (enSmoothMainT4 n σ) / σ) := by
          simp [add_div, add_assoc]

end

end

end
