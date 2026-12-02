import Gaussian.Calculus.Arithmetic
import Gaussian.RobustBorell.PaperMoment.DeltaPrimeFacts
import Gaussian.RobustBorell.PaperMoment.EcloseFacts
import Gaussian.RobustBorell.PaperMoment.PowerArithmetic
import Gaussian.RobustBorell.PaperMoment.SetWitness.Defs
import Gaussian.RobustBorell.PaperMoment.SetWitness.Lower
import Gaussian.RobustBorell.PaperMoment.SetWitness.Quantities
import Gaussian.RobustBorell.PaperMoment.SetWitness.Bridge
import Gaussian.RobustBorell.PaperMoment.BranchBounds
import Gaussian.RobustBorell.PaperMoment.WindowBounds
import Gaussian.RobustBorell.TimeReversal.SmallS.CoefficientFacts
import Gaussian.RobustBorell.TimeReversal.WindowBounds
import Gaussian.RobustBorell.TimeReversal.PowerBounds

/-!
# Deterministic θ-window power bounds for the Section 6 witnesses

On the compact change-of-correlation window `θ ∈ [sin(ε/2), sin ε]` with `ε < 1/4`, the proof of
the set theorem in Mossel–Neeman bounds the Section 6 witness formulas by a uniform small-scale
power law:

`witness ≤ C(ε) * X^(1/2 - 2ε)` for `0 ≤ X ≤ 1`.

This file proves those deterministic bounds for the witness definitions
`section6_paperSameTimeWitnessKminMixed_paper` and `section6_paperSmallSWitnessKminMixed_paper`
in the set case `η = 0`, where `X` is the deficit `δ`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

/-!
## Window facts
-/

lemma theta_pos_of_mem_thetaWindow
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    0 < θ :=
  BorellTexUniform.WitnessPower.theta_pos_of_mem_window (ε := ε) (θ := θ)
    hε hε_lt_piDiv2 hθ

lemma theta_lt_one_of_mem_thetaWindow
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    θ < 1 :=
  BorellTexUniform.WitnessPower.theta_lt_one_of_mem_window (ε := ε) (θ := θ)
    hε hε_lt_piDiv2 hθ

lemma theta_le_eps_of_mem_thetaWindow
    {ε θ : ℝ}
    (hε : 0 < ε)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    θ ≤ ε :=
  BorellTexUniform.WitnessPower.theta_le_eps_of_mem_window (ε := ε) (θ := θ) hε hθ

lemma theta_le_quarter_of_mem_thetaWindow
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    θ ≤ (1 / 4 : ℝ) := by
  have hθ_le_eps : θ ≤ ε := theta_le_eps_of_mem_thetaWindow (ε := ε) (θ := θ) hε hθ
  exact le_trans hθ_le_eps (le_of_lt hε_lt)

lemma baseTime_mem_Icc_of_mem_thetaWindow
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    section6_paperBaseTime θ ∈
      Set.Icc (-Real.log (Real.sin ε)) (-Real.log (Real.sin (ε / 2))) := by
  have hθ_pos : 0 < θ := theta_pos_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have hsin_pos : 0 < Real.sin (ε / 2) :=
    BorellTexUniform.sin_half_pos_of_pos_lt_piDiv2 hε hε_lt_piDiv2
  have hsinε_pos : 0 < Real.sin ε :=
    BorellTexUniform.WitnessPower.sin_pos_of_pos_lt_piDiv2 hε hε_lt_piDiv2
  constructor
  · have hθ_le : θ ≤ Real.sin ε := hθ.2
    have hlog_le : Real.log θ ≤ Real.log (Real.sin ε) := Real.log_le_log hθ_pos hθ_le
    have : -Real.log (Real.sin ε) ≤ -Real.log θ := by
      exact neg_le_neg hlog_le
    simpa [section6_paperBaseTime] using this
  · have hθ_ge : Real.sin (ε / 2) ≤ θ := hθ.1
    have hlog_le : Real.log (Real.sin (ε / 2)) ≤ Real.log θ := Real.log_le_log hsin_pos hθ_ge
    have : -Real.log θ ≤ -Real.log (Real.sin (ε / 2)) := by
      exact neg_le_neg hlog_le
    simpa [section6_paperBaseTime] using this

/-!
## Deterministic `Kmin` lower bound on the θ-window
-/

/-- The constant `(sin(ε/2) / (2π)) · (√6)^{-1} · (c/4)^{24}`, a lower bound for
`section6_K_paperMoment_simplified_lower` (with `Vmin = 1/4`) uniformly over the window
`θ ∈ [sin(ε/2), sin ε]` (`KminWindowConst_le_KminLower_of_mem_thetaWindow`). -/
noncomputable def KminWindowConst (ε : ℝ) : ℝ :=
  (Real.sin (ε / 2) / (2 * Real.pi)) *
    ((Real.sqrt 6) ^ (-(1 : ℝ))) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ)

lemma KminWindowConst_pos
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    0 < KminWindowConst ε := by
  have hsin_pos : 0 < Real.sin (ε / 2) :=
    BorellTexUniform.sin_half_pos_of_pos_lt_piDiv2 hε hε_lt_piDiv2
  have h2pi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hbase_pos : 0 < (c * (1 / 4 : ℝ) : ℝ) :=
    BorellTexUniform.WitnessPower.reverseHolderConst_quarter_pos
  have hpow_pos : 0 < (c * (1 / 4 : ℝ)) ^ (24 : ℝ) := Real.rpow_pos_of_pos hbase_pos _
  have hsqrt6_rpow_pos : 0 < (Real.sqrt 6) ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos hsqrt6_pos _
  have hlead_pos : 0 < (Real.sin (ε / 2) / (2 * Real.pi) : ℝ) := div_pos hsin_pos h2pi_pos
  unfold KminWindowConst
  exact mul_pos (mul_pos hlead_pos hsqrt6_rpow_pos) hpow_pos

lemma KminWindowConst_le_KminLower_of_mem_thetaWindow
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    KminWindowConst ε ≤
      section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
        (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
  have hθ_pos : 0 < θ := theta_pos_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have hθ_le_quarter : θ ≤ (1 / 4 : ℝ) :=
    theta_le_quarter_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt hθ
  have hK_ge :
      (θ / (2 * Real.pi)) * (Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) ≤
        section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
          (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
    have := Gaussian.RobustBorell.BorellTexUniform.WitnessPower.section6_K_paperMoment_simplified_lower_ge_window_simple
      (θ := θ) hθ_pos hθ_le_quarter
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hθ_ge : Real.sin (ε / 2) ≤ θ := hθ.1
  have hconst_nonneg :
      0 ≤ ((Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) : ℝ) := by
    refine mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_
    have : 0 ≤ (c * (1 / 4 : ℝ) : ℝ) :=
      BorellTexUniform.WitnessPower.reverseHolderConst_quarter_nonneg
    exact Real.rpow_nonneg this _
  have hlead :
      Real.sin (ε / 2) / (2 * Real.pi) ≤ θ / (2 * Real.pi) := by
    have h2pi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
    exact div_le_div_of_nonneg_right hθ_ge h2pi_pos.le
  have hmul :
      (Real.sin (ε / 2) / (2 * Real.pi)) *
          ((Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ)) ≤
        (θ / (2 * Real.pi)) *
          ((Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ)) :=
    mul_le_mul_of_nonneg_right hlead hconst_nonneg
  have : KminWindowConst ε ≤
      (θ / (2 * Real.pi)) * (Real.sqrt 6) ^ (-(1 : ℝ)) * (c * (1 / 4 : ℝ)) ^ (24 : ℝ) := by
    simpa [KminWindowConst, mul_assoc, mul_left_comm, mul_comm] using hmul
  exact le_trans this hK_ge

/-!
## Same-time witness bound
-/

/-- The constant `(ε · (-log sin ε))⁻¹ / KminWindowConst ε`, for which
`Δ / K_min ≤ deltaConstWindow ε * X` on the window
(`section6_paperDelta_div_KminLower_le_deltaConstWindow_mul`). -/
noncomputable def deltaConstWindow (ε : ℝ) : ℝ :=
  (ε * (-Real.log (Real.sin ε)))⁻¹ / KminWindowConst ε

/-- The coefficient `max 1 (deltaConstWindow ε) ^ (1/2)` of the same-time witness power bound. -/
noncomputable def sameTimeCcloseWindowConst (ε : ℝ) : ℝ :=
  (max (1 : ℝ) (deltaConstWindow ε)) ^ (1 / 2 : ℝ)

lemma sameTimeCcloseWindowConst_nonneg (ε : ℝ) : 0 ≤ sameTimeCcloseWindowConst ε := by
  have hbase_nonneg : 0 ≤ max (1 : ℝ) (deltaConstWindow ε) := by
    have : (0 : ℝ) ≤ (1 : ℝ) := by norm_num
    exact le_trans this (le_max_left _ _)
  exact Real.rpow_nonneg hbase_nonneg _

lemma deltaConstWindow_nonneg
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    0 ≤ deltaConstWindow ε := by
  have hKpos : 0 < KminWindowConst ε := KminWindowConst_pos (ε := ε) hε hε_lt_piDiv2
  have htpos : 0 < -Real.log (Real.sin ε) :=
    BorellTexUniform.WitnessPower.neg_log_sin_pos_of_pos_lt_piDiv2 (ε := ε) hε hε_lt_piDiv2
  unfold deltaConstWindow
  exact div_nonneg (inv_nonneg.2 (mul_nonneg hε.le htpos.le)) hKpos.le

lemma deltaConstWindow_pos
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    0 < deltaConstWindow ε := by
  have hKpos : 0 < KminWindowConst ε := KminWindowConst_pos (ε := ε) hε hε_lt_piDiv2
  have htpos : 0 < -Real.log (Real.sin ε) :=
    BorellTexUniform.WitnessPower.neg_log_sin_pos_of_pos_lt_piDiv2 (ε := ε) hε hε_lt_piDiv2
  unfold deltaConstWindow
  exact div_pos (inv_pos.2 (mul_pos hε htpos)) hKpos

lemma section6_paperDelta_div_KminLower_le_deltaConstWindow_mul
    {ε θ X : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (hX0 : 0 ≤ X) :
    section6_paperDelta ε θ X 0 /
        section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
          (section6_paperBaseTime θ) (1 / 4 : ℝ) ≤
      deltaConstWindow ε * X := by
  have hθ_pos : 0 < θ := theta_pos_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have hθ1 : θ < 1 := theta_lt_one_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have htBase_pos : 0 < section6_paperBaseTime θ := baseTime_pos_of_theta hθ_pos hθ1
  have hKconst_pos : 0 < KminWindowConst ε := KminWindowConst_pos (ε := ε) hε hε_lt_piDiv2
  have hKconst_le :
      KminWindowConst ε ≤
        section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
          (section6_paperBaseTime θ) (1 / 4 : ℝ) :=
    KminWindowConst_le_KminLower_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_lt hε_lt_piDiv2 hθ

  have htMin_pos : 0 < -Real.log (Real.sin ε) :=
    BorellTexUniform.WitnessPower.neg_log_sin_pos_of_pos_lt_piDiv2 (ε := ε) hε hε_lt_piDiv2
  have htBase_ge :
      -Real.log (Real.sin ε) ≤ section6_paperBaseTime θ :=
    (baseTime_mem_Icc_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ).1
  have hden_pos : 0 < (ε * section6_paperBaseTime θ : ℝ) := mul_pos hε htBase_pos
  have hden_min_pos : 0 < (ε * (-Real.log (Real.sin ε)) : ℝ) := mul_pos hε htMin_pos
  have hden_le : (ε * (-Real.log (Real.sin ε)) : ℝ) ≤ ε * section6_paperBaseTime θ := by
    exact mul_le_mul_of_nonneg_left htBase_ge hε.le
  have hinv_le :
      (1 / (ε * section6_paperBaseTime θ) : ℝ) ≤ (1 / (ε * (-Real.log (Real.sin ε)))) :=
    one_div_le_one_div_of_le hden_min_pos hden_le

  have hΔ_le :
      section6_paperDelta ε θ X 0 ≤ (ε * (-Real.log (Real.sin ε)))⁻¹ * X := by
    -- `Δ = X / (ε * tBase)` and use the `1/den` bound above.
    have htop_sub :
        section6_paperTopTime ε θ - section6_paperBaseTime θ = ε * section6_paperBaseTime θ := by
      simp [section6_paperTopTime, section6_paperBaseTime]
      ring
    unfold section6_paperDelta
    simp only [add_zero, htop_sub]
    have : X / (ε * section6_paperBaseTime θ) ≤ (ε * (-Real.log (Real.sin ε)))⁻¹ * X := by
      have := mul_le_mul_of_nonneg_left hinv_le hX0
      simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using this
    simpa [div_eq_mul_inv, one_div, mul_assoc] using this

  have hK_pos :
      0 < section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
        (section6_paperBaseTime θ) (1 / 4 : ℝ) :=
    lt_of_lt_of_le hKconst_pos hKconst_le

  -- Combine `Δ ≤ (ε tMin)⁻¹ X` with `1/K ≤ 1/Kconst`.
  have hKinv_le :
      (1 /
          section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
            (section6_paperBaseTime θ) (1 / 4 : ℝ) : ℝ) ≤
        (1 / KminWindowConst ε : ℝ) :=
    one_div_le_one_div_of_le hKconst_pos hKconst_le

  have hmain :
      section6_paperDelta ε θ X 0 /
          section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
            (section6_paperBaseTime θ) (1 / 4 : ℝ) ≤
        ((ε * (-Real.log (Real.sin ε)))⁻¹ / KminWindowConst ε) * X := by
    have := mul_le_mul_of_nonneg_left hKinv_le (by
      have : 0 ≤ section6_paperDelta ε θ X 0 := by
        unfold section6_paperDelta
        have htop_sub :
            section6_paperTopTime ε θ - section6_paperBaseTime θ = ε * section6_paperBaseTime θ := by
          simp [section6_paperTopTime, section6_paperBaseTime]
          ring
        simp [htop_sub, div_nonneg hX0 (mul_pos hε htBase_pos).le]
      exact this)
    have hΔ_mul :
        section6_paperDelta ε θ X 0 *
            (1 /
              section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
                (section6_paperBaseTime θ) (1 / 4 : ℝ)) ≤
          ((ε * (-Real.log (Real.sin ε)))⁻¹ * X) *
            (1 /
              section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
                (section6_paperBaseTime θ) (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hΔ_le (by positivity)
    have hΔ_mul' := le_trans hΔ_mul (by
      exact mul_le_mul_of_nonneg_left hKinv_le (by positivity))
    simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using hΔ_mul'
  simpa [deltaConstWindow, div_eq_mul_inv, one_div, mul_assoc] using hmain

/-- Same-time witness power bound: for `0 < ε < 1/4`, `θ ∈ [sin(ε/2), sin ε]`, a time `t₀`
after the base time `-log θ` and `0 ≤ X ≤ 1`, the same-time witness with `η = 0` and deficit `X`
is at most `sameTimeCcloseWindowConst ε * X^(1/2 - 2ε)`. -/
lemma section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow
    {ε θ t₀ X : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
      sameTimeCcloseWindowConst ε * X ^ (1 / 2 - 2 * ε) := by
  have hθ_pos : 0 < θ := theta_pos_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have hθ1 : θ < 1 := theta_lt_one_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have hθ_le_quarter : θ ≤ (1 / 4 : ℝ) :=
    theta_le_quarter_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt hθ

  set r : ℝ := section6_paperR θ
  have hr_pos : 0 < r := BorellTexUniform.paperR_pos (ρ := θ) hθ_pos hθ1
  have hr_nonneg : 0 ≤ r := hr_pos.le

  -- Bound the base `Δ/Kmin`.
  have hΔ_over_Kmin :
      section6_paperDelta ε θ X 0 /
          section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
            (section6_paperBaseTime θ) (1 / 4 : ℝ) ≤
        deltaConstWindow ε * X :=
    section6_paperDelta_div_KminLower_le_deltaConstWindow_mul
      (ε := ε) (θ := θ) (X := X) hε hε_lt hε_lt_piDiv2 hθ hX0

  -- `δPrime ≤ (deltaConst * X)^r`.
  have hδPrime_le :
      section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0) ≤
        (deltaConstWindow ε * X) ^ r := by
    unfold section6_paperMomentDeltaPrimeKmin
    have hV : ((2⁻¹ : ℝ) * 2⁻¹) = (1 / 4 : ℝ) := by norm_num
    simp [r, pow_two, hV]
    have hbase_nonneg :
        0 ≤ (section6_paperDelta ε θ X 0 /
              section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
                (section6_paperBaseTime θ) (1 / 4 : ℝ) : ℝ) := by
      have hK_pos :
          0 < section6_K_paperMoment_simplified_lower θ (section6_paperR θ)
            (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
        have hKconst_pos : 0 < KminWindowConst ε := KminWindowConst_pos (ε := ε) hε hε_lt_piDiv2
        have hKconst_le :=
          KminWindowConst_le_KminLower_of_mem_thetaWindow
            (ε := ε) (θ := θ) hε hε_lt hε_lt_piDiv2 hθ
        exact lt_of_lt_of_le hKconst_pos hKconst_le
      exact div_nonneg (section6_paperDelta_nonneg hε hθ_pos hθ1 hX0) hK_pos.le
    have := Real.rpow_le_rpow hbase_nonneg hΔ_over_Kmin hr_nonneg
    simpa [mul_assoc] using this

  -- `Eclose(η=0) ≤ √δPrime` by dropping all factors `≤ 1` on the window.
  have hEclose_le :
      section6_paperMomentEclose (η := 0) (ρ := θ) (t := t₀) (r := r)
          (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0
            (section6_paperDelta ε θ X 0)) ≤
        Real.sqrt
          (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0
            (section6_paperDelta ε θ X 0)) := by
    simpa [r] using
      (section6_paperMomentEclose_le_sqrt_deltaPrime_of_mem_thetaWindow
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X)
        hε hε_lt hθ_pos hθ1 hθ_le_quarter ht₀_left hX0)

  have hclose_def :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X =
        (section6_paperMomentEclose (η := 0) (ρ := θ) (t := t₀) (r := r)
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0))) ^
          (1 / (1 + ε)) := by
    simp [section6_paperSameTimeWitnessKminMixed_paper, section6_paperMomentCloseTRKmin_paper,
      section6_paperMomentCloseTR_paper, r]

  -- `closeTR ≤ δPrime^(1/(2(1+ε))) ≤ (deltaConst · X)^(r/(2(1+ε)))`.
  have hclose_le :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        (deltaConstWindow ε * X) ^ (r / (2 * (1 + ε))) := by
    rw [hclose_def]
    have hE_nonneg :
        0 ≤ section6_paperMomentEclose (η := 0) (ρ := θ) (t := t₀) (r := r)
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0)) :=
      section6_paperMomentEclose_nonneg (η := 0) (ρ := θ) (t := t₀) (r := r)
        (δPrime := section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0))
    have hexp_nonneg : 0 ≤ (1 / (1 + ε) : ℝ) := by
      exact BorellTexUniform.WitnessPower.one_div_one_add_nonneg_of_pos hε
    have h1 : (section6_paperMomentEclose (η := 0) (ρ := θ) (t := t₀) (r := r)
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0))) ^
          (1 / (1 + ε)) ≤
        (Real.sqrt
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0))) ^
          (1 / (1 + ε)) :=
      Real.rpow_le_rpow hE_nonneg hEclose_le hexp_nonneg
    have h2 :
        (Real.sqrt
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0))) ^
          (1 / (1 + ε)) =
        (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0)) ^
          ((1 + ε)⁻¹ * (2⁻¹ : ℝ)) := by
      have hδ_nonneg :
          0 ≤ section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0
              (section6_paperDelta ε θ X 0) :=
        section6_paperMomentDeltaPrimeKmin_nonneg (ε := ε) (θ := θ) (X := X) (r := r)
          hε hθ_pos hθ1 hX0
      rw [Real.sqrt_eq_rpow]
      have hrewrite :
          (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 (section6_paperDelta ε θ X 0) ^
              (1 / 2 : ℝ)) ^ (1 / (1 + ε)) =
            section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0
                (section6_paperDelta ε θ X 0) ^ ((1 / 2 : ℝ) * (1 / (1 + ε))) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Real.rpow_mul hδ_nonneg (1 / 2 : ℝ) (1 / (1 + ε))).symm
      have : ((1 / 2 : ℝ) * (1 / (1 + ε))) = ((1 + ε)⁻¹ * (2⁻¹ : ℝ)) := by
        simp [one_div, mul_comm]
      simpa [this, mul_assoc, mul_left_comm, mul_comm] using hrewrite
    rw [h2] at h1
    have hδ_nonneg :
        0 ≤ section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0
            (section6_paperDelta ε θ X 0) :=
      section6_paperMomentDeltaPrimeKmin_nonneg (ε := ε) (θ := θ) (X := X) (r := r)
        hε hθ_pos hθ1 hX0
    have hp_nonneg : (0 : ℝ) ≤ ((1 + ε)⁻¹ * (2⁻¹ : ℝ)) := by
      have hInvNonneg : 0 ≤ (1 + ε)⁻¹ := by
        simpa [one_div] using
          BorellTexUniform.WitnessPower.one_div_one_add_nonneg_of_pos hε
      have htwoInvNonneg : (0 : ℝ) ≤ (2⁻¹ : ℝ) := by
        norm_num
      exact mul_nonneg hInvNonneg htwoInvNonneg
    have := Real.rpow_le_rpow hδ_nonneg hδPrime_le hp_nonneg
    -- `(a^r)^(1/(2(1+ε))) = a^(r/(2(1+ε)))`
    have ha_nonneg : 0 ≤ (deltaConstWindow ε * X : ℝ) :=
      mul_nonneg (deltaConstWindow_nonneg (ε := ε) hε hε_lt_piDiv2) hX0
    have hsimp :
        ((deltaConstWindow ε * X) ^ r) ^ ((1 + ε)⁻¹ * (2⁻¹ : ℝ)) =
          (deltaConstWindow ε * X) ^ (r / (2 * (1 + ε))) := by
      have hrewrite1 :
          ((deltaConstWindow ε * X) ^ r) ^ ((1 + ε)⁻¹ * (2⁻¹ : ℝ)) =
            (deltaConstWindow ε * X) ^ (r * ((1 + ε)⁻¹ * (2⁻¹ : ℝ))) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Real.rpow_mul ha_nonneg r ((1 + ε)⁻¹ * (2⁻¹ : ℝ))).symm
      have hrewrite2 :
          r * ((1 + ε)⁻¹ * (2⁻¹ : ℝ)) = (r / (2 * (1 + ε)) : ℝ) := by
        simp [div_eq_mul_inv, mul_assoc, mul_comm]
      simpa [hrewrite2] using hrewrite1
    exact le_trans h1 (by simpa [hsimp] using this)

  -- Replace exponent `r/(2(1+ε))` by `1/2 - 2ε` on `0 ≤ X ≤ 1`.
  have hθ_le_eps : θ ≤ ε := theta_le_eps_of_mem_thetaWindow (ε := ε) (θ := θ) hε hθ
  have hexp_lower :
      (1 - 4 * ε : ℝ) ≤ r / (1 + ε) :=
    BorellTexUniform.paperR_div_one_add_eps_ge_one_sub_four_eps_of_sq_le
      (ε := ε) (θ := θ) hε hε_lt hθ_pos hθ_le_eps
  have hexp_main : (1 / 2 - 2 * ε : ℝ) ≤ r / (2 * (1 + ε)) := by
    have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hexp_lower hhalf
    have hmul' := hmul
    ring_nf at hmul'
    simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm,
      add_comm] using hmul'

  set Cclose : ℝ := sameTimeCcloseWindowConst ε
  have hδConst_le : deltaConstWindow ε ≤ max (1 : ℝ) (deltaConstWindow ε) := le_max_right _ _
  have hδConst_nonneg : 0 ≤ deltaConstWindow ε :=
    deltaConstWindow_nonneg (ε := ε) hε hε_lt_piDiv2
  have hCclose_nonneg : 0 ≤ Cclose := by
    simpa [Cclose] using sameTimeCcloseWindowConst_nonneg (ε := ε)

  have hconst_part :
      (deltaConstWindow ε) ^ (r / (2 * (1 + ε))) ≤ Cclose := by
    have hbase_le : deltaConstWindow ε ≤ max (1 : ℝ) (deltaConstWindow ε) := hδConst_le
    have hexp_nonneg :
        0 ≤ (r / (2 * (1 + ε)) : ℝ) := by
      exact div_nonneg hr_nonneg (by positivity)
    have hmono := Real.rpow_le_rpow hδConst_nonneg hbase_le hexp_nonneg
    have hbase_ge_one : (1 : ℝ) ≤ max (1 : ℝ) (deltaConstWindow ε) := le_max_left _ _
    have hexp_le_half : (r / (2 * (1 + ε)) : ℝ) ≤ (1 / 2 : ℝ) := by
      have hr_le_one : r ≤ 1 := le_of_lt (by
        simpa [r] using (BorellTexUniform.paperR_lt_one (ρ := θ) hθ_pos hθ1))
      have hstep1 :
          r / (2 * (1 + ε)) ≤ 1 / (2 * (1 + ε)) :=
        div_le_div_of_nonneg_right hr_le_one (by positivity)
      have hstep2 :
          (1 : ℝ) / (2 * (1 + ε)) ≤ (1 / 2 : ℝ) :=
        BorellTexUniform.WitnessPower.one_div_two_mul_one_add_eps_le_half hε
      exact le_trans hstep1 hstep2
    have hpow :
        (max (1 : ℝ) (deltaConstWindow ε)) ^ (r / (2 * (1 + ε))) ≤
          (max (1 : ℝ) (deltaConstWindow ε)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase_ge_one hexp_le_half
    calc
      (deltaConstWindow ε) ^ (r / (2 * (1 + ε)))
          ≤ (max (1 : ℝ) (deltaConstWindow ε)) ^ (r / (2 * (1 + ε))) := hmono
      _ ≤ (max (1 : ℝ) (deltaConstWindow ε)) ^ (1 / 2 : ℝ) := hpow
      _ = Cclose := by simp [Cclose, sameTimeCcloseWindowConst]

  have hXexp :
      X ^ (r / (2 * (1 + ε))) ≤ X ^ (1 / 2 - 2 * ε) := by
    have hp_nonneg : 0 ≤ (1 / 2 - 2 * ε : ℝ) :=
      BorellTexUniform.WitnessPower.half_sub_two_mul_eps_nonneg (ε := ε) hε_lt
    exact Real.rpow_le_rpow_of_exponent_ge' hX0 hX1 hp_nonneg hexp_main

  have hmul_split :
      (deltaConstWindow ε * X) ^ (r / (2 * (1 + ε))) =
        (deltaConstWindow ε) ^ (r / (2 * (1 + ε))) * X ^ (r / (2 * (1 + ε))) := by
    exact Real.mul_rpow hδConst_nonneg hX0

  have hmain :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        Cclose * X ^ (1 / 2 - 2 * ε) := by
    calc
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X
          ≤ (deltaConstWindow ε * X) ^ (r / (2 * (1 + ε))) := hclose_le
      _ = (deltaConstWindow ε) ^ (r / (2 * (1 + ε))) * X ^ (r / (2 * (1 + ε))) := hmul_split
      _ ≤ Cclose * X ^ (1 / 2 - 2 * ε) := by
          have := mul_le_mul hconst_part hXexp (Real.rpow_nonneg hX0 _) hCclose_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
  simpa [Cclose, sameTimeCcloseWindowConst] using hmain

/-!
## A uniform `smallS_Csync` bound on the `θ`-window
-/

/-- An explicit upper bound for the small-`s` synchronization constant
`smallS_Csync (-log θ)` uniformly over the window `θ ∈ [sin(ε/2), sin ε]`, i.e. over base times
in `[-log sin ε, -log sin(ε/2)]` (`smallS_Csync_baseTime_le_CsyncWindowConst`). -/
noncomputable def CsyncWindowConst (ε : ℝ) : ℝ :=
  max 4 (4 *
    (max
      (max
        ((2 * Real.pi) / k_t ((-Real.log (Real.sin (ε / 2))) + 1))
        ((Real.sqrt (2 * NormNoiseSensPaper.FppUb (2 * (-Real.log (Real.sin ε))))) *
          ((2 * Real.pi) / k_t ((-Real.log (Real.sin (ε / 2))) + 1))))
      (2 / (1 - Real.exp (-2 * (-Real.log (Real.sin ε)))))) + 4)

lemma smallS_Csync_baseTime_le_CsyncWindowConst
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    smallS_Csync (section6_paperBaseTime θ) ≤ CsyncWindowConst ε := by
  have ht_mem :=
    baseTime_mem_Icc_of_mem_thetaWindow (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have htMin_pos : 0 < (-Real.log (Real.sin ε)) :=
    BorellTexUniform.WitnessPower.neg_log_sin_pos_of_pos_lt_piDiv2 (ε := ε) hε hε_lt_piDiv2
  have h :=
    BorellTexUniform.small_s_synchronization_paper_C_le_of_mem_Icc
      (t := section6_paperBaseTime θ)
      (tMin := -Real.log (Real.sin ε))
      (tMax := -Real.log (Real.sin (ε / 2)))
      htMin_pos ht_mem
  simpa [smallS_Csync, CsyncWindowConst, mul_assoc, mul_left_comm, mul_comm] using h

/-!
## Small-s witness bound

We bound the small-s witness `section6_paperSmallSWitnessKminMixed_paper` using:

* the same-time witness power bound above, and
* the window bound `smallS_Csync (tBase θ) ≤ CsyncWindowConst ε`
  (`smallS_Csync_baseTime_le_CsyncWindowConst`).
-/

lemma gaussianIsoProfile_half_le_one : gaussianIsoProfile (1 / 2 : ℝ) ≤ 1 := by
  have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  -- `gaussianIsoProfile (1/2) = stdNormalPDF 0` and `stdNormalPDF_le_one`.
  rw [gaussianIsoProfile_of_mem_Ioo hu]
  simpa [stdNormalQuantile_half] using (stdNormalPDF_le_one (stdNormalQuantile (1 / 2 : ℝ)))

/-- The square `I(1/2)²` of the Gaussian isoperimetric profile `I` at `1/2`. -/
noncomputable def baseIsoHalf : ℝ :=
  gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)

/-- The coefficient `(Csync / I(1/2)^{2 Csync}) · (sameTimeCcloseWindowConst ε + 1)` of the
small-`s` witness power bound, with `Csync = CsyncWindowConst ε` and `I(1/2)² = baseIsoHalf`. -/
noncomputable def smallSWitnessCcloseWindowConst (ε : ℝ) : ℝ :=
  (CsyncWindowConst ε / (baseIsoHalf ^ (CsyncWindowConst ε))) *
    (sameTimeCcloseWindowConst ε + 1)

lemma smallSWitnessCcloseWindowConst_nonneg (ε : ℝ) : 0 ≤ smallSWitnessCcloseWindowConst ε := by
  have hCsync_nonneg : 0 ≤ CsyncWindowConst ε := by
    dsimp [CsyncWindowConst]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 4) (le_max_left _ _)
  have hbaseIso_pos : 0 < baseIsoHalf := by
    have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpos : 0 < gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_pos hu
    simpa [baseIsoHalf] using mul_pos hpos hpos
  have hden_pos : 0 < baseIsoHalf ^ (CsyncWindowConst ε) :=
    Real.rpow_pos_of_pos hbaseIso_pos _
  have hfrac_nonneg : 0 ≤ CsyncWindowConst ε / (baseIsoHalf ^ (CsyncWindowConst ε)) :=
    div_nonneg hCsync_nonneg (le_of_lt hden_pos)
  have hsum_nonneg : 0 ≤ sameTimeCcloseWindowConst ε + 1 := by
    have : 0 ≤ sameTimeCcloseWindowConst ε := sameTimeCcloseWindowConst_nonneg (ε := ε)
    exact BorellTexUniform.WitnessPower.add_one_nonneg_of_nonneg this
  exact mul_nonneg hfrac_nonneg hsum_nonneg

/-- Small-`s` witness power bound: under the hypotheses of the same-time bound, the small-`s`
witness with `η = 0` and deficit `X` is at most
`smallSWitnessCcloseWindowConst ε * X^(1/2 - 2ε)`. -/
lemma section6_paperSmallSWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow
    {ε θ t₀ X : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
      smallSWitnessCcloseWindowConst ε * X ^ (1 / 2 - 2 * ε) := by
  set Cclose : ℝ := sameTimeCcloseWindowConst ε
  have hCclose0 : 0 ≤ Cclose := by
    simpa [Cclose] using sameTimeCcloseWindowConst_nonneg (ε := ε)
  have hclose_le :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        Cclose * X ^ (1 / 2 - 2 * ε) := by
    simpa [Cclose] using
      (section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X)
        hε hε_lt hε_lt_piDiv2 hθ ht₀_left hX0 hX1)

  -- `X ≤ X^(1/2 - 2ε)` on `0 ≤ X ≤ 1` (since `1/2 - 2ε ≤ 1`).
  have hδ_le :
      X ≤ X ^ (1 / 2 - 2 * ε) := by
    have hp_nonneg : 0 ≤ (1 / 2 - 2 * ε : ℝ) :=
      BorellTexUniform.WitnessPower.half_sub_two_mul_eps_nonneg (ε := ε) hε_lt
    have hp_le_one : (1 / 2 - 2 * ε : ℝ) ≤ 1 :=
      BorellTexUniform.WitnessPower.half_sub_two_mul_eps_le_one hε.le
    have : X ^ (1 : ℝ) ≤ X ^ (1 / 2 - 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge' hX0 hX1 hp_nonneg hp_le_one
    simpa [Real.rpow_one] using this

  -- bound `smallS_Csync` uniformly on the base-time `θ`-window
  set CsyncMax : ℝ := CsyncWindowConst ε
  have hCsync_le :
      smallS_Csync (section6_paperBaseTime θ) ≤ CsyncMax := by
    simpa [CsyncMax] using
      (smallS_Csync_baseTime_le_CsyncWindowConst (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ)

  -- Uniform bound on the coefficient `Csync / baseIso ^ Csync` over the window.
  set baseIso : ℝ := gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)
  have hbaseIso_nonneg : 0 ≤ baseIso := by
    have h0 : 0 ≤ gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_nonneg _
    exact mul_nonneg h0 h0
  have hbaseIso_le_one : baseIso ≤ 1 := by
    have hI : gaussianIsoProfile (1 / 2 : ℝ) ≤ 1 := gaussianIsoProfile_half_le_one
    have h0 : 0 ≤ gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_nonneg _
    have : gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ) ≤ (1 : ℝ) * 1 :=
      mul_le_mul hI hI h0 (by norm_num)
    simpa [baseIso, one_mul] using this

  have hcoef_le :
      (smallS_Csync (section6_paperBaseTime θ) /
          (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) ≤
        (CsyncMax / (baseIso ^ CsyncMax) : ℝ) := by
    set a : ℝ := smallS_Csync (section6_paperBaseTime θ)
    have ha_nonneg : 0 ≤ a := (smallS_Csync_pos _).le
    have hCsyncMax_nonneg : 0 ≤ CsyncMax := by
      dsimp [CsyncMax, CsyncWindowConst]
      have : (0 : ℝ) ≤ 4 := by norm_num
      exact le_trans this (le_max_left _ _)
    have hbaseIso_pos : 0 < baseIso := by
      have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      have hpos : 0 < gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_pos hu
      exact mul_pos hpos hpos
    have hpow_le : baseIso ^ CsyncMax ≤ baseIso ^ a := by
      have := Real.rpow_le_rpow_of_exponent_ge hbaseIso_pos hbaseIso_le_one (by simpa [a] using hCsync_le)
      simpa [a] using this
    exact smallS_coefficient_le_of_bounds hbaseIso_pos hbaseIso_le_one hCsyncMax_nonneg
      (by simpa [a] using hCsync_le)

  -- Now bound `εcloseTR + X` by `(Cclose + 1) * X^p`.
  have hp_nonneg : 0 ≤ (1 / 2 - 2 * ε : ℝ) :=
    BorellTexUniform.WitnessPower.half_sub_two_mul_eps_nonneg (ε := ε) hε_lt
  have hsum_le :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X + X ≤
        (Cclose + 1) * X ^ (1 / 2 - 2 * ε) := by
    calc
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X + X
          ≤ Cclose * X ^ (1 / 2 - 2 * ε) + 1 * X ^ (1 / 2 - 2 * ε) := by
              exact add_le_add hclose_le (by
                have : X ≤ X ^ (1 / 2 - 2 * ε) := hδ_le
                simpa [one_mul] using this)
      _ = (Cclose + 1) * X ^ (1 / 2 - 2 * ε) := by ring

  set Csmall : ℝ := smallSWitnessCcloseWindowConst ε
  have hCsmall_nonneg : 0 ≤ Csmall := by
    simpa [Csmall] using smallSWitnessCcloseWindowConst_nonneg (ε := ε)

  -- The small-`s` witness in terms of the same-time `closeTR` witness.
  have hcloseTR_eq :
      section6_paperMomentCloseTRKmin_paper 0 θ (section6_paperBaseTime θ) t₀ (section6_paperR θ) ε
          (section6_paperDelta ε θ X 0) =
        section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X := by
    simp [section6_paperSameTimeWitnessKminMixed_paper, section6_paperMomentCloseTRKmin_paper]

  have hcloseTR_nonneg :
      0 ≤ section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X := by
    -- `closeTR_paper` is a real power of a nonnegative `Eclose`.
    have hmin : min (0 : ℝ) (1 / 4 : ℝ) = 0 := by simp
    unfold section6_paperSameTimeWitnessKminMixed_paper section6_paperMomentCloseTRKmin_paper
      section6_paperMomentCloseTR_paper
    simp
    exact Real.rpow_nonneg
      (section6_paperMomentEclose_nonneg (η := 0) (ρ := θ) (t := t₀) (r := section6_paperR θ)
        (δPrime :=
          section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
            (section6_paperDelta ε θ X 0)))
      _

  have hsmallS_le :
      section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        (smallS_Csync (section6_paperBaseTime θ) /
            (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) *
          (section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X + X) := by
    -- This is the definitional inequality `smallSSetWitnessMeanHalf ≤ coef * (εclose + δ)`.
    unfold section6_paperSmallSWitnessKminMixed_paper section6_paperMomentSmallSWitnessMeanHalf_paper
    simp [hcloseTR_eq, baseIso]
    simpa [mul_assoc] using
      (Gaussian.RobustBorell.BorellTexUniform.smallSSetWitnessMeanHalf_le_mul_add (t := section6_paperBaseTime θ)
        (ε₁ := section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X) (ε₂ := X)
        hcloseTR_nonneg hX0)

  have hcoef_le' :
      (smallS_Csync (section6_paperBaseTime θ) /
            (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) ≤
        (CsyncMax / (baseIso ^ CsyncMax) : ℝ) := hcoef_le

  have hmain :
      section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        (CsyncMax / (baseIso ^ CsyncMax) : ℝ) *
          ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) := by
    have hsum_nonneg : 0 ≤ (Cclose + 1) * X ^ (1 / 2 - 2 * ε) := by
      have : 0 ≤ Cclose + 1 :=
        BorellTexUniform.WitnessPower.add_one_nonneg_of_nonneg hCclose0
      exact mul_nonneg this (Real.rpow_nonneg hX0 _)
    refine le_trans hsmallS_le ?_
    have hstep1 :
        (smallS_Csync (section6_paperBaseTime θ) /
              (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) *
            (section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X + X) ≤
          (smallS_Csync (section6_paperBaseTime θ) /
              (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) *
            ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) :=
      mul_le_mul_of_nonneg_left hsum_le (by
        have hden_pos : 0 < baseIso ^ (smallS_Csync (section6_paperBaseTime θ)) := by
          have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
          have hpos : 0 < gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_pos hu
          have hbase_pos : 0 < baseIso := mul_pos hpos hpos
          exact Real.rpow_pos_of_pos hbase_pos _
        exact div_nonneg (smallS_Csync_pos _).le (le_of_lt hden_pos))
    have hstep2 :
        (smallS_Csync (section6_paperBaseTime θ) /
              (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) *
            ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) ≤
          (CsyncMax / (baseIso ^ CsyncMax) : ℝ) *
            ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) :=
      mul_le_mul_of_nonneg_right hcoef_le' hsum_nonneg
    exact le_trans hstep1 hstep2

  -- Absorb the constants into `Csmall`.
  have hCsmall_eq :
      (CsyncMax / (baseIso ^ CsyncMax) : ℝ) * (Cclose + 1) = Csmall := by
    simp only [one_div, smallSWitnessCcloseWindowConst, baseIsoHalf, CsyncMax, baseIso, Cclose,
      Csmall]
  have : (CsyncMax / (baseIso ^ CsyncMax) : ℝ) * ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) =
      Csmall * X ^ (1 / 2 - 2 * ε) := by
    calc
      (CsyncMax / (baseIso ^ CsyncMax) : ℝ) * ((Cclose + 1) * X ^ (1 / 2 - 2 * ε))
          = ((CsyncMax / (baseIso ^ CsyncMax) : ℝ) * (Cclose + 1)) * X ^ (1 / 2 - 2 * ε) := by
              ring
      _ = Csmall * X ^ (1 / 2 - 2 * ε) := by simp [hCsmall_eq]
  have this' :
      (CsyncMax / (baseIso ^ CsyncMax) : ℝ) * ((Cclose + 1) * X ^ (2⁻¹ - 2 * ε)) =
        Csmall * X ^ (2⁻¹ - 2 * ε) := by
    simpa using this
  have hmain' :
      section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        Csmall * X ^ (1 / 2 - 2 * ε) := by
    simpa [this'] using hmain
  simpa [Csmall] using hmain'

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
