import Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds
import Gaussian.RobustBorell.PaperMoment.PowerArithmetic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# θ-window witness bounds with a nonzero regularization error

The set theorem of `Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main` runs the Section 6
witness estimates of Mossel–Neeman with an explicit regularization error `η > 0`. For the final
theorem `η` is chosen as a function of the transferred deficit `X`, and deterministic θ-window
bounds are needed.

This file proves that, when `η ≤ 1/4`, the same-time witness at regularization level `η` is
controlled by

* an `η`-term `η^(1/(2(1+ε)))`, and
* the constant multiple `2^24` of the `η = 0` witness at deficit `X + η`

(`section6_paperSameTimeWitnessKminMixed_paper_le_eta_term_add_const_mul_eta0`). This reduces the
window bounds for `η ≤ X` to the `η = 0` θ-window power bounds of
`Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

/-- The coefficient `1 + 2^24 · sameTimeCcloseWindowConst ε · 2^(1/2 - 2ε)` of the same-time
witness power bound for `0 ≤ η ≤ X`. -/
noncomputable def sameTimeCcloseWindowConst_eta (ε : ℝ) : ℝ :=
  (1 : ℝ) +
    (2 : ℝ) ^ (24 : ℝ) *
      (sameTimeCcloseWindowConst ε * (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ))

lemma sameTimeCcloseWindowConst_eta_nonneg (ε : ℝ) : 0 ≤ sameTimeCcloseWindowConst_eta ε := by
  have h0 : 0 ≤ (1 : ℝ) := by norm_num
  have h2pow0 : 0 ≤ (2 : ℝ) ^ (24 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hclose0 : 0 ≤ sameTimeCcloseWindowConst ε := sameTimeCcloseWindowConst_nonneg (ε := ε)
  have hpow0 : 0 ≤ (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ) := Real.rpow_nonneg (by norm_num) _
  have : 0 ≤ sameTimeCcloseWindowConst ε * (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ) := mul_nonneg hclose0 hpow0
  exact add_nonneg h0 (mul_nonneg h2pow0 this)

/-- The coefficient `(Csync / I(1/2)^{2 Csync}) · (sameTimeCcloseWindowConst_eta ε + 1)` of the
small-`s` witness power bound for `0 ≤ η ≤ X`, with `Csync = CsyncWindowConst ε`. -/
noncomputable def smallSWitnessCcloseWindowConst_eta (ε : ℝ) : ℝ :=
  (CsyncWindowConst ε / (baseIsoHalf ^ (CsyncWindowConst ε))) *
    (sameTimeCcloseWindowConst_eta ε + 1)

lemma smallSWitnessCcloseWindowConst_eta_nonneg (ε : ℝ) : 0 ≤ smallSWitnessCcloseWindowConst_eta ε := by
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
  have hsum_nonneg : 0 ≤ sameTimeCcloseWindowConst_eta ε + 1 := by
    have : 0 ≤ sameTimeCcloseWindowConst_eta ε := sameTimeCcloseWindowConst_eta_nonneg (ε := ε)
    exact BorellTexUniform.WitnessPower.add_one_nonneg_of_nonneg this
  exact mul_nonneg hfrac_nonneg hsum_nonneg

lemma KminLower_one_sixteenth_eq_quarter_rpow_mul
    (θ r tLeft : ℝ) :
    section6_K_paperMoment_simplified_lower θ r tLeft (1 / 16 : ℝ) =
      (1 / 4 : ℝ) ^ (section6_paperMomentExponentUpper θ tLeft) *
        section6_K_paperMoment_simplified_lower θ r tLeft (1 / 4 : ℝ) := by
  -- Only the `Vmin`-factor changes.
  unfold section6_K_paperMoment_simplified_lower
  set exp : ℝ := section6_paperMomentExponentUpper θ tLeft
  have hc_nonneg : 0 ≤ (c : ℝ) := reverseHolderConst_pos.le
  have hquarter_nonneg : 0 ≤ (1 / 4 : ℝ) := by norm_num
  have hcq_nonneg : 0 ≤ (c * (1 / 4 : ℝ) : ℝ) := mul_nonneg hc_nonneg (by norm_num)
  have hfact : (c * (1 / 16 : ℝ) : ℝ) = (1 / 4 : ℝ) * (c * (1 / 4 : ℝ)) := by ring
  rw [hfact]
  rw [Real.mul_rpow hquarter_nonneg hcq_nonneg]
  ac_rfl

lemma KminLower_one_sixteenth_ge_quarter_pow_twentyFour_mul
    {θ r : ℝ}
    (hθ_pos : 0 < θ) (hθ1 : θ < 1)
    (hθ_le_quarter : θ ≤ (1 / 4 : ℝ)) :
    section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 16 : ℝ) ≥
      (1 / 4 : ℝ) ^ (24 : ℝ) *
        section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
  have hexp_le :
      section6_paperMomentExponentUpper θ (section6_paperBaseTime θ) ≤ (24 : ℝ) :=
    paperMomentExponentUpper_baseTime_le_twentyFour (θ := θ) hθ_pos hθ_le_quarter
  have hexp_nonneg :
      0 ≤ section6_paperMomentExponentUpper θ (section6_paperBaseTime θ) := by
    unfold section6_paperMomentExponentUpper
    refine mul_nonneg (sq_nonneg _) ?_
    have : 0 ≤ (6 / (1 + θ) : ℝ) := by
      have hden_pos : 0 < (1 + θ : ℝ) :=
        BorellTexUniform.WitnessPower.one_add_pos_of_pos_right hθ_pos
      exact div_nonneg (by norm_num) hden_pos.le
    exact this
  have hpow_le :
      (1 / 4 : ℝ) ^ (24 : ℝ) ≤
        (1 / 4 : ℝ) ^ (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) := by
    have hbase0 : 0 ≤ (1 / 4 : ℝ) := by norm_num
    have hbase1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
    exact Real.rpow_le_rpow_of_exponent_ge' hbase0 hbase1 hexp_nonneg hexp_le
  have hK_eq :
      section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 16 : ℝ) =
        (1 / 4 : ℝ) ^ (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) *
          section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) :=
    KminLower_one_sixteenth_eq_quarter_rpow_mul (θ := θ) (r := r) (tLeft := section6_paperBaseTime θ)
  have hK14_nonneg :
      0 ≤ section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
    have hpos :
        0 < section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
      exact section6_K_paperMoment_simplified_lower_pos (ρ := θ) (r := r)
        (tLeft := section6_paperBaseTime θ) (Vmin := (1 / 4 : ℝ)) ⟨hθ_pos, hθ1⟩ (by norm_num)
    exact hpos.le
  have htmp :
      (1 / 4 : ℝ) ^ (24 : ℝ) *
          section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) ≤
        (1 / 4 : ℝ) ^ (section6_paperMomentExponentUpper θ (section6_paperBaseTime θ)) *
          section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right hpow_le hK14_nonneg
  have h' :
      (1 / 4 : ℝ) ^ (24 : ℝ) *
          section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) ≤
        section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 16 : ℝ) := by
    rw [hK_eq]
    exact htmp
  simpa [ge_iff_le] using h'

/-- For `0 < θ ≤ 1/4`, `0 ≤ X` and `0 ≤ η ≤ 1/4`, the same-time witness at regularization error
`η` is at most `η^(1/(2(1+ε))) + 2^24 · w₀`, where `w₀` is the `η = 0` same-time witness at
deficit `X + η`. -/
lemma section6_paperSameTimeWitnessKminMixed_paper_le_eta_term_add_const_mul_eta0
    {ε θ t₀ X η : ℝ}
    (hε : 0 < ε)
    (hθ_pos : 0 < θ) (hθ1 : θ < 1)
    (hθ_le_quarter : θ ≤ (1 / 4 : ℝ))
    (hX0 : 0 ≤ X) (hη0 : 0 ≤ η) (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
      η ^ (1 / (2 * (1 + ε))) +
        (2 : ℝ) ^ (24 : ℝ) *
          section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) := by
  set r : ℝ := section6_paperR θ
  have hr_pos : 0 < r := BorellTexUniform.paperR_pos (ρ := θ) hθ_pos hθ1
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hr_le_one : r ≤ 1 := le_of_lt (BorellTexUniform.paperR_lt_one (ρ := θ) hθ_pos hθ1)
  set p : ℝ := 1 / (1 + ε)
  have hp0 : 0 ≤ p := by
    simpa [p] using BorellTexUniform.WitnessPower.one_div_one_add_nonneg_of_pos hε
  have hp1 : p ≤ 1 := by
    simpa [p] using BorellTexUniform.WitnessPower.one_div_one_add_le_one_of_pos hε

  have hη_le_inv4 : η ≤ (4⁻¹ : ℝ) := by
    simpa [one_div] using hη_le_quarter
  have hη_min : min η (4⁻¹ : ℝ) = η := by
    simpa using (min_eq_left hη_le_inv4)

  -- Let `Δ` be the transferred deficit parameter.
  set Δ : ℝ := section6_paperDelta ε θ X η

  have hΔ_nonneg : 0 ≤ Δ := by
    unfold Δ section6_paperDelta
    have hden_pos : 0 < section6_paperTopTime ε θ - section6_paperBaseTime θ := by
      -- `top - base = ε * baseTime` and baseTime is positive for `0 < θ < 1`.
      have htBase_pos : 0 < section6_paperBaseTime θ := baseTime_pos_of_theta (θ := θ) hθ_pos hθ1
      have htop_sub :
          section6_paperTopTime ε θ - section6_paperBaseTime θ = ε * section6_paperBaseTime θ := by
        simp [section6_paperTopTime, section6_paperBaseTime]; ring
      simpa [htop_sub] using mul_pos hε htBase_pos
    have hnum_nonneg : 0 ≤ X + η := add_nonneg hX0 hη0
    exact div_nonneg hnum_nonneg hden_pos.le

  -- Compare the `Kmin` term at `((1/2 - η)^2)` against the `η = 0` baseline `1/4`,
  -- via the universal lower bound `1/16`.
  have hVmin_ge : (1 / 16 : ℝ) ≤ ((1 / 2 : ℝ) - η) ^ 2 := by
    exact BorellTexUniform.WitnessPower.one_sixteenth_le_sq_half_sub_of_le_quarter hη_le_quarter
  have hK_ge_116 :
      section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2) ≥
        section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 16 : ℝ) := by
    have htBase_pos : 0 < section6_paperBaseTime θ := baseTime_pos_of_theta (θ := θ) hθ_pos hθ1
    have hmono :=
      section6_K_paperMoment_simplified_lower_le_of_Vmin_le
        (ρ := θ) (r := r) (tLeft := section6_paperBaseTime θ) (Vmin := (1 / 16 : ℝ))
        (Vmin' := ((1 / 2 : ℝ) - η) ^ 2)
        (hρ := hθ_pos.le) (htLeft := htBase_pos)
        (hVmin_nonneg := by norm_num) (hVmin_le := hVmin_ge)
    simpa [ge_iff_le] using hmono
  have hK116_ge_scaled :
      section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 16 : ℝ) ≥
        (1 / 4 : ℝ) ^ (24 : ℝ) *
          section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) :=
    KminLower_one_sixteenth_ge_quarter_pow_twentyFour_mul
      (θ := θ) (r := r) (hθ_pos := hθ_pos) (hθ1 := hθ1) (hθ_le_quarter := hθ_le_quarter)
  have hK_ge_scaled :
      section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2) ≥
        (1 / 4 : ℝ) ^ (24 : ℝ) *
          section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
    exact ge_trans hK_ge_116 hK116_ge_scaled

  -- Upper bound the δPrime term by a constant multiple of the `η = 0` δPrime at parameter `Δ`.
  have hK14_pos :
      0 < section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
    exact section6_K_paperMoment_simplified_lower_pos (ρ := θ) (r := r)
      (tLeft := section6_paperBaseTime θ) (Vmin := (1 / 4 : ℝ)) ⟨hθ_pos, hθ1⟩ (by norm_num)
  have hKη_pos :
      0 < section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2) := by
    have : 0 < ((1 / 2 : ℝ) - η) ^ 2 := by
      have : 0 < (1 / 2 : ℝ) - η :=
        BorellTexUniform.WitnessPower.half_sub_pos_of_le_quarter hη_le_quarter
      exact sq_pos_of_pos this
    exact section6_K_paperMoment_simplified_lower_pos (ρ := θ) (r := r)
      (tLeft := section6_paperBaseTime θ) (Vmin := ((1 / 2 : ℝ) - η) ^ 2) ⟨hθ_pos, hθ1⟩ this
  have hΔ_overK_le :
      Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2) ≤
        (4 : ℝ) ^ (24 : ℝ) *
          (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) := by
    have hpow_pos : 0 < ((1 / 4 : ℝ) ^ (24 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hden_ge :
        (1 / 4 : ℝ) ^ (24 : ℝ) *
            section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) ≤
          section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2) := by
      simpa [ge_iff_le, mul_assoc] using hK_ge_scaled
    have hden_pos :
        0 <
          (1 / 4 : ℝ) ^ (24 : ℝ) *
            section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) := by
      exact mul_pos hpow_pos hK14_pos
    have hdiv_le :
        Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2) ≤
          Δ / ((1 / 4 : ℝ) ^ (24 : ℝ) *
            section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) := by
      exact div_le_div_of_nonneg_left hΔ_nonneg hden_pos hden_ge
    have hpow_pos2 : 0 < ((4 : ℝ) ^ (24 : ℝ)) := by
      exact Real.rpow_pos_of_pos (by norm_num) _
    calc
      Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2)
          ≤ Δ / ((1 / 4 : ℝ) ^ (24 : ℝ) *
                section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) := hdiv_le
      _ = (4 : ℝ) ^ (24 : ℝ) * (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) := by
            -- `1 / ((1/4)^24 * K) = 4^24 / K`.
            field_simp [hK14_pos.ne', hpow_pos.ne', hpow_pos2.ne']
            ring

  have hδPrime_le :
      section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ ≤
        (4 : ℝ) ^ (24 : ℝ) *
          section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ := by
    have hV0 : ((1 / 2 : ℝ) - (0 : ℝ)) ^ 2 = (1 / 4 : ℝ) := by norm_num
    unfold section6_paperMomentDeltaPrimeKmin
    rw [hV0]
    have hbase_nonneg :
        0 ≤ (Δ /
              section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ)
                (((1 / 2 : ℝ) - η) ^ 2) : ℝ) :=
      div_nonneg hΔ_nonneg hKη_pos.le
    have hpow :=
      Real.rpow_le_rpow hbase_nonneg hΔ_overK_le hr_nonneg
    have hmul :
        ((4 : ℝ) ^ (24 : ℝ) *
              (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ))) ^ r =
            ((4 : ℝ) ^ (24 : ℝ)) ^ r *
              (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) ^ r := by
      have hnonneg1 : 0 ≤ ((4 : ℝ) ^ (24 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      have hnonneg2 :
          0 ≤ (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ) : ℝ) :=
        div_nonneg hΔ_nonneg hK14_pos.le
      simpa [mul_assoc] using (Real.mul_rpow (z := r) hnonneg1 hnonneg2)
    have hconst_le : ((4 : ℝ) ^ (24 : ℝ)) ^ r ≤ (4 : ℝ) ^ (24 : ℝ) := by
      have hbase_ge : (1 : ℝ) ≤ (4 : ℝ) ^ (24 : ℝ) := by
        simpa using (Real.one_le_rpow (x := (4 : ℝ)) (z := (24 : ℝ))
          (by norm_num : (1 : ℝ) ≤ (4 : ℝ)) (by norm_num))
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase_ge hr_le_one
    have hδPrime0_nonneg :
        0 ≤
          (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) ^ r := by
      exact Real.rpow_nonneg (div_nonneg hΔ_nonneg hK14_pos.le) r
    calc
      (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (((1 / 2 : ℝ) - η) ^ 2)) ^ r
          ≤
            ((4 : ℝ) ^ (24 : ℝ) *
                (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ))) ^ r := hpow
      _ =
            ((4 : ℝ) ^ (24 : ℝ)) ^ r *
              (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) ^ r := hmul
      _ ≤
            (4 : ℝ) ^ (24 : ℝ) *
              (Δ / section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) (1 / 4 : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_right hconst_le hδPrime0_nonneg

  -- Bound the `Eclose` term.
  have hEclose_le :
      section6_paperMomentEclose η θ t₀ r
          (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ) ≤
        Real.sqrt η +
          (2 : ℝ) ^ (24 : ℝ) *
            section6_paperMomentEclose 0 θ t₀ r
              (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) := by
    unfold section6_paperMomentEclose
    have hcoeff_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hleft_nonneg : 0 ≤ Real.sqrt (1 / (4 * (1 - θ))) := Real.sqrt_nonneg _
    set mFac : ℝ := (((2 * k_t t₀) ^ 2) ^ (1 - r) : ℝ)
    have hmFac_nonneg : 0 ≤ mFac := by
      dsimp [mFac]
      exact Real.rpow_nonneg (by positivity) _
    have hsqrt_le :
        Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ) ≤
          (2 : ℝ) ^ (24 : ℝ) *
            Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) := by
      have hmul_le :
          mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ ≤
            (4 : ℝ) ^ (24 : ℝ) *
              (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) := by
        have := mul_le_mul_of_nonneg_left hδPrime_le hmFac_nonneg
        simpa [mul_assoc, mul_left_comm, mul_comm, mFac] using this
      have hsqrt_le' := Real.sqrt_le_sqrt hmul_le
      -- `√(4^24 · z) = 2^24 · √z`.
      have hz_nonneg :
          0 ≤ (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ : ℝ) := by
        refine mul_nonneg hmFac_nonneg ?_
        have hKpos :
            0 < section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) ((2 ^ 2 : ℝ)⁻¹) := by
          have hquarter : ((1 / 4 : ℝ)) = ((2 ^ 2 : ℝ)⁻¹) := by norm_num
          simpa [hquarter] using hK14_pos
        have hdiv_nonneg :
            0 ≤ (Δ /
                  section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ) ((2 ^ 2 : ℝ)⁻¹) : ℝ) :=
          div_nonneg hΔ_nonneg hKpos.le
        simpa [section6_paperMomentDeltaPrimeKmin] using (Real.rpow_nonneg hdiv_nonneg r)
      have hsqrt_const :
          Real.sqrt ((4 : ℝ) ^ (24 : ℝ) *
                (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)) =
            (2 : ℝ) ^ (24 : ℝ) *
              Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) := by
        have h2pow_nonneg : 0 ≤ (2 : ℝ) ^ (24 : ℝ) := Real.rpow_nonneg (by norm_num) _
        have hsqrt4pow : Real.sqrt ((4 : ℝ) ^ (24 : ℝ)) = (2 : ℝ) ^ (24 : ℝ) := by
          have hsqrt4pow_nat : Real.sqrt ((4 : ℝ) ^ 24) = (2 : ℝ) ^ 24 := by
            have hpow : (4 : ℝ) ^ 24 = ((2 : ℝ) ^ 24) ^ 2 := by
              have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
              rw [h4]
              -- `(2²)^24 = (2^24)²`.
              rw [← pow_mul (2 : ℝ) 2 24]
              have : 2 * 24 = 24 * 2 := by norm_num
              rw [this]
              rw [pow_mul (2 : ℝ) 24 2]
            rw [hpow]
            have hx : 0 ≤ (2 : ℝ) ^ 24 := pow_nonneg (by norm_num) _
            simp [Real.sqrt_sq hx]
          simpa [Real.rpow_natCast] using hsqrt4pow_nat
        calc
          Real.sqrt ((4 : ℝ) ^ (24 : ℝ) *
                (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ))
              = Real.sqrt ((4 : ℝ) ^ (24 : ℝ)) *
                  Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) := by
                  simp
          _ = (2 : ℝ) ^ (24 : ℝ) *
                Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) := by
                have := congrArg
                  (fun x =>
                    x * Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ))
                  hsqrt4pow
                simpa [mul_assoc] using this
      exact le_trans hsqrt_le' (le_of_eq hsqrt_const)
    have hmid_le :
        Real.sqrt (1 / (4 * (1 - θ))) *
            Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ) ≤
          Real.sqrt (1 / (4 * (1 - θ))) *
            ((2 : ℝ) ^ (24 : ℝ) *
              Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le hleft_nonneg
    have hright_le :
        (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - θ))) *
              Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ)) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - θ))) *
              ((2 : ℝ) ^ (24 : ℝ) *
                Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ))) :=
      mul_le_mul_of_nonneg_left hmid_le hcoeff_nonneg
    have hsimp :
        (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - θ))) *
              ((2 : ℝ) ^ (24 : ℝ) *
                Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ))) =
          (2 : ℝ) ^ (24 : ℝ) *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.sqrt (1 / (4 * (1 - θ))) *
                Real.sqrt (mFac * section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ))) := by
      ring
    rw [hsimp] at hright_le
    have hright_le' := add_le_add_left hright_le (Real.sqrt η)
    simpa [add_assoc, add_left_comm, add_comm] using hright_le'

  -- Subadditivity of `x ↦ x^p` for `0 ≤ p ≤ 1`: `(a + b)^p ≤ a^p + b^p`.
  have hcloseTR_le :
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
        (Real.sqrt η) ^ p +
          ((2 : ℝ) ^ (24 : ℝ)) ^ p *
            section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) := by
    -- Rewrite both sides as `closeTR_paper` at a common `Δ`.
    have hΔ_eq : section6_paperDelta ε θ (X + η) 0 = Δ := by
      simp [Δ, section6_paperDelta]
    have hmin0 : min (0 : ℝ) (4⁻¹ : ℝ) = 0 := by simp
    have hE_nonneg : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
    have hE0_nonneg :
        0 ≤ (2 : ℝ) ^ (24 : ℝ) *
            section6_paperMomentEclose 0 θ t₀ r
              (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) := by
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (section6_paperMomentEclose_nonneg (η := 0) (ρ := θ) (t := t₀) (r := r)
          (δPrime := section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ))
    have hpow_le :=
      Real.rpow_le_rpow
        (section6_paperMomentEclose_nonneg (η := η) (ρ := θ) (t := t₀) (r := r)
          (δPrime := section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ))
        hEclose_le hp0
    have hsub :=
      Real.rpow_add_le_add_rpow (a := Real.sqrt η)
        (b := (2 : ℝ) ^ (24 : ℝ) *
          section6_paperMomentEclose 0 θ t₀ r
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ))
        hE_nonneg hE0_nonneg hp0 hp1
    have hmul :
        ((2 : ℝ) ^ (24 : ℝ) *
              section6_paperMomentEclose 0 θ t₀ r
                (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)) ^ p =
            ((2 : ℝ) ^ (24 : ℝ)) ^ p *
              (section6_paperMomentEclose 0 θ t₀ r
                  (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)) ^ p := by
      have hnonneg1 : 0 ≤ ((2 : ℝ) ^ (24 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      have hnonneg2 :
          0 ≤ section6_paperMomentEclose 0 θ t₀ r
                (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) :=
        section6_paperMomentEclose_nonneg (η := 0) (ρ := θ) (t := t₀) (r := r)
          (δPrime := section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)
      simpa [mul_assoc] using (Real.mul_rpow (z := p) hnonneg1 hnonneg2)
    have hLHS :
        section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X =
          section6_paperMomentCloseTR_paper η θ t₀ r
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ) ε := by
      simp [hη_min, one_div, Δ, r, section6_paperSameTimeWitnessKminMixed_paper,
        section6_paperMomentCloseTRKmin_paper, section6_paperDelta]
    have hRHS :
        section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) =
          section6_paperMomentCloseTR_paper 0 θ t₀ r
            (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) ε := by
      simp [one_div, Δ, r, section6_paperSameTimeWitnessKminMixed_paper,
        section6_paperMomentCloseTRKmin_paper, section6_paperDelta]
    have hmain :
        section6_paperMomentCloseTR_paper η θ t₀ r
              (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ) ε ≤
            (Real.sqrt η) ^ p +
              ((2 : ℝ) ^ (24 : ℝ)) ^ p *
                section6_paperMomentCloseTR_paper 0 θ t₀ r
                  (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ) ε := by
      unfold section6_paperMomentCloseTR_paper
      have htmp :
          section6_paperMomentEclose η θ t₀ r
                (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ) ^ p ≤
              (Real.sqrt η) ^ p +
                ((2 : ℝ) ^ (24 : ℝ) *
                    section6_paperMomentEclose 0 θ t₀ r
                      (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)) ^ p :=
        le_trans hpow_le hsub
      calc
        section6_paperMomentEclose η θ t₀ r
              (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) η Δ) ^ p
            ≤
              (Real.sqrt η) ^ p +
                ((2 : ℝ) ^ (24 : ℝ) *
                    section6_paperMomentEclose 0 θ t₀ r
                      (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)) ^ p := htmp
        _ =
              (Real.sqrt η) ^ p +
                ((2 : ℝ) ^ (24 : ℝ)) ^ p *
                  (section6_paperMomentEclose 0 θ t₀ r
                      (section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0 Δ)) ^ p := by
              simpa using congrArg (fun t => (Real.sqrt η) ^ p + t) hmul
    simpa [hLHS, hRHS] using hmain

  -- `(√η)^p = η^(1/(2(1+ε)))`, and `(2^24)^p ≤ 2^24`.
  have hsqrt_rpow : (Real.sqrt η) ^ p = η ^ (p * (2⁻¹ : ℝ)) := by
    have hη_nonneg : 0 ≤ η := hη0
    -- `√η = η^(1/2)` and `(η^(1/2))^p = η^(p/2)`.
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hη_nonneg (1 / 2 : ℝ) p]
    have hhalf : (1 / 2 : ℝ) = (2⁻¹ : ℝ) := by norm_num
    rw [mul_comm (1 / 2 : ℝ) p]
    simp [hhalf]
  have hcoef_le : ((2 : ℝ) ^ (24 : ℝ)) ^ p ≤ (2 : ℝ) ^ (24 : ℝ) := by
    have hbase_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (24 : ℝ) := by
      simpa using (Real.one_le_rpow (x := (2 : ℝ)) (z := (24 : ℝ))
        (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) (by norm_num))
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase_ge hp1
  have hnonneg_w0 :
      0 ≤ section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) := by
    have hmin0 : min (0 : ℝ) (4⁻¹ : ℝ) = 0 := by simp
    unfold section6_paperSameTimeWitnessKminMixed_paper section6_paperMomentCloseTRKmin_paper
      section6_paperMomentCloseTR_paper
    simp
    exact Real.rpow_nonneg (section6_paperMomentEclose_nonneg (η := 0) (ρ := θ) (t := t₀) (r := r)
      (δPrime := section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0
        (section6_paperDelta ε θ (X + η) 0))) _

  have htmp :
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
        (Real.sqrt η) ^ p +
          (2 : ℝ) ^ (24 : ℝ) *
            section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) := by
    have := hcloseTR_le
    refine le_trans this ?_
    have hmul_le :
        ((2 : ℝ) ^ (24 : ℝ)) ^ p *
            section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) ≤
          (2 : ℝ) ^ (24 : ℝ) *
            section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) :=
      mul_le_mul_of_nonneg_right hcoef_le hnonneg_w0
    have hsum_le :=
      add_le_add_right hmul_le ((Real.sqrt η) ^ p)
    simpa [add_comm, add_left_comm, add_assoc] using hsum_le

  have htmp' :
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
        η ^ (p * (2⁻¹ : ℝ)) +
          (2 : ℝ) ^ (24 : ℝ) *
            section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) := by
    simpa [hsqrt_rpow] using htmp
  have hexp : (p * (2⁻¹ : ℝ)) = (1 / (2 * (1 + ε)) : ℝ) := by
    simp [p, mul_comm]
  simpa [hexp] using htmp'

/-- For `0 < ε < 1/4` and `0 ≤ η ≤ X ≤ 1`, `η^(1/(2(1+ε))) ≤ X^(1/2 - 2ε)`. -/
lemma eta_rpow_one_div_two_mul_one_add_eps_le_X_rpow_half_sub_two_mul_eps
    {ε X η : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hη0 : 0 ≤ η) (hη_le_X : η ≤ X) :
    η ^ (1 / (2 * (1 + ε))) ≤ X ^ (1 / 2 - 2 * ε) := by
  have ha_nonneg : 0 ≤ (1 / (2 * (1 + ε)) : ℝ) :=
    BorellTexUniform.WitnessPower.one_div_two_mul_one_add_eps_nonneg (ε := ε) hε
  have hp_nonneg : 0 ≤ (1 / 2 - 2 * ε : ℝ) :=
    BorellTexUniform.WitnessPower.half_sub_two_mul_eps_nonneg (ε := ε) hε_lt
  have hp_le_ha : (1 / 2 - 2 * ε : ℝ) ≤ (1 / (2 * (1 + ε)) : ℝ) :=
    BorellTexUniform.WitnessPower.half_sub_two_mul_eps_le_one_div_two_mul_one_add_eps
      (ε := ε) hε
  have hη_le : η ^ (1 / (2 * (1 + ε)) : ℝ) ≤ X ^ (1 / (2 * (1 + ε)) : ℝ) :=
    Real.rpow_le_rpow hη0 hη_le_X ha_nonneg
  have hXexp_le : X ^ (1 / (2 * (1 + ε)) : ℝ) ≤ X ^ (1 / 2 - 2 * ε : ℝ) := by
    -- `X ∈ [0,1]` and `1/2 - 2ε ≤ 1/(2(1+ε))`.
    have := Real.rpow_le_rpow_of_exponent_ge' (x := X)
      hX0 hX1 hp_nonneg hp_le_ha
    simpa using this
  exact le_trans hη_le hXexp_le

/-- Same-time witness power bound with regularization: for `0 < ε < 1/4`,
`θ ∈ [sin(ε/2), sin ε]`, a time `t₀` after the base time `-log θ`, `0 ≤ X ≤ 1/2` and
`0 ≤ η ≤ min X (1/4)`, the same-time witness is at most
`sameTimeCcloseWindowConst_eta ε * X^(1/2 - 2ε)`. -/
lemma section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow_eta
    {ε θ t₀ X η : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX_half : X ≤ (1 / 2 : ℝ))
    (hη0 : 0 ≤ η) (hη_le_X : η ≤ X) (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
      sameTimeCcloseWindowConst_eta ε * X ^ (1 / 2 - 2 * ε) := by
  have hθ_pos : 0 < θ := by
    have : 0 < Real.sin (ε / 2) :=
      BorellTexUniform.sin_half_pos_of_pos_lt_piDiv2 hε hε_lt_piDiv2
    exact lt_of_lt_of_le this (hθ.1)
  have hθ1 : θ < 1 := by
    have hθ_le_eps : θ ≤ ε := by
      have hε0 : 0 ≤ ε := le_of_lt hε
      exact le_trans hθ.2 (Real.sin_le hε0)
    have hε_lt_one : ε < 1 := by
      have : (1 / 4 : ℝ) < 1 := by norm_num
      exact lt_trans hε_lt this
    exact lt_of_le_of_lt hθ_le_eps hε_lt_one
  have hθ_le_quarter : θ ≤ (1 / 4 : ℝ) := by
    have hθ_le_eps : θ ≤ ε := by
      have hε0 : 0 ≤ ε := le_of_lt hε
      exact le_trans hθ.2 (Real.sin_le hε0)
    exact le_trans hθ_le_eps hε_lt.le
  have hX1 : X ≤ 1 :=
    BorellTexUniform.WitnessPower.le_one_of_le_half hX_half
  have hXη0 : 0 ≤ X + η := add_nonneg hX0 hη0
  have hXη1 : X + η ≤ 1 :=
    BorellTexUniform.WitnessPower.add_le_one_of_le_half_of_le_self hX_half hη_le_X
  set C0 : ℝ := WitnessPower.sameTimeCcloseWindowConst ε
  have hC00 : 0 ≤ C0 := by
    simpa [C0] using WitnessPower.sameTimeCcloseWindowConst_nonneg (ε := ε)
  have h0le :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) ≤
        C0 * (X + η) ^ (1 / 2 - 2 * ε) := by
    simpa [C0] using
      (WitnessPower.section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X + η)
        hε hε_lt hε_lt_piDiv2 hθ ht₀_left hXη0 hXη1)
  have hbridge :=
    WitnessPower.section6_paperSameTimeWitnessKminMixed_paper_le_eta_term_add_const_mul_eta0
      (ε := ε) (θ := θ) (t₀ := t₀) (X := X) (η := η)
      hε hθ_pos hθ1 hθ_le_quarter hX0 hη0 hη_le_quarter
  have hη_term_le :
      η ^ (1 / (2 * (1 + ε))) ≤ X ^ (1 / 2 - 2 * ε) := by
    exact eta_rpow_one_div_two_mul_one_add_eps_le_X_rpow_half_sub_two_mul_eps
      (ε := ε) (X := X) (η := η) hε hε_lt hX0 hX1 hη0 hη_le_X
  have hXη_le : X + η ≤ 2 * X :=
    BorellTexUniform.WitnessPower.add_le_two_mul_left_of_le hη_le_X
  have hp_nonneg : 0 ≤ (1 / 2 - 2 * ε : ℝ) :=
    BorellTexUniform.WitnessPower.half_sub_two_mul_eps_nonneg (ε := ε) hε_lt
  have hXη_pow_le :
      (X + η) ^ (1 / 2 - 2 * ε : ℝ) ≤ (2 * X) ^ (1 / 2 - 2 * ε : ℝ) :=
    Real.rpow_le_rpow hXη0 hXη_le hp_nonneg
  have h2X_nonneg : 0 ≤ (2 * X : ℝ) := mul_nonneg (by norm_num) hX0
  have h2_pow_nonneg : 0 ≤ ((2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ)) :=
    Real.rpow_nonneg (by norm_num) _
  have hmul_split :
      (2 * X) ^ (1 / 2 - 2 * ε : ℝ) =
        (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ) * X ^ (1 / 2 - 2 * ε : ℝ) := by
    have h2_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    simpa [mul_assoc] using
      (Real.mul_rpow (z := (1 / 2 - 2 * ε : ℝ)) h2_nonneg hX0)
  have h0le' :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) ≤
        (C0 * (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ)) * X ^ (1 / 2 - 2 * ε) := by
    have h' :
        section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η) ≤
          C0 * (2 * X) ^ (1 / 2 - 2 * ε : ℝ) :=
      le_trans h0le (mul_le_mul_of_nonneg_left hXη_pow_le hC00)
    -- `(2X)^p = 2^p X^p`.
    calc
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε (X + η)
          ≤ C0 * (2 * X) ^ (1 / 2 - 2 * ε : ℝ) := h'
      _ = (C0 * (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ)) * X ^ (1 / 2 - 2 * ε) := by
            rw [hmul_split]
            ac_rfl
  set Cclose : ℝ := sameTimeCcloseWindowConst_eta ε
  have hmain :
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
        X ^ (1 / 2 - 2 * ε) +
          (2 : ℝ) ^ (24 : ℝ) *
            ((C0 * (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ)) * X ^ (1 / 2 - 2 * ε)) := by
    refine le_trans hbridge ?_
    exact add_le_add hη_term_le (mul_le_mul_of_nonneg_left h0le' (Real.rpow_nonneg (by norm_num) _))
  -- Absorb the constants into `Cclose`.
  calc
    section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X
        ≤ X ^ (1 / 2 - 2 * ε) +
            (2 : ℝ) ^ (24 : ℝ) *
              ((C0 * (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ)) * X ^ (1 / 2 - 2 * ε)) := hmain
    _ = Cclose * X ^ (1 / 2 - 2 * ε) := by
          dsimp [Cclose, sameTimeCcloseWindowConst_eta]
          ring

/-- The coefficient `Csync / I(1/2)^{2 Csync}` of the small-`s` witness at the base time
`-log θ` is bounded by its value at `Csync = CsyncWindowConst ε`, uniformly over the window. -/
lemma smallS_coef_baseTime_le_CsyncWindowConst
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    (smallS_Csync (section6_paperBaseTime θ) /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
            (smallS_Csync (section6_paperBaseTime θ))) : ℝ) ≤
      (CsyncWindowConst ε /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
            (CsyncWindowConst ε)) : ℝ) := by
  set CsyncMax : ℝ := CsyncWindowConst ε
  have hCsync_le :
      smallS_Csync (section6_paperBaseTime θ) ≤ CsyncMax := by
    simpa [CsyncMax] using
      (smallS_Csync_baseTime_le_CsyncWindowConst (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ)
  set baseIso : ℝ := gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)
  have hbaseIso_pos : 0 < baseIso := by
    have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpos : 0 < gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_pos hu
    exact mul_pos hpos hpos
  have hbaseIso_nonneg : 0 ≤ baseIso := hbaseIso_pos.le
  have hbaseIso_le_one : baseIso ≤ 1 := by
    have hI : gaussianIsoProfile (1 / 2 : ℝ) ≤ 1 := gaussianIsoProfile_half_le_one
    have h0 : 0 ≤ gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_nonneg _
    have : gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ) ≤ (1 : ℝ) * 1 :=
      mul_le_mul hI hI h0 (by norm_num)
    simpa [baseIso, one_mul] using this
  have hpow_le : baseIso ^ CsyncMax ≤ baseIso ^ (smallS_Csync (section6_paperBaseTime θ)) := by
    exact Real.rpow_le_rpow_of_exponent_ge hbaseIso_pos hbaseIso_le_one hCsync_le
  have hpow_pos : 0 < baseIso ^ CsyncMax := Real.rpow_pos_of_pos hbaseIso_pos _
  have hinv_le :
      (1 / (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) ≤
        (1 / (baseIso ^ CsyncMax) : ℝ) :=
    one_div_le_one_div_of_le hpow_pos hpow_le
  have hCsyncMax_nonneg : 0 ≤ CsyncMax := by
    dsimp [CsyncMax, CsyncWindowConst]
    have : (0 : ℝ) ≤ 4 := by norm_num
    exact le_trans this (le_max_left _ _)
  have hmul1 :
      (smallS_Csync (section6_paperBaseTime θ)) *
            (1 / (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) ≤
          (smallS_Csync (section6_paperBaseTime θ)) * (1 / (baseIso ^ CsyncMax) : ℝ) :=
    mul_le_mul_of_nonneg_left hinv_le (smallS_Csync_pos _).le
  have hmul2 :
      (smallS_Csync (section6_paperBaseTime θ)) * (1 / (baseIso ^ CsyncMax) : ℝ) ≤
          CsyncMax * (1 / (baseIso ^ CsyncMax) : ℝ) :=
    mul_le_mul_of_nonneg_right hCsync_le (by
      have : 0 ≤ (1 / (baseIso ^ CsyncMax) : ℝ) := by
        exact one_div_nonneg.2 (Real.rpow_nonneg hbaseIso_nonneg _)
      exact this)
  have hmul_le :
      (smallS_Csync (section6_paperBaseTime θ)) * (1 / (baseIso ^ (smallS_Csync (section6_paperBaseTime θ))) : ℝ) ≤
        CsyncMax * (1 / (baseIso ^ CsyncMax) : ℝ) :=
    le_trans hmul1 hmul2
  simpa [CsyncMax, baseIso, div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using hmul_le

/-- Small-`s` witness power bound with regularization: under the hypotheses of the same-time
bound, the small-`s` witness is at most `smallSWitnessCcloseWindowConst_eta ε * X^(1/2 - 2ε)`. -/
lemma section6_paperSmallSWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow_eta
    {ε θ t₀ X η : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX_half : X ≤ (1 / 2 : ℝ))
    (hη0 : 0 ≤ η) (hη_le_X : η ≤ X) (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X ≤
      smallSWitnessCcloseWindowConst_eta ε * X ^ (1 / 2 - 2 * ε) := by
  have hX1 : X ≤ 1 :=
    BorellTexUniform.WitnessPower.le_one_of_le_half hX_half
  set Cclose : ℝ := sameTimeCcloseWindowConst_eta ε
  have hCclose0 : 0 ≤ Cclose := by
    simpa [Cclose] using sameTimeCcloseWindowConst_eta_nonneg (ε := ε)
  have hclose_le :
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
        Cclose * X ^ (1 / 2 - 2 * ε) := by
    simpa [Cclose] using
      (section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow_eta
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X) (η := η)
        hε hε_lt hε_lt_piDiv2 hθ ht₀_left hX0 hX_half hη0 hη_le_X hη_le_quarter)
  -- `X ≤ X^(1/2 - 2ε)` on `0 ≤ X ≤ 1`.
  have hδ_le : X ≤ X ^ (1 / 2 - 2 * ε) := by
    have hp_nonneg : 0 ≤ (1 / 2 - 2 * ε : ℝ) :=
      BorellTexUniform.WitnessPower.half_sub_two_mul_eps_nonneg (ε := ε) hε_lt
    have : X ^ (1 : ℝ) ≤ X ^ (1 / 2 - 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge' hX0 hX1 hp_nonneg
        (BorellTexUniform.WitnessPower.half_sub_two_mul_eps_le_one hε.le)
    simpa [Real.rpow_one] using this
  have hsum_le :
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X + X ≤
        (Cclose + 1) * X ^ (1 / 2 - 2 * ε) := by
    calc
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X + X
          ≤ Cclose * X ^ (1 / 2 - 2 * ε) + 1 * X ^ (1 / 2 - 2 * ε) := by
              exact add_le_add hclose_le (by
                have : X ≤ X ^ (1 / 2 - 2 * ε) := hδ_le
                simpa [one_mul] using this)
      _ = (Cclose + 1) * X ^ (1 / 2 - 2 * ε) := by ring

  -- Definitional inequality: `smallS witness ≤ coef * (closeTR + X)`.
  have hη_le_inv4 : η ≤ (4⁻¹ : ℝ) := by
    simpa [one_div] using hη_le_quarter
  have hminη : min η (4⁻¹ : ℝ) = η := min_eq_left hη_le_inv4
  have hcloseTR_eq :
      section6_paperMomentCloseTRKmin_paper (min η (4⁻¹ : ℝ)) θ (section6_paperBaseTime θ) t₀
          (section6_paperR θ) ε (section6_paperDelta ε θ X η) =
        section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X := by
    simp [section6_paperSameTimeWitnessKminMixed_paper, section6_paperMomentCloseTRKmin_paper, one_div]
  have hclose_nonneg :
      0 ≤ section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X := by
    unfold section6_paperSameTimeWitnessKminMixed_paper section6_paperMomentCloseTRKmin_paper
      section6_paperMomentCloseTR_paper
    simp [hminη]
    exact Real.rpow_nonneg
      (section6_paperMomentEclose_nonneg (η := η) (ρ := θ) (t := t₀) (r := section6_paperR θ)
        (δPrime :=
          section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ)
            η (section6_paperDelta ε θ X η)))
      _
  have hcoef_le :
      (smallS_Csync (section6_paperBaseTime θ) /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
            (smallS_Csync (section6_paperBaseTime θ))) : ℝ) ≤
        (CsyncWindowConst ε /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
            (CsyncWindowConst ε)) : ℝ) :=
    smallS_coef_baseTime_le_CsyncWindowConst (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ
  have hsmallS_le :
      section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X ≤
        (smallS_Csync (section6_paperBaseTime θ) /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (smallS_Csync (section6_paperBaseTime θ))) : ℝ) *
          (section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X + X) := by
    unfold section6_paperSmallSWitnessKminMixed_paper section6_paperMomentSmallSWitnessMeanHalf_paper
    simp [hcloseTR_eq]
    simpa [mul_assoc] using
      (Gaussian.RobustBorell.BorellTexUniform.smallSSetWitnessMeanHalf_le_mul_add (t := section6_paperBaseTime θ)
        (ε₁ := section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X) (ε₂ := X)
        hclose_nonneg hX0)

  set Csmall : ℝ := smallSWitnessCcloseWindowConst_eta ε
  have hsum_nonneg : 0 ≤ (Cclose + 1) * X ^ (1 / 2 - 2 * ε) := by
    have : 0 ≤ Cclose + 1 :=
      BorellTexUniform.WitnessPower.add_one_nonneg_of_nonneg hCclose0
    exact mul_nonneg this (Real.rpow_nonneg hX0 _)
  have hstep :
      (smallS_Csync (section6_paperBaseTime θ) /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (smallS_Csync (section6_paperBaseTime θ))) : ℝ) *
          (section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X + X) ≤
        (CsyncWindowConst ε /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (CsyncWindowConst ε)) : ℝ) *
          ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) := by
    have hcoef_nonneg :
        0 ≤ (smallS_Csync (section6_paperBaseTime θ) /
              ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
                (smallS_Csync (section6_paperBaseTime θ))) : ℝ) := by
      have hbase_pos :
          0 < gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ) := by
        have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
        have hpos : 0 < gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_pos hu
        exact mul_pos hpos hpos
      have hden_nonneg :
          0 ≤ (gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
                (smallS_Csync (section6_paperBaseTime θ)) :=
        (Real.rpow_nonneg (le_of_lt hbase_pos) _)
      exact div_nonneg (smallS_Csync_pos _).le hden_nonneg
    have hstep1 := mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
    have hstep2 :=
      mul_le_mul_of_nonneg_right hcoef_le hsum_nonneg
    exact le_trans hstep1 hstep2
  have hmain :
      section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X ≤
        (CsyncWindowConst ε /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (CsyncWindowConst ε)) : ℝ) *
          ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) := le_trans hsmallS_le hstep
  have hCsmall_eq :
      (CsyncWindowConst ε /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (CsyncWindowConst ε)) : ℝ) * (Cclose + 1) = Csmall := by
    simp [Csmall, Cclose, smallSWitnessCcloseWindowConst_eta, baseIsoHalf]
  have : section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X ≤
      Csmall * X ^ (1 / 2 - 2 * ε) := by
    have hrewrite :
        (CsyncWindowConst ε /
              ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
                (CsyncWindowConst ε)) : ℝ) *
            ((Cclose + 1) * X ^ (1 / 2 - 2 * ε)) =
          Csmall * X ^ (1 / 2 - 2 * ε) := by
      calc
        (CsyncWindowConst ε /
                ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
                  (CsyncWindowConst ε)) : ℝ) *
              ((Cclose + 1) * X ^ (1 / 2 - 2 * ε))
            = ((CsyncWindowConst ε /
                ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
                  (CsyncWindowConst ε)) : ℝ) * (Cclose + 1)) * X ^ (1 / 2 - 2 * ε) := by
                    ring
        _ = Csmall * X ^ (1 / 2 - 2 * ε) := by
              rw [hCsmall_eq]
    exact (le_trans hmain (le_of_eq hrewrite))
  simpa [Csmall] using this

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
