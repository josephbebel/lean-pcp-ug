import Gaussian.RobustBorell.Sets.CorrelationTransfer
import Gaussian.RobustBorell.PaperMoment.Witness.TimeRevBounds

/-!
# Constants for the uniform set theorem

The constants `Ktrans`, `matchConst`, `closeTRConst`, `smallSConst`, ... of the robust set theorem
with a constant `C(ε)` uniform over correlations in the window `θ ∈ [sin(ε/2), sin ε]`, their
nonnegativity, the bound of the transferred deficit `((π/2)/√(2(1-ρ)) + 1) δ` by `Ktrans * X` with
`X = δ/√(1-ρ)` (`deltaTransfer_le_Ktrans_mul_X`), and the bound of the time-reversal rescaling
factor by `closeTRScaleConst ε` (`closeTRScale_bound`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace RobustSetBorell

/-- The constant `(π/2)/√2 + 1`, which bounds the deficit transferred to the regularized function
in units of `δ/√(1-ρ)`. -/
noncomputable def Ktrans : ℝ :=
  (Real.pi / 2) / Real.sqrt 2 + 1

lemma Ktrans_pos : 0 < Ktrans := by
  have hsqrt2 : 0 < Real.sqrt 2 := by
    have : (0 : ℝ) < (2 : ℝ) := by norm_num
    simp only [sqrt_pos, Nat.ofNat_pos]
  have hdiv_pos : 0 < (Real.pi / 2) / Real.sqrt 2 := div_pos (by positivity) hsqrt2
  dsimp [Ktrans]
  linarith

lemma one_div_four_lt_pi_div_two : (1 / 4 : ℝ) < Real.pi / 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith [hpi]

lemma eps_lt_pi_div_two_of_lt_quarter {ε : ℝ} (hε_lt : ε < (1 / 4 : ℝ)) : ε < Real.pi / 2 :=
  lt_trans hε_lt one_div_four_lt_pi_div_two

lemma mul_le_mul_of_nonneg_left_rpow {K p a b : ℝ} (hKpos : 0 < K) (hab : a ≤ b) :
    (K ^ p) * a ≤ (K ^ p) * b := by
  have hKp0 : 0 ≤ (K ^ p : ℝ) := Real.rpow_nonneg (le_of_lt hKpos) p
  exact mul_le_mul_of_nonneg_left hab hKp0

lemma mul_le_mul_of_nonneg_left_real {c a b : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  exact mul_le_mul_of_nonneg_left hab hc

/-- `max (8 (2π)^{-1/2} / cos ε) 8`: the constant of the halfspace transport bound
`linear_mean_match_transport_l2_bound`, made uniform over the window. -/
noncomputable def matchConst (ε : ℝ) : ℝ :=
  max ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.cos ε)) 8

/-- `(1 + matchConst ε)^{1/(1+ε)}`, a uniform bound for the factor by which the time-reversal
closeness bound is rescaled (`closeTRScale_bound`). -/
noncomputable def closeTRScaleConst (ε : ℝ) : ℝ :=
  (1 + matchConst ε) ^ (1 / (1 + ε))

/-- The uniform constant in the time-reversal closeness bound: `closeTRScaleConst ε` times the
window constant `WitnessPower.sameTimeCcloseWindowConst_eta ε`. -/
noncomputable def closeTRConst (ε : ℝ) : ℝ :=
  closeTRScaleConst ε * BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta ε

/-- `C_sync / I(1/2)^{2 C_sync}` with `C_sync = WitnessPower.CsyncWindowConst ε` and `I` the
Gaussian isoperimetric profile: the coefficient of the small-`s` bound. -/
noncomputable def smallSCoefConst (ε : ℝ) : ℝ :=
  (BorellTexUniform.WitnessPower.CsyncWindowConst ε /
      (BorellTexUniform.WitnessPower.baseIsoHalf ^ (BorellTexUniform.WitnessPower.CsyncWindowConst ε)))

/-- The uniform constant of the small-`s` case: `smallSCoefConst ε * (closeTRConst ε + 1)`. -/
noncomputable def smallSConst (ε : ℝ) : ℝ :=
  smallSCoefConst ε * (closeTRConst ε + 1)

lemma smallSCoefConst_nonneg (ε : ℝ) : 0 ≤ smallSCoefConst ε := by
  dsimp [smallSCoefConst]
  have hCsync_nonneg : 0 ≤ BorellTexUniform.WitnessPower.CsyncWindowConst ε := by
    dsimp [BorellTexUniform.WitnessPower.CsyncWindowConst]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 4) (le_max_left _ _)
  have hbaseIso_pos : 0 < BorellTexUniform.WitnessPower.baseIsoHalf := by
    have hu : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpos : 0 < gaussianIsoProfile (1 / 2 : ℝ) := gaussianIsoProfile_pos hu
    simpa [BorellTexUniform.WitnessPower.baseIsoHalf] using mul_pos hpos hpos
  have hden_pos :
      0 < BorellTexUniform.WitnessPower.baseIsoHalf ^
          (BorellTexUniform.WitnessPower.CsyncWindowConst ε) :=
    Real.rpow_pos_of_pos hbaseIso_pos _
  exact div_nonneg hCsync_nonneg (le_of_lt hden_pos)

lemma smallSConst_nonneg (ε : ℝ) : 0 ≤ smallSConst ε := by
  dsimp [smallSConst]
  refine mul_nonneg (smallSCoefConst_nonneg (ε := ε)) ?_
  have hmatch0 : 0 ≤ matchConst ε := by
    dsimp [matchConst]
    have : (0 : ℝ) ≤ 8 := by norm_num
    exact le_trans this (le_max_right _ _)
  have hbase0 : 0 ≤ 1 + matchConst ε := add_nonneg (by norm_num) hmatch0
  have hscale0 : 0 ≤ closeTRScaleConst ε := by
    dsimp [closeTRScaleConst]
    exact Real.rpow_nonneg hbase0 _
  have hsame0 : 0 ≤ BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta ε :=
    BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta_nonneg (ε := ε)
  have hclose0 : 0 ≤ closeTRConst ε := by
    dsimp [closeTRConst]
    exact mul_nonneg hscale0 hsame0
  exact add_nonneg hclose0 (by norm_num)

lemma deltaTransfer_le_Ktrans_mul_X
    {ρ δ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 ≤ δ) :
    (((Real.pi / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) ≤ Ktrans * (δ / Real.sqrt (1 - ρ)) := by
  have h1ρ_pos : 0 < (1 - ρ : ℝ) := by linarith [hρ.2]
  have hsqrt1ρ_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.2 h1ρ_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  have hsqrt2_mul : Real.sqrt (2 * (1 - ρ)) = Real.sqrt 2 * Real.sqrt (1 - ρ) := by
    have h2 : 0 ≤ (2 : ℝ) := by norm_num
    have h1 : 0 ≤ (1 - ρ : ℝ) := le_of_lt h1ρ_pos
    simp [mul_comm]
  have hterm1 :
      ((Real.pi / 2) / Real.sqrt (2 * (1 - ρ))) * δ =
        ((Real.pi / 2) / Real.sqrt 2) * (δ / Real.sqrt (1 - ρ)) := by
    calc
      ((Real.pi / 2) / Real.sqrt (2 * (1 - ρ))) * δ
          = ((Real.pi / 2) * δ) / Real.sqrt (2 * (1 - ρ)) := by
              simpa using
                (div_mul_eq_mul_div (Real.pi / 2) (Real.sqrt (2 * (1 - ρ))) δ)
      _ = ((Real.pi / 2) * δ) / (Real.sqrt 2 * Real.sqrt (1 - ρ)) := by
            simp [hsqrt2_mul]
      _ = ((Real.pi / 2) / Real.sqrt 2) * (δ / Real.sqrt (1 - ρ)) := by
            have :
                ((Real.pi / 2) / Real.sqrt 2) * (δ / Real.sqrt (1 - ρ)) =
                  (((Real.pi / 2) / Real.sqrt 2) * δ) / Real.sqrt (1 - ρ) := by
              simpa [mul_assoc] using
                (mul_div_assoc ((Real.pi / 2) / Real.sqrt 2) δ (Real.sqrt (1 - ρ))).symm
            rw [this]
            have :
                ((Real.pi / 2) / Real.sqrt 2) * δ = ((Real.pi / 2) * δ) / Real.sqrt 2 := by
              simpa using (div_mul_eq_mul_div (Real.pi / 2) (Real.sqrt 2) δ)
            rw [this]
            simp [div_div, mul_comm]
  have hsqrt_le_one : Real.sqrt (1 - ρ) ≤ 1 := by
    have h1ρ_le_one : (1 - ρ : ℝ) ≤ 1 := by linarith [hρ.1]
    have h := Real.sqrt_le_sqrt h1ρ_le_one
    simpa [Real.sqrt_one] using h
  have hδ_le : δ ≤ δ / Real.sqrt (1 - ρ) := by
    have hx0 : 0 ≤ δ / Real.sqrt (1 - ρ) := div_nonneg hδ (Real.sqrt_nonneg _)
    have hδ_eq : δ = (δ / Real.sqrt (1 - ρ)) * Real.sqrt (1 - ρ) := by
      have hsqrt1ρ_ne : (Real.sqrt (1 - ρ) : ℝ) ≠ 0 := hsqrt1ρ_pos.ne'
      field_simp [hsqrt1ρ_ne, mul_assoc, mul_left_comm, mul_comm]
    calc
      δ = (δ / Real.sqrt (1 - ρ)) * Real.sqrt (1 - ρ) := hδ_eq
      _ ≤ (δ / Real.sqrt (1 - ρ)) * 1 := by
            exact mul_le_mul_of_nonneg_left hsqrt_le_one hx0
      _ = δ / Real.sqrt (1 - ρ) := by simp
  calc
    (((Real.pi / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ)
        = ((Real.pi / 2) / Real.sqrt (2 * (1 - ρ))) * δ + δ := by ring
    _ ≤ ((Real.pi / 2) / Real.sqrt 2) * (δ / Real.sqrt (1 - ρ)) + (δ / Real.sqrt (1 - ρ)) := by
          nlinarith [hterm1, hδ_le]
    _ = Ktrans * (δ / Real.sqrt (1 - ρ)) := by
          simp only [mul_comm, Ktrans, mul_add, one_mul]

/-- For `θ` in the window `[sin(ε/2), sin ε]` with `0 < ε < 1/4`, `t₀` past the base time of `θ`
and `s ≥ 0`,
`(1 + max (8 (2π)^{-1/2} (1 - e^{-2(t₀+s)})^{-1/2}) 8)^{1/(1+ε)} ≤ closeTRScaleConst ε`. -/
lemma closeTRScale_bound
    {ε θ t₀ s : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀ : section6_paperBaseTime θ < t₀) (hs : 0 ≤ s) :
    (1 + max
          ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + ε)) ≤
      closeTRScaleConst ε := by
  have hε_piDiv2 : ε < Real.pi / 2 := eps_lt_pi_div_two_of_lt_quarter (hε_lt := hε_lt)
  have hcos_pos : 0 < Real.cos ε := by
    have hε0 : 0 ≤ ε := le_of_lt hε
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hε0], hε_piDiv2⟩
  have hθ_pos : 0 < θ :=
    WitnessPower.theta_pos_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_piDiv2 hθ
  have htAff : section6_paperBaseTime θ ≤ t₀ + s := by
    have : section6_paperBaseTime θ ≤ t₀ := le_of_lt ht₀
    exact le_trans this (le_add_of_nonneg_right hs)
  have h_exp_le : Real.exp (-2 * (t₀ + s)) ≤ Real.exp (-2 * section6_paperBaseTime θ) := by
    have : (-2 * (t₀ + s)) ≤ (-2 * section6_paperBaseTime θ) := by nlinarith [htAff]
    exact Real.exp_le_exp.2 this
  have htBase_exp : Real.exp (-2 * section6_paperBaseTime θ) = θ ^ 2 := by
    have : (-2 : ℝ) * section6_paperBaseTime θ = (Real.log θ + Real.log θ) := by
      simp [section6_paperBaseTime]
      ring
    calc
      Real.exp (-2 * section6_paperBaseTime θ) = Real.exp (Real.log θ + Real.log θ) := by
            simp [this]
      _ = Real.exp (Real.log θ) * Real.exp (Real.log θ) := by
            simpa using (Real.exp_add (Real.log θ) (Real.log θ))
      _ = θ * θ := by simp [Real.exp_log hθ_pos]
      _ = θ ^ 2 := by simp [pow_two]
  have h_inv_sqrt_le :
      (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))) : ℝ) ≤ (1 / Real.cos ε) := by
    have h1 : 1 - θ ^ 2 ≤ 1 - Real.exp (-2 * (t₀ + s)) := by
      nlinarith [h_exp_le, htBase_exp]
    have hnonneg : 0 ≤ 1 - Real.exp (-2 * (t₀ + s)) := by
      have : Real.exp (-2 * (t₀ + s)) ≤ 1 := by
        have : (-2 * (t₀ + s)) ≤ 0 := by
          have : 0 ≤ t₀ + s := le_trans (by
            have : 0 ≤ section6_paperBaseTime θ := by
              have hθ_le_one : θ ≤ 1 := le_trans hθ.2 (by simpa using Real.sin_le_one ε)
              have : 0 ≤ -Real.log θ := by
                have : Real.log θ ≤ 0 := Real.log_nonpos (le_of_lt hθ_pos) hθ_le_one
                linarith
              simpa [section6_paperBaseTime] using this
            exact le_trans this htAff) (le_rfl)
          nlinarith
        have h := Real.exp_le_exp.2 this
        have h0 : Real.exp (0 : ℝ) = (1 : ℝ) := by simp
        simpa [h0] using h
      linarith
    have hden_ge : Real.cos ε ≤ Real.sqrt (1 - Real.exp (-2 * (t₀ + s))) := by
      have hθ_le : θ ≤ Real.sin ε := hθ.2
      have hθsq_le : θ ^ 2 ≤ (Real.sin ε) ^ 2 := by nlinarith [hθ_le]
      have hcos_sq : (Real.cos ε) ^ 2 = 1 - (Real.sin ε) ^ 2 := by
        have := Real.sin_sq_add_cos_sq ε
        nlinarith
      have hcos_sq_le : (Real.cos ε) ^ 2 ≤ 1 - θ ^ 2 := by
        have : 1 - (Real.sin ε) ^ 2 ≤ 1 - θ ^ 2 := by nlinarith [hθsq_le]
        nlinarith [hcos_sq, this]
      have : (Real.cos ε) ^ 2 ≤ 1 - Real.exp (-2 * (t₀ + s)) := le_trans hcos_sq_le h1
      exact (Real.le_sqrt (by exact hcos_pos.le) hnonneg).2 this
    exact one_div_le_one_div_of_le hcos_pos (by simpa using hden_ge)
  have hcoef_le :
      ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) ≤
        (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.cos ε) :=
    mul_le_mul_of_nonneg_left h_inv_sqrt_le (by positivity)
  have hmax_le :
      max ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8 ≤
        matchConst ε :=
    max_le_max hcoef_le le_rfl
  have hexp0 : 0 ≤ (1 / (1 + ε) : ℝ) := one_div_nonneg.2 (by nlinarith [hε])
  have hpow :
      (1 + max
            ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + ε)) ≤
        (1 + matchConst ε) ^ (1 / (1 + ε)) := by
      have hbase0 :
          (0 : ℝ) ≤
            1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                    (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8 := by
        have hmax0 :
            (0 : ℝ) ≤
              max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                      (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8 := by
          exact le_trans (by norm_num) (le_max_right _ _)
        nlinarith
      have hbase_le :
          1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                      (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8 ≤
            1 + matchConst ε := by
        nlinarith [hmax_le]
      exact Real.rpow_le_rpow hbase0 hbase_le hexp0
  simpa [closeTRScaleConst] using hpow

lemma deltaTransfer_rpow_le
    {X δθ q : ℝ}
    (hKpos : 0 < Ktrans) (hX0 : 0 ≤ X) (hδθ_pos : 0 < δθ) (hq0 : 0 ≤ q)
    (hδθ_le : δθ ≤ Ktrans * X) :
    δθ ^ q ≤ (Ktrans ^ q) * X ^ q := by
  have hpow : δθ ^ q ≤ (Ktrans * X) ^ q :=
    Real.rpow_le_rpow (le_of_lt hδθ_pos) hδθ_le hq0
  have hmul : (Ktrans * X) ^ q = (Ktrans ^ q) * (X ^ q) :=
    Real.mul_rpow (le_of_lt hKpos) hX0
  simpa [hmul] using le_trans hpow (le_of_eq hmul)

lemma timeRevCoef_nonneg {ε Cclose : ℝ} (hε : 0 < ε) (hε_piDiv2 : ε < Real.pi / 2)
    (hCclose0 : 0 ≤ Cclose) :
    0 ≤
      8 *
        (Cclose +
          (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt Cclose) := by
  have hsin_pos : 0 < Real.sin (ε / 2) := by
    have hε2_pos : 0 < ε / 2 := div_pos hε (by norm_num : (0 : ℝ) < 2)
    have hε2_lt_pi : ε / 2 < Real.pi := by
      have : ε / 2 < Real.pi / 2 :=
        lt_trans (div_lt_self hε (by norm_num : (1 : ℝ) < 2)) hε_piDiv2
      have hpi_div : (Real.pi / 2 : ℝ) < Real.pi :=
        div_lt_self Real.pi_pos (by norm_num : (1 : ℝ) < 2)
      exact lt_trans this hpi_div
    exact Real.sin_pos_of_pos_of_lt_pi hε2_pos hε2_lt_pi
  have hsin_le_one : Real.sin (ε / 2) ≤ 1 := by simpa using Real.sin_le_one (ε / 2)
  have hlog_le_zero : Real.log (Real.sin (ε / 2)) ≤ 0 := by
    have hsin_le_exp0 : Real.sin (ε / 2) ≤ Real.exp (0 : ℝ) := by
      simpa using hsin_le_one
    exact (Real.log_le_iff_le_exp hsin_pos).2 hsin_le_exp0
  have hneglog_nonneg : 0 ≤ -Real.log (Real.sin (ε / 2)) :=
    neg_nonneg.2 hlog_le_zero
  have hexp_arg_nonneg : 0 ≤ 2 * (-Real.log (Real.sin (ε / 2))) :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hneglog_nonneg
  have hexp1 : (1 : ℝ) ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) :=
    Real.one_le_exp hexp_arg_nonneg
  have hbase_nonneg : 0 ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1 :=
    sub_nonneg.2 hexp1
  have hrpow_nonneg :
      0 ≤ (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg hbase_nonneg _
  have hterm0 : 0 ≤
      (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
        Real.sqrt Cclose :=
    mul_nonneg hrpow_nonneg (Real.sqrt_nonneg _)
  have hsum0 :
      0 ≤ Cclose +
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt Cclose :=
    add_nonneg hCclose0 hterm0
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hsum0

end RobustSetBorell

end BorellTexUniform

end

end Gaussian.RobustBorell
