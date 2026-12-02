import Gaussian.RobustBorell.Sets.UniformFacts

/-!
# Exponents and constants of the uniform set theorem

The correlation threshold `rho0 ε = cos(ε/2)`, the exponents `q = 1/4 - ε` and `p = 1/2 - 2ε`, the
gap `ε/(4π)`, the cutoff `xcut ε` between the small- and large-scale regimes in
`X = δ/√(1-ρ)`, and the final constant `c ε` of the robust set theorem with exponent `1/4 - ε`,
with their positivity. For `X > xcut ε` the bound `c ε * X^q ≥ 1` holds trivially
(`one_le_c_mul_rpow_of_xcut_lt`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace UniformPower

/-- The correlation threshold `cos(ε/2)`. -/
def rho0 (ε : ℝ) : ℝ := Real.cos (ε / 2)

/-- The exponent `1/4 - ε` of the final bound `c ε * X^q`. -/
def q (ε : ℝ) : ℝ := (1 / 4 : ℝ) - ε

/-- The exponent `1/2 - 2ε = 2 * q ε`. -/
def p (ε : ℝ) : ℝ := (1 / 2 : ℝ) - 2 * ε

/-- The gap `ε/(4π)`. -/
def gap (ε : ℝ) : ℝ := ε / (4 * Real.pi)

/-- The cutoff in `X = δ/√(1-ρ)` between the small- and large-scale regimes: the minimum of
`1/(2 Ktrans)`, `gap ε/(2 Ktrans)` and `((gap ε/2)/(closeTRConst ε · Ktrans^p))^{1/p}`. -/
def xcut (ε : ℝ) : ℝ :=
  min (1 / (2 * RobustSetBorell.Ktrans))
    (min (gap ε / (2 * RobustSetBorell.Ktrans))
      (((gap ε / 2) /
            (RobustSetBorell.closeTRConst ε *
              (RobustSetBorell.Ktrans ^ p ε))) ^ (1 / p ε)))

/-- `xcut ε ^ (-q ε)`, the constant that makes the bound trivial above the cutoff. -/
def cbig (ε : ℝ) : ℝ := xcut ε ^ (-(q ε))

/-- The constant of the case `s = 0`: `8 (C + (e^{2 log(1/sin(ε/2))} - 1)^{1/4} √C) · Ktrans^q`
with `C = closeTRConst ε`. -/
def csame (ε : ℝ) : ℝ :=
  (8 *
      (RobustSetBorell.closeTRConst ε +
            (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt (RobustSetBorell.closeTRConst ε))) *
    (RobustSetBorell.Ktrans ^ q ε)

/-- The constant of the case `s > 0`: the same expression as `csame` with `C = smallSConst ε`. -/
def cab (ε : ℝ) : ℝ :=
  (8 *
      (RobustSetBorell.smallSConst ε +
            (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt (RobustSetBorell.smallSConst ε))) *
    (RobustSetBorell.Ktrans ^ q ε)

/-- The final constant `max (cbig ε) (max (csame ε) (cab ε))`. -/
def c (ε : ℝ) : ℝ := max (cbig ε) (max (csame ε) (cab ε))

lemma p_pos {ε : ℝ} (hε_lt : ε < (1 / 4 : ℝ)) : 0 < p ε := by
  dsimp [p]
  nlinarith [hε_lt]

lemma q_pos {ε : ℝ} (hε_lt : ε < (1 / 4 : ℝ)) : 0 < q ε := by
  dsimp [q]
  nlinarith [hε_lt]

lemma gap_pos {ε : ℝ} (hε : 0 < ε) : 0 < gap ε := by
  dsimp [gap]
  have : 0 < (4 * Real.pi : ℝ) := by positivity
  exact div_pos hε this

lemma xcut_pos {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) : 0 < xcut ε := by
  have hgap_pos : 0 < gap ε := gap_pos (hε := hε)
  have hp_pos : 0 < p ε := p_pos (hε_lt := hε_lt)
  have hKpos : 0 < RobustSetBorell.Ktrans := RobustSetBorell.Ktrans_pos
  have hmatch0 : 0 ≤ RobustSetBorell.matchConst ε := by
    dsimp [RobustSetBorell.matchConst]
    have : (0 : ℝ) ≤ 8 := by norm_num
    exact le_trans this (le_max_right _ _)
  have hbase_pos : (0 : ℝ) < 1 + RobustSetBorell.matchConst ε := by
    nlinarith [hmatch0]
  have hscale_pos : 0 < RobustSetBorell.closeTRScaleConst ε := by
    dsimp [RobustSetBorell.closeTRScaleConst]
    exact Real.rpow_pos_of_pos hbase_pos _
  have hsame_pos : 0 < BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta ε := by
    dsimp [BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta]
    have h2pow : 0 ≤ (2 : ℝ) ^ (24 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hclose0 : 0 ≤ BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst ε :=
      BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_nonneg (ε := ε)
    have hpow0 : 0 ≤ (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hrest0 :
        0 ≤ (2 : ℝ) ^ (24 : ℝ) *
              (BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst ε *
                    (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ)) :=
      mul_nonneg h2pow (mul_nonneg hclose0 hpow0)
    nlinarith
  have hclose_pos : 0 < RobustSetBorell.closeTRConst ε := by
    dsimp [RobustSetBorell.closeTRConst]
    exact mul_pos hscale_pos hsame_pos
  have h1 : 0 < (1 / (2 * RobustSetBorell.Ktrans) : ℝ) := by
    have : 0 < (2 * RobustSetBorell.Ktrans : ℝ) := by nlinarith [hKpos]
    exact one_div_pos.2 this
  have h2 : 0 < (gap ε / (2 * RobustSetBorell.Ktrans) : ℝ) := by
    have : 0 < (2 * RobustSetBorell.Ktrans : ℝ) := by nlinarith [hKpos]
    exact div_pos hgap_pos this
  have hkpow_pos : 0 < RobustSetBorell.Ktrans ^ p ε := Real.rpow_pos_of_pos hKpos _
  have hden_pos :
      0 < RobustSetBorell.closeTRConst ε * (RobustSetBorell.Ktrans ^ p ε) :=
    mul_pos hclose_pos hkpow_pos
  have h3base_pos :
      0 < (gap ε / 2) / (RobustSetBorell.closeTRConst ε * (RobustSetBorell.Ktrans ^ p ε)) := by
    have : 0 < (gap ε / 2 : ℝ) := by nlinarith [hgap_pos]
    exact div_pos this hden_pos
  have h3 :
      0 <
        (((gap ε / 2) / (RobustSetBorell.closeTRConst ε * (RobustSetBorell.Ktrans ^ p ε))) ^
            (1 / p ε) : ℝ) :=
    Real.rpow_pos_of_pos h3base_pos _
  dsimp [xcut]
  exact lt_min_iff.2 ⟨h1, lt_min_iff.2 ⟨h2, h3⟩⟩

lemma cbig_pos {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) : 0 < cbig ε := by
  dsimp [cbig]
  have hxcut_pos : 0 < xcut ε := xcut_pos (hε := hε) (hε_lt := hε_lt)
  exact Real.rpow_pos_of_pos hxcut_pos (-(q ε))

lemma xcut_le_closeTR_crit (ε : ℝ) :
    xcut ε ≤
      (((gap ε / 2) /
            (RobustSetBorell.closeTRConst ε * (RobustSetBorell.Ktrans ^ p ε))) ^ (1 / p ε) : ℝ) := by
  dsimp [xcut]
  exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma cbig_le_c (ε : ℝ) : cbig ε ≤ c ε := by
  dsimp [c]
  exact le_max_left _ _

lemma csame_le_c (ε : ℝ) : csame ε ≤ c ε := by
  dsimp [c]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma cab_le_c (ε : ℝ) : cab ε ≤ c ε := by
  dsimp [c]
  have h1 : cab ε ≤ max (csame ε) (cab ε) := le_max_right _ _
  exact le_trans h1 (le_max_right _ _)

lemma mul_rpow_le_c_mul_rpow
    {ε K X : ℝ} (hK : K ≤ c ε) (hX0 : 0 ≤ X) :
    K * X ^ q ε ≤ c ε * X ^ q ε := by
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hX0 _)

lemma rho0_lt_one {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    rho0 ε < 1 := by
  dsimp [rho0]
  have hε_piDiv2 : ε < Real.pi / 2 := RobustSetBorell.eps_lt_pi_div_two_of_lt_quarter (hε_lt := hε_lt)
  have hε2_pos : 0 < ε / 2 := by nlinarith
  have hx1 : -(2 * Real.pi) < ε / 2 := by
    have hpi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
    linarith
  have hx2 : ε / 2 < 2 * Real.pi := by
    have hε2_lt : ε / 2 < Real.pi / 2 := by nlinarith [hε_piDiv2]
    have hpi_lt : (Real.pi / 2 : ℝ) < 2 * Real.pi := by nlinarith [Real.pi_pos]
    exact lt_trans hε2_lt hpi_lt
  have hcos_ne : Real.cos (ε / 2) ≠ 1 := by
    intro hcos_eq
    have hx0 : ε / 2 = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt hx1 hx2).1 hcos_eq
    have : ε = 0 := by nlinarith [hx0]
    exact (ne_of_gt hε) this
  exact lt_of_le_of_ne (Real.cos_le_one (ε / 2)) hcos_ne

lemma one_le_c_mul_rpow_of_xcut_lt
    {ε X : ℝ} (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hX0 : 0 ≤ X) (hxcut : xcut ε < X) :
    1 ≤ c ε * X ^ q ε := by
  have hxcut_pos : 0 < xcut ε := xcut_pos (hε := hε) (hε_lt := hε_lt)
  have hq0 : 0 ≤ q ε := le_of_lt (q_pos (hε_lt := hε_lt))
  have hXcut_le : xcut ε ≤ X := le_of_lt hxcut
  have hXq_ge : (xcut ε) ^ q ε ≤ X ^ q ε :=
    Real.rpow_le_rpow (le_of_lt hxcut_pos) hXcut_le hq0
  have hCbig_le : cbig ε ≤ c ε := cbig_le_c ε
  have hmul_le :
      (xcut ε) ^ q ε * (xcut ε) ^ (-(q ε)) ≤ X ^ q ε * (xcut ε) ^ (-(q ε)) :=
    mul_le_mul_of_nonneg_right hXq_ge (Real.rpow_nonneg (le_of_lt hxcut_pos) _)
  have hleft : (xcut ε) ^ q ε * (xcut ε) ^ (-(q ε)) = 1 := by
    calc
      (xcut ε) ^ q ε * (xcut ε) ^ (-(q ε)) = (xcut ε) ^ (q ε + (-(q ε))) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Real.rpow_add hxcut_pos (q ε) (-(q ε))).symm
      _ = (xcut ε) ^ (0 : ℝ) := by simp
      _ = 1 := by simp
  have hright : X ^ q ε * (xcut ε) ^ (-(q ε)) = cbig ε * X ^ q ε := by
    simp [cbig, mul_comm]
  have h1 : 1 ≤ X ^ q ε * (xcut ε) ^ (-(q ε)) := by
    simpa [hleft] using hmul_le
  have h2 : 1 ≤ cbig ε * X ^ q ε := by
    simpa [hright] using h1
  have h3 : cbig ε * X ^ q ε ≤ c ε * X ^ q ε :=
    mul_le_mul_of_nonneg_right hCbig_le (Real.rpow_nonneg hX0 _)
  exact le_trans h2 h3

end UniformPower

end BorellTexUniform

end

end Gaussian.RobustBorell
