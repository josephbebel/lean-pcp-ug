import Gaussian.RobustBorell.Sets.UniformPower.Constants

/-!
# Positivity facts for the uniform set theorem

`UniformPowerFactPack ε` bundles the positivity and comparison facts about the constants of the
uniform set theorem needed in its proof, and `uniformPower_factPack` proves them for
`0 < ε < 1/4`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

/-- Facts about the constants of the uniform set theorem at `ε`: `0 < p ≤ 1`, `0 < q`, positivity of
`closeTRScaleConst`, `closeTRConst`, `gap`, `xcut` and `cbig`, the bound of `xcut` by its third
defining term, and `rho0 ε < 1`. -/
structure UniformPowerFactPack (ε : ℝ) where
  hp_pos : 0 < UniformPower.p ε
  hp_le_one : UniformPower.p ε ≤ 1
  hq_pos : 0 < UniformPower.q ε
  hscale_pos : 0 < RobustSetBorell.closeTRScaleConst ε
  hclose_pos : 0 < RobustSetBorell.closeTRConst ε
  hgap_pos : 0 < UniformPower.gap ε
  hXcut_pos : 0 < UniformPower.xcut ε
  hXcut_le_crit :
    UniformPower.xcut ε ≤
      (((UniformPower.gap ε / 2) /
            (RobustSetBorell.closeTRConst ε *
              (RobustSetBorell.Ktrans ^ UniformPower.p ε))) ^
        (1 / UniformPower.p ε) : ℝ)
  hCbig_pos : 0 < UniformPower.cbig ε
  hrho0_lt_one : UniformPower.rho0 ε < 1

/-- The facts of `UniformPowerFactPack ε` hold for `0 < ε < 1/4`. -/
theorem uniformPower_factPack
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    UniformPowerFactPack ε := by
  have hp_pos : 0 < UniformPower.p ε := UniformPower.p_pos (hε_lt := hε_lt)
  have hp_le_one : UniformPower.p ε ≤ 1 := by
    have hp_le_half : UniformPower.p ε ≤ (1 / 2 : ℝ) := by
      dsimp [UniformPower.p]
      have h : 0 ≤ 2 * ε := by positivity
      exact sub_le_self _ h
    exact le_trans hp_le_half
      (half_le_self (a := (1 : ℝ)) (show (0 : ℝ) ≤ 1 from zero_le_one))
  have hq_pos : 0 < UniformPower.q ε := UniformPower.q_pos (hε_lt := hε_lt)
  have hmatch_nonneg : 0 ≤ RobustSetBorell.matchConst ε := by
    dsimp [RobustSetBorell.matchConst]
    exact le_trans (by norm_num) (le_max_right _ _)
  have hscale_pos : 0 < RobustSetBorell.closeTRScaleConst ε := by
    dsimp [RobustSetBorell.closeTRScaleConst]
    have hbase_pos : (0 : ℝ) < 1 + RobustSetBorell.matchConst ε := by
      nlinarith [hmatch_nonneg]
    exact Real.rpow_pos_of_pos hbase_pos _
  have hsame_pos : 0 < WitnessPower.sameTimeCcloseWindowConst_eta ε := by
    dsimp [WitnessPower.sameTimeCcloseWindowConst_eta]
    have h2pow : 0 ≤ (2 : ℝ) ^ (24 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hclose0 : 0 ≤ WitnessPower.sameTimeCcloseWindowConst ε :=
      WitnessPower.sameTimeCcloseWindowConst_nonneg (ε := ε)
    have hpow0 : 0 ≤ (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hrest0 :
        0 ≤ (2 : ℝ) ^ (24 : ℝ) *
              (WitnessPower.sameTimeCcloseWindowConst ε *
                    (2 : ℝ) ^ (1 / 2 - 2 * ε : ℝ)) :=
      mul_nonneg h2pow (mul_nonneg hclose0 hpow0)
    nlinarith
  have hclose_pos : 0 < RobustSetBorell.closeTRConst ε := by
    dsimp [RobustSetBorell.closeTRConst]
    exact mul_pos hscale_pos hsame_pos
  have hgap_pos : 0 < UniformPower.gap ε := UniformPower.gap_pos (hε := hε)
  have hXcut_pos : 0 < UniformPower.xcut ε := UniformPower.xcut_pos (hε := hε) (hε_lt := hε_lt)
  have hXcut_le_crit := UniformPower.xcut_le_closeTR_crit ε
  have hCbig_pos : 0 < UniformPower.cbig ε := UniformPower.cbig_pos (ε := ε) hε hε_lt
  have hrho0_lt_one : UniformPower.rho0 ε < 1 :=
    UniformPower.rho0_lt_one (hε := hε) (hε_lt := hε_lt)
  exact
    { hp_pos := hp_pos
      hp_le_one := hp_le_one
      hq_pos := hq_pos
      hscale_pos := hscale_pos
      hclose_pos := hclose_pos
      hgap_pos := hgap_pos
      hXcut_pos := hXcut_pos
      hXcut_le_crit := hXcut_le_crit
      hCbig_pos := hCbig_pos
      hrho0_lt_one := hrho0_lt_one }

end BorellTexUniform

end

end Gaussian.RobustBorell
