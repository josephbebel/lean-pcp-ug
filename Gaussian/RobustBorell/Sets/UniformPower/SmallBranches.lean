import Gaussian.RobustBorell.Sets.UniformPower.Constants
import Gaussian.RobustBorell.Sets.UniformPower.SmallScaleSetup
import Gaussian.RobustBorell.PaperMoment.Witness.TimeRevBounds
import Gaussian.RobustBorell.Assembly.DegenerateSlopeExclusion
import Gaussian.RobustBorell.Sets.UniformFacts
import Gaussian.RobustBorell.TimeReversal.PowerBounds

/-!
# The three cases of the time-reversal conclusion at small scale

In the proof of the robust Borell inequality for sets with exponent `1/4 - ε`
(`robust_gaussian_stability_set_borellTex_aux`), the time-reversal conclusion at correlation
`θ ∈ [sin(ε/2), sin ε]` has three cases. This file bounds `γ(A △ H) ≤ C(ε) X^q` in the
same-time case (`sameTime_branch_bound`) and the small-`s` case (`smallS_branch_bound`), where
`X = δ/√(1-ρ)` and `q = UniformPower.q ε`. The third case cannot occur at small scale
(`coarse_branch_false`): the noise stability of `A` at `θ` cannot be both within `δθ` of
`J(1/2, 1/2; θ) ≥ 1/4 + ε/(4π)` and at most `1/4 + εcloseTR/2` when `δθ` and `εcloseTR` are at
most `ε/(8π)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

/-- In the small-scale data `d`, if `δθ ≤ 1/2` and `εcloseTR ≤ closeTRConst ε * δθ^p`, the
small-`s` error `smallSSetWitnessMeanHalf t εcloseTR δθ` (with `t = -log θ`) is at most
`smallSConst ε * δθ^p`, where `p = UniformPower.p ε`. -/
theorem smallS_witness_bound_of_data
    {ε ρ δ : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (d : SmallScaleBranchData n A ε ρ δ)
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_piDiv2 : ε < Real.pi / 2)
    (hδθ_half : d.δθ ≤ (1 / 2 : ℝ))
    (hcloseTR_le : d.εcloseTR ≤ RobustSetBorell.closeTRConst ε * d.δθ ^ (UniformPower.p ε)) :
    smallSSetWitnessMeanHalf (section6_paperBaseTime d.θ) d.εcloseTR d.δθ ≤
      RobustSetBorell.smallSConst ε * d.δθ ^ (UniformPower.p ε) := by
  let p : ℝ := UniformPower.p ε
  have hcoef_le :
      (smallS_Csync (section6_paperBaseTime d.θ) /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (smallS_Csync (section6_paperBaseTime d.θ))) : ℝ) ≤
        RobustSetBorell.smallSCoefConst ε := by
    have :=
      BorellTexUniform.WitnessPower.smallS_coef_baseTime_le_CsyncWindowConst
        (ε := ε) (θ := d.θ) hε hε_piDiv2 d.hθwin
    simpa [RobustSetBorell.smallSCoefConst, BorellTexUniform.WitnessPower.baseIsoHalf] using this
  have hεclose_nonneg : 0 ≤ d.εcloseTR := by
    rw [d.hεclose_def]
    refine mul_nonneg ?_ ?_
    · simpa [section6SameTimePrefactor] using section6SameTimePrefactor_nonneg d.t₀ d.s ε
    · exact section6_paperSameTimeWitnessKminMixed_paper_nonneg (η := d.η) (ρ := d.θ)
        (t₀ := d.t₀) (α := ε) (δ := d.δθ)
  have hδθ0 : 0 ≤ d.δθ := le_of_lt d.hδθ_pos
  have hsum_le :
      d.εcloseTR + d.δθ ≤ (RobustSetBorell.closeTRConst ε + 1) * d.δθ ^ p := by
    have hδθ1 : d.δθ ≤ 1 := by
      linarith
    have hp0 : 0 ≤ p := le_of_lt (UniformPower.p_pos (hε_lt := hε_lt))
    have hp_le_one : p ≤ 1 := by
      have hp_le_half : p ≤ (1 / 2 : ℝ) := by
        dsimp [p, UniformPower.p]
        have h : 0 ≤ 2 * ε := by positivity
        exact sub_le_self _ h
      exact le_trans hp_le_half (half_le_self (a := (1 : ℝ)) (show (0 : ℝ) ≤ 1 from zero_le_one))
    have hδθ_le_rpow : d.δθ ≤ d.δθ ^ p := by
      have := Real.rpow_le_rpow_of_exponent_ge' hδθ0 hδθ1 hp0 hp_le_one
      simpa [Real.rpow_one] using this
    have hδθ_le' : d.δθ ≤ 1 * d.δθ ^ p := by simpa [one_mul] using hδθ_le_rpow
    have hsum1 :
        d.εcloseTR + d.δθ ≤
          RobustSetBorell.closeTRConst ε * d.δθ ^ p + (1 * d.δθ ^ p) :=
      add_le_add hcloseTR_le hδθ_le'
    have hsum2 :
        RobustSetBorell.closeTRConst ε * d.δθ ^ p + (1 * d.δθ ^ p) =
          (RobustSetBorell.closeTRConst ε + 1) * d.δθ ^ p := by
      ring
    exact le_trans hsum1 (le_of_eq hsum2)
  have hdef :
      smallSSetWitnessMeanHalf (section6_paperBaseTime d.θ) d.εcloseTR d.δθ =
        (smallS_Csync (section6_paperBaseTime d.θ) /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (smallS_Csync (section6_paperBaseTime d.θ))) : ℝ) * (d.εcloseTR + d.δθ) := by
    dsimp [smallSSetWitnessMeanHalf]
    exact (div_mul_eq_mul_div
      (smallS_Csync (section6_paperBaseTime d.θ))
      (((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
        (smallS_Csync (section6_paperBaseTime d.θ))) : ℝ)
      (d.εcloseTR + d.δθ)).symm
  calc
    smallSSetWitnessMeanHalf (section6_paperBaseTime d.θ) d.εcloseTR d.δθ
        = (smallS_Csync (section6_paperBaseTime d.θ) /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^
              (smallS_Csync (section6_paperBaseTime d.θ))) : ℝ) * (d.εcloseTR + d.δθ) := hdef
    _ ≤ RobustSetBorell.smallSCoefConst ε *
          ((RobustSetBorell.closeTRConst ε + 1) * d.δθ ^ p) := by
          have hsum0 : 0 ≤ d.εcloseTR + d.δθ := add_nonneg hεclose_nonneg hδθ0
          have hcoef0 : 0 ≤ RobustSetBorell.smallSCoefConst ε :=
            RobustSetBorell.smallSCoefConst_nonneg (ε := ε)
          exact mul_le_mul hcoef_le hsum_le hsum0 hcoef0
    _ = RobustSetBorell.smallSConst ε * d.δθ ^ p := by
          dsimp [RobustSetBorell.smallSConst, RobustSetBorell.smallSCoefConst]
          ring

/-- The same-time case: if `γ(A △ H) ≤ section6TimeRevRHS θ εcloseTR`, with
`εcloseTR ≤ closeTRConst ε * δθ^p`, `0 < δθ ≤ 1/2` and `δθ ≤ Ktrans * X`, then
`γ(A △ H) ≤ csame ε * X^q`. -/
theorem sameTime_branch_bound
    {ε θ X δθ εcloseTR : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)} {a : Fin n → ℝ} {b : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_piDiv2 : ε < Real.pi / 2)
    (hθwin : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (hX0 : 0 ≤ X) (hδθ_pos : 0 < δθ) (hδθ_half : δθ ≤ (1 / 2 : ℝ))
    (hclose_pos : 0 < RobustSetBorell.closeTRConst ε)
    (hcloseTR_le : εcloseTR ≤ RobustSetBorell.closeTRConst ε * δθ ^ (UniformPower.p ε))
    (hδθ_le : δθ ≤ RobustSetBorell.Ktrans * X)
    (hsymm :
      gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
        section6TimeRevRHS θ εcloseTR) :
    gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
      UniformPower.csame ε * X ^ (UniformPower.q ε) := by
  let q : ℝ := UniformPower.q ε
  let p : ℝ := UniformPower.p ε
  have hq0 : 0 ≤ q := le_of_lt (UniformPower.q_pos (hε_lt := hε_lt))
  have hδθ1 : δθ ≤ 1 := le_trans hδθ_half (by norm_num)
  have hTR :=
    BorellTexUniform.timeRev_RHS_le_thetaWindow_borellScale
      (ε := ε) (θ := θ) (εcloseTR := εcloseTR)
      (Cclose := RobustSetBorell.closeTRConst ε) (X := δθ)
      hε hε_lt hε_piDiv2 hθwin (le_of_lt hδθ_pos) hδθ1 (le_of_lt hclose_pos)
      (by simpa [p, UniformPower.p] using hcloseTR_le)
  have hδθq_le :
      δθ ^ q ≤ (RobustSetBorell.Ktrans ^ q) * X ^ q :=
    RobustSetBorell.deltaTransfer_rpow_le (X := X) (δθ := δθ) (q := q)
      RobustSetBorell.Ktrans_pos hX0 hδθ_pos hq0 hδθ_le
  have hbound :
      gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
        (8 *
            (RobustSetBorell.closeTRConst ε +
              (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt (RobustSetBorell.closeTRConst ε))) *
          δθ ^ q := by
    have hTR' : section6TimeRevRHS θ εcloseTR ≤
        (8 *
            (RobustSetBorell.closeTRConst ε +
              (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt (RobustSetBorell.closeTRConst ε))) *
          δθ ^ q := by
      simpa [section6TimeRevRHS, section6_paperBaseTime, q, UniformPower.q] using hTR
    exact le_trans hsymm hTR'
  set coef : ℝ :=
    8 *
      (RobustSetBorell.closeTRConst ε +
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt (RobustSetBorell.closeTRConst ε))
  have hcoef_nonneg : 0 ≤ coef := by
    dsimp [coef]
    exact RobustSetBorell.timeRevCoef_nonneg (ε := ε) (Cclose := RobustSetBorell.closeTRConst ε)
      hε hε_piDiv2 (le_of_lt hclose_pos)
  have hmul_le : coef * (δθ ^ q) ≤ coef * ((RobustSetBorell.Ktrans ^ q) * (X ^ q)) :=
    mul_le_mul_of_nonneg_left hδθq_le hcoef_nonneg
  have hcoefX :
      coef * ((RobustSetBorell.Ktrans ^ q) * X ^ q) = UniformPower.csame ε * X ^ q := by
    dsimp [UniformPower.csame, coef, q]
    ring
  calc
    gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})
        ≤ coef * ((RobustSetBorell.Ktrans ^ q) * X ^ q) := le_trans hbound hmul_le
    _ = UniformPower.csame ε * X ^ q := hcoefX

/-- The small-`s` case: if `γ(A △ H) ≤ 8 max(εAB, (e^{2t} - 1)^{1/4} √εAB)` with `t = -log θ`,
`εAB ≤ smallSConst ε * δθ^p`, `0 < δθ ≤ 1/2` and `δθ ≤ Ktrans * X`, then
`γ(A △ H) ≤ cab ε * X^q`. -/
theorem smallS_branch_bound
    {ε θ X δθ εAB : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)} {a : Fin n → ℝ} {b : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_piDiv2 : ε < Real.pi / 2)
    (hθwin : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (hX0 : 0 ≤ X) (hδθ_pos : 0 < δθ) (hδθ_half : δθ ≤ (1 / 2 : ℝ))
    (hεAB_le : εAB ≤ RobustSetBorell.smallSConst ε * δθ ^ (UniformPower.p ε))
    (hδθ_le : δθ ≤ RobustSetBorell.Ktrans * X)
    (hsymm :
      gaussianMeasure' n
          (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 *
          max εAB
            ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt εAB)) :
    gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
      UniformPower.cab ε * X ^ (UniformPower.q ε) := by
  let q : ℝ := UniformPower.q ε
  let p : ℝ := UniformPower.p ε
  have hq0 : 0 ≤ q := le_of_lt (UniformPower.q_pos (hε_lt := hε_lt))
  have hδθ1 : δθ ≤ 1 := by nlinarith [hδθ_half]
  have hTR :=
    BorellTexUniform.timeRev_RHS_le_thetaWindow_borellScale
      (ε := ε) (θ := θ) (εcloseTR := εAB)
      (Cclose := RobustSetBorell.smallSConst ε) (X := δθ)
      hε hε_lt hε_piDiv2 hθwin (le_of_lt hδθ_pos) hδθ1
      (RobustSetBorell.smallSConst_nonneg (ε := ε)) (by simpa [p, UniformPower.p] using hεAB_le)
  have hδθq_le :
      δθ ^ q ≤ (RobustSetBorell.Ktrans ^ q) * X ^ q :=
    RobustSetBorell.deltaTransfer_rpow_le (X := X) (δθ := δθ) (q := q)
      RobustSetBorell.Ktrans_pos hX0 hδθ_pos hq0 hδθ_le
  have hbound :
      gaussianMeasure' n
          (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
        (8 *
            (RobustSetBorell.smallSConst ε +
              (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt (RobustSetBorell.smallSConst ε))) *
          δθ ^ q := by
    have hTR' :
        8 *
            max εAB
              ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt εAB) ≤
          (8 *
              (RobustSetBorell.smallSConst ε +
                (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
                  Real.sqrt (RobustSetBorell.smallSConst ε))) *
            δθ ^ q := by
      simpa [q, UniformPower.q, section6_paperBaseTime] using hTR
    exact le_trans hsymm hTR'
  set coef : ℝ :=
    8 *
      (RobustSetBorell.smallSConst ε +
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt (RobustSetBorell.smallSConst ε))
  have hcoef_nonneg : 0 ≤ coef := by
    dsimp [coef]
    exact RobustSetBorell.timeRevCoef_nonneg (ε := ε) (Cclose := RobustSetBorell.smallSConst ε)
      hε hε_piDiv2 (RobustSetBorell.smallSConst_nonneg (ε := ε))
  have hmul_le : coef * (δθ ^ q) ≤ coef * ((RobustSetBorell.Ktrans ^ q) * (X ^ q)) :=
    mul_le_mul_of_nonneg_left hδθq_le hcoef_nonneg
  have hcoefX :
      coef * ((RobustSetBorell.Ktrans ^ q) * X ^ q) = UniformPower.cab ε * X ^ q := by
    dsimp [UniformPower.cab, coef, q]
    ring
  calc
    gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})
        ≤ coef * ((RobustSetBorell.Ktrans ^ q) * X ^ q) := le_trans hbound hmul_le
    _ = UniformPower.cab ε * X ^ q := hcoefX

/-- The third case is impossible at small scale: for `θ ∈ [sin(ε/2), sin ε]`, the noise stability
of `A` at `θ` cannot be both at least `J(1/2, 1/2; θ) - δθ` and at most `1/4 + εcloseTR/2` when
`εcloseTR` and `δθ` are at most `gap ε / 2 = ε/(8π)`. -/
theorem coarse_branch_false
    {ε θ δθ εcloseTR : ℝ} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hε : 0 < ε) (hε_piDiv2 : ε < Real.pi / 2)
    (hθwin : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (hnear_θ :
      gaussianNoiseStabilitySet (n := n) A θ ≥ borellJ (1 / 2) (1 / 2) θ - δθ)
    (hst_le : gaussianNoiseStabilitySet (n := n) A θ ≤ (1 / 4 : ℝ) + εcloseTR / 2)
    (hεclose_gap : εcloseTR ≤ UniformPower.gap ε / 2)
    (hδθ_gap : δθ ≤ UniformPower.gap ε / 2) :
    False := by
  have hgap_pos : 0 < UniformPower.gap ε := UniformPower.gap_pos (hε := hε)
  have hborell_gap :
      (1 / 4 : ℝ) + UniformPower.gap ε ≤ borellJ (1 / 2) (1 / 2) θ := by
    have :=
      BorellTexUniform.borellJ_half_half_ge_quarter_add_eps_div_four_pi_of_mem_thetaWindow
        (ε := ε) (θ := θ) hε hε_piDiv2 hθwin
    simpa [UniformPower.gap, div_eq_mul_inv, one_div, mul_assoc] using this
  have hlow1 :
      (1 / 4 : ℝ) + UniformPower.gap ε - δθ ≤ borellJ (1 / 2) (1 / 2) θ - δθ :=
    sub_le_sub_right hborell_gap δθ
  have hlow :
      (1 / 4 : ℝ) + UniformPower.gap ε - δθ ≤ gaussianNoiseStabilitySet (n := n) A θ :=
    le_trans hlow1 hnear_θ
  have hε2 : εcloseTR / 2 ≤ UniformPower.gap ε / 4 := by
    have h2 := div_le_div_of_nonneg_right hεclose_gap (by norm_num : (0 : ℝ) ≤ 2)
    have : (UniformPower.gap ε / 2) / 2 = UniformPower.gap ε / 4 := by ring
    exact le_trans h2 (le_of_eq this)
  have hhigh1 :
      (1 / 4 : ℝ) + εcloseTR / 2 ≤ (1 / 4 : ℝ) + UniformPower.gap ε / 4 := by
    simpa [add_assoc, add_left_comm, add_comm] using add_le_add_left hε2 (1 / 4 : ℝ)
  have hhigh :
      gaussianNoiseStabilitySet (n := n) A θ ≤ (1 / 4 : ℝ) + UniformPower.gap ε / 4 :=
    le_trans hst_le hhigh1
  have hcomp :
      (1 / 4 : ℝ) + UniformPower.gap ε - δθ ≤ (1 / 4 : ℝ) + UniformPower.gap ε / 4 :=
    le_trans hlow hhigh
  have hcomp' : UniformPower.gap ε - δθ ≤ UniformPower.gap ε / 4 := by
    have := add_le_add_left hcomp (-(1 / 4 : ℝ))
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  have hgap2 : UniformPower.gap ε / 2 ≤ UniformPower.gap ε - δθ := by
    have hadd := add_le_add_left hδθ_gap (UniformPower.gap ε / 2)
    have hadd' : δθ + UniformPower.gap ε / 2 ≤ UniformPower.gap ε := by
      refine le_trans hadd ?_
      exact le_of_eq (by ring)
    have hadd'' : UniformPower.gap ε / 2 + δθ ≤ UniformPower.gap ε := by
      simpa [add_assoc, add_left_comm, add_comm] using hadd'
    exact (le_sub_iff_add_le).2 hadd''
  have hbad : UniformPower.gap ε / 2 ≤ UniformPower.gap ε / 4 := le_trans hgap2 hcomp'
  have hmul := mul_le_mul_of_nonneg_right hbad (by norm_num : (0 : ℝ) ≤ 4)
  have hmul' : 2 * UniformPower.gap ε ≤ UniformPower.gap ε := by
    have h1 : (UniformPower.gap ε / 2) * 4 = 2 * UniformPower.gap ε := by ring
    have h2 : (UniformPower.gap ε / 4) * 4 = UniformPower.gap ε := by ring
    simpa [h1, h2] using hmul
  have hgap_le_zero : UniformPower.gap ε ≤ 0 := by linarith [hmul']
  exact (not_lt_of_ge hgap_le_zero) hgap_pos

end BorellTexUniform

end

end Gaussian.RobustBorell
