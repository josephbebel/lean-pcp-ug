import Invariance.FKMW.Sigma.Algebra
import Invariance.FKMW.Regime.PLikeBounds
import Invariance.FKMW.Sigma.Expressions
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.L2Invariance.PLike
import Invariance.FKMW.SimilarSlices.StepC
open Finset

/-!
# The first term of the invariance bound at the paper's `σ`

At the paper's cutoff width `σ = sigmaPaper p d τ n`, the first term
`sigmaFirstTerm n p d σ C = σ · s(n,p) · C · √((4/n) · (plikeScalarFactor · d/(p(1-p))) · V)`
of the Gaussian-versus-slice bound is at most
`√(80e) · C · ρ_p^{d/5} · (τ^{1/30} + n^{-1/60}) · d^{3/10}`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean

open CubeGaussian

/-- For `0 < p < 1`, `n ≥ d²/(p(1-p))`, `0 < d`, `0 ≤ τ` and `0 < C`, the first term of the bound
at `σ = sigmaPaper p d τ n` satisfies
`sigmaFirstTerm n p d σ C ≤ √(80e) · C · ρ_p^{d/5} · (τ^{1/30} + n^{-1/60}) · d^{3/10}`,
where `ρ_p = CubeGaussian.replaceOnK p`. -/
lemma sigmaPaper_mixtureTerm_le_paperRate
    {n d : ℕ} {p τ : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ)
    (C : ℝ) (hC_pos : 0 < C) :
    let σ : ℝ := sigmaPaper p d τ n
    sigmaFirstTerm n p d σ C
      ≤
      (Real.sqrt ((80 : ℝ) * Real.exp 1)) * C *
        ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)) *
          (d : ℝ) ^ ((3 : ℝ) / 10)) := by
  intro σ
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hp1p_ne : p * (1 - p) ≠ 0 := ne_of_gt hp1p_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
  have hσ_pos : 0 < σ :=
    sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d) hn_pos hd_pos hτ_nonneg
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos

  have hbracket_le : plikeVarianceFactor n p d ≤ (10 : ℝ) :=
    plikeVarianceFactor_le_ten (n := n) (d := d) (p := p) hn_pos
      (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large

  have hplike_le : plikeScalarFactor n p d ≤ (2 : ℝ) * Real.exp 1 :=
    plikeScalarFactor_le_two_mul_exp_one (n := n) (d := d) (p := p) hn_pos
      (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large

  have hplike_nonneg : 0 ≤ plikeScalarFactor n p d := by
    -- `plikeScalarFactor` is a product of two terms of the form `1 + nonneg`.
    have hp1p_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp_pos.le hp1_pos.le
    have hterm1 : 0 ≤ 1 + 4 * (d : ℝ) ^ 2 / n := by positivity
    have hexp_nonneg : 0 ≤ Real.exp 1 - 1 := by
      exact sub_nonneg.mpr (show (1 : ℝ) ≤ Real.exp 1 by simp)
    have hcoeff_nonneg :
        0 ≤ (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) := by
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      exact div_nonneg (Real.sqrt_nonneg _) hp1p_nonneg
    have hterm2 :
        0 ≤ 1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) := by
      have : 0 ≤ ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) :=
        mul_nonneg hcoeff_nonneg hexp_nonneg
      exact add_nonneg (by norm_num) this
    dsimp [plikeScalarFactor]
    exact mul_nonneg hterm1 hterm2

  -- First, simplify the `s * sqrt(...)` factor.
  set X : ℝ :=
    (4 / n) *
      ((plikeScalarFactor n p d * d / (p * (1 - p))) *
        plikeVarianceFactor n p d)
  have hX_le :
      X ≤ (4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) * (10 : ℝ)) := by
    have hnonneg : 0 ≤ (4 / n : ℝ) := by positivity
    have hnonneg2 : 0 ≤ (plikeScalarFactor n p d * d / (p * (1 - p)) : ℝ) := by
      have : 0 ≤ plikeScalarFactor n p d * (d : ℝ) := mul_nonneg hplike_nonneg (Nat.cast_nonneg _)
      exact mul_nonneg this (inv_nonneg.2 (le_of_lt hp1p_pos))
    have := mul_le_mul_of_nonneg_left hbracket_le hnonneg2
    have := mul_le_mul_of_nonneg_left this hnonneg
    simpa [X, mul_assoc, mul_left_comm, mul_comm] using this

  have hsqrt_le : Real.sqrt X ≤ Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) * (10 : ℝ))) := by
    exact Real.sqrt_le_sqrt hX_le

  have hs_sqrt :
      StandardizedWeight.s n p * Real.sqrt X
        ≤ Real.sqrt ((80 : ℝ) * Real.exp 1) * (d : ℝ) ^ ((1 : ℝ) / 2) := by
    -- Replace `sqrt X` by the bound and fold the `s`-factor into a single square root.
    have hs_nonneg : 0 ≤ StandardizedWeight.s n p := by
      -- `s = sqrt(p(1-p)n)`.
      simpa [StandardizedWeight.s] using (Real.sqrt_nonneg (p * (1 - p) * (n : ℝ)))
    have hstep1 :
        StandardizedWeight.s n p * Real.sqrt X ≤
          StandardizedWeight.s n p *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) * (10 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left hsqrt_le hs_nonneg
    set Y : ℝ := (4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) * (10 : ℝ))
    have hcomb :
        StandardizedWeight.s n p * Real.sqrt Y = Real.sqrt ((p * (1 - p) * (n : ℝ)) * Y) := by
      have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
      have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_posR
      have ha_nonneg : 0 ≤ (p * (1 - p) * (n : ℝ)) := mul_nonneg hp1p_nonneg hn_nonneg
      -- `sqrt(a*b) = sqrt a * sqrt b` (then rewrite `s = sqrt a`).
      simpa [StandardizedWeight.s, mul_assoc] using (Real.sqrt_mul ha_nonneg Y).symm
    have hcancel : (p * (1 - p) * (n : ℝ)) * Y = (40 : ℝ) * plikeScalarFactor n p d * (d : ℝ) := by
      -- Cancel `n` and `p(1-p)` inside the product.
      dsimp [Y]
      field_simp [hn_ne, hp1p_ne]
      ring
    have hmain_eq :
        StandardizedWeight.s n p * Real.sqrt Y =
          Real.sqrt ((40 : ℝ) * (plikeScalarFactor n p d) * (d : ℝ)) := by
      calc
        StandardizedWeight.s n p * Real.sqrt Y
            = Real.sqrt ((p * (1 - p) * (n : ℝ)) * Y) := hcomb
        _ = Real.sqrt ((40 : ℝ) * (plikeScalarFactor n p d) * (d : ℝ)) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using congrArg Real.sqrt hcancel
    -- Now use `plikeScalarFactor ≤ 2*exp(1)` and split out `sqrt d`.
    have h40_nonneg : 0 ≤ (40 : ℝ) := by norm_num
    have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have hmon :
        Real.sqrt ((40 : ℝ) * (plikeScalarFactor n p d) * (d : ℝ))
          ≤ Real.sqrt ((40 : ℝ) * ((2 : ℝ) * Real.exp 1) * (d : ℝ)) := by
      have hle :
          (40 : ℝ) * (plikeScalarFactor n p d) * (d : ℝ)
            ≤ (40 : ℝ) * ((2 : ℝ) * Real.exp 1) * (d : ℝ) := by
        have : (40 : ℝ) * (plikeScalarFactor n p d) ≤ (40 : ℝ) * ((2 : ℝ) * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hplike_le (by norm_num)
        have := mul_le_mul_of_nonneg_right this hd_nonneg
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      exact Real.sqrt_le_sqrt hle
    have hsimp :
        Real.sqrt ((40 : ℝ) * ((2 : ℝ) * Real.exp 1) * (d : ℝ))
          = Real.sqrt ((80 : ℝ) * Real.exp 1) * (d : ℝ) ^ ((1 : ℝ) / 2) := by
      -- `sqrt((80*e)*d) = sqrt(80*e) * sqrt d`.
      have h80e_nonneg : 0 ≤ (80 : ℝ) * Real.exp 1 := by positivity
      have hmul :
          Real.sqrt (((80 : ℝ) * Real.exp 1) * (d : ℝ)) =
            Real.sqrt ((80 : ℝ) * Real.exp 1) * Real.sqrt (d : ℝ) := by
        simp [mul_assoc]
      have hsqrt_d : Real.sqrt (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) := by
        simp [Real.sqrt_eq_rpow]
      -- `40 · (2e) = 80e`.
      have hrew : (40 : ℝ) * ((2 : ℝ) * Real.exp 1) * (d : ℝ) = ((80 : ℝ) * Real.exp 1) * (d : ℝ) := by ring
      calc
        Real.sqrt ((40 : ℝ) * ((2 : ℝ) * Real.exp 1) * (d : ℝ))
            = Real.sqrt (((80 : ℝ) * Real.exp 1) * (d : ℝ)) := by simp [hrew]
        _ = Real.sqrt ((80 : ℝ) * Real.exp 1) * Real.sqrt (d : ℝ) := hmul
        _ = Real.sqrt ((80 : ℝ) * Real.exp 1) * (d : ℝ) ^ ((1 : ℝ) / 2) := by simp [hsqrt_d]
    calc
      StandardizedWeight.s n p * Real.sqrt X
          ≤ StandardizedWeight.s n p * Real.sqrt Y := by
              simpa [Y] using hstep1
      _ = Real.sqrt ((40 : ℝ) * (plikeScalarFactor n p d) * (d : ℝ)) := hmain_eq
      _ ≤ Real.sqrt ((40 : ℝ) * ((2 : ℝ) * Real.exp 1) * (d : ℝ)) := hmon
      _ = Real.sqrt ((80 : ℝ) * Real.exp 1) * (d : ℝ) ^ ((1 : ℝ) / 2) := by simpa [mul_assoc] using hsimp

  -- Multiply by `σ` and `C`, then apply `sigmaPaper_mul_d_rpow_one_half_le_paperRate`.
  have hσrate :
      σ * (d : ℝ) ^ ((1 : ℝ) / 2) ≤
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)) *
          (d : ℝ) ^ ((3 : ℝ) / 10) :=
    sigmaPaper_mul_d_rpow_one_half_le_paperRate (p := p) (τ := τ) (n := n) (d := d)
      hd_pos hτ_nonneg

  have hconst_nonneg : 0 ≤ Real.sqrt ((80 : ℝ) * Real.exp 1) := Real.sqrt_nonneg _
  have hpref_nonneg : 0 ≤ (Real.sqrt ((80 : ℝ) * Real.exp 1)) * C :=
    mul_nonneg hconst_nonneg hC_nonneg

  calc
    sigmaFirstTerm n p d σ C
        = σ * StandardizedWeight.s n p * (C * Real.sqrt X) := by
            simp [sigmaFirstTerm, X, plikeVarianceFactor]
    _ 
        = (C * σ) * (StandardizedWeight.s n p * Real.sqrt X) := by ring
    _ ≤ (C * σ) * (Real.sqrt ((80 : ℝ) * Real.exp 1) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left hs_sqrt ?_
          exact mul_nonneg hC_nonneg hσ_nonneg
    _ = (Real.sqrt ((80 : ℝ) * Real.exp 1) * C) * (σ * (d : ℝ) ^ ((1 : ℝ) / 2)) := by ring
    _ ≤ (Real.sqrt ((80 : ℝ) * Real.exp 1) * C) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
            (τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)) *
            (d : ℝ) ^ ((3 : ℝ) / 10)) := by
          exact mul_le_mul_of_nonneg_left hσrate hpref_nonneg
    _ = (Real.sqrt ((80 : ℝ) * Real.exp 1)) * C *
        ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)) *
          (d : ℝ) ^ ((3 : ℝ) / 10)) := by ring

end

end

end
