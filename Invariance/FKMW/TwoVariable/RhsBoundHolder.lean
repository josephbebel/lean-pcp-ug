import Invariance.FKMW.TwoVariable.RhsBound
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

/-!
# Hölder-based bounds for the smooth two-variable invariance step

Product-integral estimates for the stage terms of the Lindeberg replacement in the smooth
two-variable invariance step, and their `stepSup` form
(`stepSup_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound_holder`).

This is an alternative to
`TwoVarInvariance.RhsBound.stage_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound`
that avoids the pointwise domination `|t|^2 ≤ |t|^3 + 1` / `|t| ≤ |t|^3 + 1`: it bounds the
second- and first-power contributions `B2`, `B1` by Hölder's inequality, which gives the factors
`C^(2/3)` and `C^(1/3)` in place of `C + 1`, where `C` bounds the third absolute moment of the
split polynomial.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace TwoVarInvariance

namespace RhsBound

namespace CubeGaussian
open Boolean

variable {n : ℕ} {p0 : ℝ} {s : Finset (Fin n)} {k : Fin n}

/-- The third absolute moments of coordinate `k` before and after its replacement sum to at most
`1/√(p0(1-p0)) + 3`. -/
lemma integral_replaceOn_coord_add_le_standard
    (hp0 : 0 < p0) (hp1 : p0 < 1) (s : Finset (Fin n)) (k : Fin n)
    (hk : k ∉ s) :
    (∫ ω : CubeGaussian.Ω n,
        (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
          |LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
            (3 : ℕ)) ∂(CubeGaussian.μΩ (n := n) p0))
      ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
  have hcoord :=
    CubeGaussian.integral_abs_pow_three_replaceOn_coord_add_le
      (n := n) (p0 := p0) hp0 hp1 s k hk
  have hstd :
      (∫ b : Bool, |CubeGaussian.stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
        ≤ 1 / Real.sqrt (p0 * (1 - p0)) :=
    CubeGaussian.integral_abs_pow_three_stdBool_le_inv_sqrt (p0 := p0) hp0 hp1
  have hadd :
      (∫ b : Bool, |CubeGaussian.stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3
        ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hstd 3
  exact hcoord.trans (by simpa using hadd)

lemma cube_rpow_two_thirds_eq_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = x ^ (2 : ℕ) := by
  have hpow := (Real.rpow_mul (hx := hx) (x := x) (y := (3 : ℝ))
    (z := ((2 : ℝ) / 3))).symm
  calc
    (x ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = (x ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by simp
    _ = x ^ ((3 : ℝ) * ((2 : ℝ) / 3)) := by simpa using hpow
    _ = x ^ (2 : ℝ) := by norm_num
    _ = x ^ (2 : ℕ) := by simp

lemma cube_rpow_one_third_eq_self {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = x := by
  have hpow := (Real.rpow_mul (hx := hx) (x := x) (y := (3 : ℝ))
    (z := ((1 : ℝ) / 3))).symm
  calc
    (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (x ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by simp
    _ = x ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by simpa using hpow
    _ = x ^ (1 : ℝ) := by norm_num
    _ = x := by simp [Real.rpow_one]

/-- Hölder's inequality with exponents `3/2` and `3`:
`∫ x^(2/3) y^(1/3) ≤ (∫ x)^(2/3) (∫ y)^(1/3)` for nonnegative integrable `x, y`. -/
lemma integral_rpow_two_thirds_mul_rpow_one_third_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (x y : α → ℝ)
    (hx_nonneg : ∀ ω, 0 ≤ x ω)
    (hy_nonneg : ∀ ω, 0 ≤ y ω)
    (hx_int : Integrable x μ)
    (hy_int : Integrable y μ) :
    (∫ ω, (x ω) ^ ((2 : ℝ) / 3) * (y ω) ^ ((1 : ℝ) / 3) ∂μ) ≤
      (∫ ω, x ω ∂μ) ^ ((2 : ℝ) / 3) * (∫ ω, y ω ∂μ) ^ ((1 : ℝ) / 3) := by
  let f : α → ℝ := fun ω => (x ω) ^ ((2 : ℝ) / 3)
  let g : α → ℝ := fun ω => (y ω) ^ ((1 : ℝ) / 3)

  have hf_nonneg' : ∀ ω, 0 ≤ f ω := by
    intro ω
    exact Real.rpow_nonneg (hx_nonneg ω) _
  have hg_nonneg' : ∀ ω, 0 ≤ g ω := by
    intro ω
    exact Real.rpow_nonneg (hy_nonneg ω) _
  have hf_nonneg : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall hf_nonneg'
  have hg_nonneg : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall hg_nonneg'

  have hf_meas : AEStronglyMeasurable f μ := by
    have hcont : Continuous fun z : ℝ => z ^ ((2 : ℝ) / 3) := by
      have hz : 0 ≤ ((2 : ℝ) / 3) := by norm_num
      simpa using (continuous_rpow_const hz)
    simpa [f] using hcont.comp_aestronglyMeasurable hx_int.aestronglyMeasurable

  have hg_meas : AEStronglyMeasurable g μ := by
    have hcont : Continuous fun z : ℝ => z ^ ((1 : ℝ) / 3) := by
      have hz : 0 ≤ ((1 : ℝ) / 3) := by norm_num
      simpa using (continuous_rpow_const hz)
    simpa [g] using hcont.comp_aestronglyMeasurable hy_int.aestronglyMeasurable

  have h_f_pow : (fun ω => f ω ^ ((3 : ℝ) / 2)) = x := by
    funext ω
    have hpow := (Real.rpow_mul (hx := hx_nonneg ω) (x := x ω)
      (y := ((2 : ℝ) / 3)) (z := ((3 : ℝ) / 2))).symm
    calc
      f ω ^ ((3 : ℝ) / 2) = ((x ω) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by simp [f]
      _ = (x ω) ^ (((2 : ℝ) / 3) * ((3 : ℝ) / 2)) := by simpa using hpow
      _ = (x ω) ^ (1 : ℝ) := by
        have hexp : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = (1 : ℝ) := by norm_num
        simp [hexp]
      _ = x ω := by simp [Real.rpow_one]

  have h_g_pow : (fun ω => g ω ^ (3 : ℝ)) = y := by
    funext ω
    have hpow := (Real.rpow_mul (hx := hy_nonneg ω) (x := y ω)
      (y := ((1 : ℝ) / 3)) (z := (3 : ℝ))).symm
    calc
      g ω ^ (3 : ℝ) = ((y ω) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by simp [g]
      _ = (y ω) ^ (((1 : ℝ) / 3) * (3 : ℝ)) := by simpa using hpow
      _ = (y ω) ^ (1 : ℝ) := by
        have hexp : ((1 : ℝ) / 3) * (3 : ℝ) = (1 : ℝ) := by norm_num
        simp
      _ = y ω := by simp [Real.rpow_one]

  have h_f_abs_pow : (fun ω => |f ω| ^ ((3 : ℝ) / 2)) = x := by
    funext ω
    rw [abs_of_nonneg (hf_nonneg' ω)]
    exact congrFun h_f_pow ω

  have h_g_abs_pow : (fun ω => |g ω| ^ (3 : ℝ)) = y := by
    funext ω
    rw [abs_of_nonneg (hg_nonneg' ω)]
    exact congrFun h_g_pow ω

  have hf_mem : MemLp f (ENNReal.ofReal ((3 : ℝ) / 2)) μ := by
    have hp0 : (ENNReal.ofReal ((3 : ℝ) / 2)) ≠ 0 := by
      exact (ENNReal.ofReal_ne_zero_iff).2 (by norm_num)
    have hpTop : (ENNReal.ofReal ((3 : ℝ) / 2)) ≠ (⊤) := by simp
    have hInt : Integrable
        (fun ω => ‖f ω‖ ^ (ENNReal.ofReal ((3 : ℝ) / 2)).toReal) μ := by
      have htoReal : (ENNReal.ofReal ((3 : ℝ) / 2)).toReal = (3 : ℝ) / 2 := by
        simpa using (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2))
      have hIntAbs : Integrable (fun ω => |f ω| ^ ((3 : ℝ) / 2)) μ := by
        rw [h_f_abs_pow]
        exact hx_int
      simpa [Real.norm_eq_abs, htoReal] using hIntAbs
    exact (MeasureTheory.integrable_norm_rpow_iff (μ := μ) (f := f)
      (p := ENNReal.ofReal ((3 : ℝ) / 2)) hf_meas hp0 hpTop).1 hInt

  have hg_mem : MemLp g (ENNReal.ofReal (3 : ℝ)) μ := by
    have hp0 : (ENNReal.ofReal (3 : ℝ)) ≠ 0 := by
      exact (ENNReal.ofReal_ne_zero_iff).2 (by norm_num)
    have hpTop : (ENNReal.ofReal (3 : ℝ)) ≠ (⊤) := by simp
    have hInt : Integrable
        (fun ω => ‖g ω‖ ^ (ENNReal.ofReal (3 : ℝ)).toReal) μ := by
      have htoReal : (ENNReal.ofReal (3 : ℝ)).toReal = (3 : ℝ) := by simp
      have hIntAbs : Integrable (fun ω => |g ω| ^ (3 : ℝ)) μ := by
        rw [h_g_abs_pow]
        exact hy_int
      simpa [Real.norm_eq_abs, htoReal] using hIntAbs
    exact (MeasureTheory.integrable_norm_rpow_iff (μ := μ) (f := g)
      (p := ENNReal.ofReal (3 : ℝ)) hg_meas hp0 hpTop).1 hInt

  have hpq : ((3 : ℝ) / 2).HolderConjugate (3 : ℝ) := by
    refine Real.holderConjugate_iff.2 ?_
    constructor <;> norm_num

  have hholder :
      (∫ ω, f ω * g ω ∂μ) ≤
        (∫ ω, f ω ^ ((3 : ℝ) / 2) ∂μ) ^ (1 / ((3 : ℝ) / 2)) *
          (∫ ω, g ω ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) := by
    simpa using
      (MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
        (p := ((3 : ℝ) / 2)) (q := (3 : ℝ)) hpq hf_nonneg hg_nonneg hf_mem hg_mem)

  have hInt_fg :
      (∫ ω, f ω * g ω ∂μ) =
        ∫ ω, (x ω) ^ ((2 : ℝ) / 3) * (y ω) ^ ((1 : ℝ) / 3) ∂μ := by
    rfl
  have hInt_fp :
      (∫ ω, f ω ^ ((3 : ℝ) / 2) ∂μ) = ∫ ω, x ω ∂μ := by
    exact congrArg (fun h : α → ℝ => ∫ ω, h ω ∂μ) h_f_pow
  have hInt_gq :
      (∫ ω, g ω ^ (3 : ℝ) ∂μ) = ∫ ω, y ω ∂μ := by
    exact congrArg (fun h : α → ℝ => ∫ ω, h ω ∂μ) h_g_pow
  rw [hInt_fg, hInt_fp, hInt_gq] at hholder
  have h123 : 1 / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
  simpa [h123] using hholder

/-- If the third absolute moment of the split polynomial `polySplitB poly1 k` at stage `s` is at
most `C`, then `∫ |polySplitB|^2 · coordF ≤ C^(2/3) (1/√(p0(1-p0)) + 3)`, by Hölder. -/
lemma integral_B2_mul_coordF_le_rpow
    (hp0 : 0 < p0) (hp1 : p0 < 1)
    (poly1 : MultilinearPoly n)
    (hk : k ∉ s)
    {C : ℝ}
    (hC :
      (∫ ω : CubeGaussian.Ω n,
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
          ∂(CubeGaussian.μΩ (n := n) p0)) ≤ C) :
    let B2 : CubeGaussian.Ω n → ℝ :=
      fun ω =>
        |Lindeberg.polySplitB poly1 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (2 : ℕ)
    let coordF : CubeGaussian.Ω n → ℝ :=
      fun ω =>
        (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
          |LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
            (3 : ℕ))
    (∫ ω : CubeGaussian.Ω n, (B2 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
      ≤
    (C ^ ((2 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
  intro B2 coordF
  classical
  let B3 : CubeGaussian.Ω n → ℝ :=
    fun ω =>
      |Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)
  let μ : Measure (CubeGaussian.Ω n) := CubeGaussian.μΩ (n := n) p0

  have hB3coord :
      (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ)
        ≤ C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    simpa [μ, B3, coordF, mul_assoc, mul_left_comm, mul_comm] using
      (CubeGaussian.integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_of_polySplitB_bound
        (n := n) (p0 := p0) (s := s) (k := k) (hp0 := hp0) (hp1 := hp1)
        (poly := poly1) (hk := hk) (C := C) hC)

  have hcoord :
      (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ)
        ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    simpa [μ, coordF] using
      (integral_replaceOn_coord_add_le_standard
        (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1 hk)

  have hcoord_nonneg : 0 ≤ (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    simp [coordF, add_nonneg, abs_nonneg]

  have hC_nonneg : 0 ≤ C := by
    have hB3_nonneg : 0 ≤ (∫ ω : CubeGaussian.Ω n, B3 ω ∂μ) := by
      refine MeasureTheory.integral_nonneg ?_
      intro ω
      dsimp [B3]
      exact pow_nonneg (abs_nonneg _) _
    exact le_trans hB3_nonneg hC

  have hB3coord_int :
      Integrable (fun ω : CubeGaussian.Ω n => (B3 ω) * coordF ω) μ := by
    simpa [μ, B3, coordF, pow_three] using
      (CubeGaussian.integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn
        (n := n) (p0 := p0) hp0 hp1 (poly := poly1) (k := k) (s := s))

  have hcoord_int : Integrable coordF μ := by
    simpa [μ, coordF] using
      (TwoVarInvariance.RhsBound.CubeGaussian.coordFactor_integrable (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1)

  have hholder :=
    integral_rpow_two_thirds_mul_rpow_one_third_le μ
      (fun ω => (B3 ω) * coordF ω) coordF
      (fun ω => mul_nonneg (by dsimp [B3]; positivity)
        (by simp [coordF, add_nonneg, abs_nonneg]))
      (fun ω => by simp [coordF, add_nonneg, abs_nonneg])
      hB3coord_int hcoord_int

  have hEq_fg :
      (fun ω : CubeGaussian.Ω n =>
        ((B3 ω) * coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3)) =
        (fun ω : CubeGaussian.Ω n => (B2 ω) * coordF ω) := by
    funext ω
    have hB3_nonneg : 0 ≤ B3 ω := by
      dsimp [B3]
      positivity
    have hcoord_nonneg' : 0 ≤ coordF ω := by
      simp [coordF, add_nonneg, abs_nonneg]
    have hcoord_pow :
        (coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3) = coordF ω := by
      have hmul := Real.rpow_add_of_nonneg hcoord_nonneg'
        (by positivity : 0 ≤ ((2 : ℝ) / 3)) (by positivity : 0 ≤ ((1 : ℝ) / 3))
      calc
        (coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3) =
            (coordF ω) ^ (((2 : ℝ) / 3) + ((1 : ℝ) / 3)) := hmul.symm
        _ = (coordF ω) ^ (1 : ℝ) := by norm_num
        _ = coordF ω := by simp [Real.rpow_one]
    have hB3_pow : (B3 ω) ^ ((2 : ℝ) / 3) = B2 ω := by
      dsimp [B3, B2]
      exact cube_rpow_two_thirds_eq_sq (abs_nonneg _)
    calc
      ((B3 ω) * coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3) =
          (B3 ω) ^ ((2 : ℝ) / 3) *
            ((coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3)) := by
        rw [Real.mul_rpow hB3_nonneg hcoord_nonneg']
        ring
      _ = (B3 ω) ^ ((2 : ℝ) / 3) * coordF ω := by rw [hcoord_pow]
      _ = (B2 ω) * coordF ω := by rw [hB3_pow]

  have hInt_fg :
      (∫ ω : CubeGaussian.Ω n,
        ((B3 ω) * coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3) ∂μ) =
        ∫ ω : CubeGaussian.Ω n, (B2 ω) * coordF ω ∂μ := by
    exact congrArg (fun h : CubeGaussian.Ω n → ℝ => ∫ ω, h ω ∂μ) hEq_fg

  have hfg :
      (∫ ω : CubeGaussian.Ω n, (B2 ω) * (coordF ω) ∂μ) ≤
        (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ) ^ ((2 : ℝ) / 3) *
          (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) ^ ((1 : ℝ) / 3) := by
    rw [← hInt_fg]
    exact hholder

  -- Insert the bounds `hB3coord` and `hcoord`, then simplify the `rpow` factors.
  have hD_nonneg : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) : ℝ) + 3 := by
    have : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) : ℝ) := by positivity
    exact add_nonneg this (by positivity)

  have hB3coord' :
      (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ) ^ ((2 : ℝ) / 3)
        ≤ (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((2 : ℝ) / 3) := by
    exact Real.rpow_le_rpow (MeasureTheory.integral_nonneg (fun ω => mul_nonneg (by positivity [B3]) (by positivity [coordF]))
      ) hB3coord (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)

  have hcoord' :
      (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) ^ ((1 : ℝ) / 3)
        ≤ (((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((1 : ℝ) / 3) := by
    exact Real.rpow_le_rpow hcoord_nonneg hcoord (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)

  have hmain :
      (∫ ω : CubeGaussian.Ω n, (B2 ω) * (coordF ω) ∂μ)
        ≤ (C ^ ((2 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    calc
      (∫ ω : CubeGaussian.Ω n, (B2 ω) * (coordF ω) ∂μ)
          ≤
        (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ) ^ ((2 : ℝ) / 3) *
          (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) ^ ((1 : ℝ) / 3) := hfg
      _ ≤
        (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((2 : ℝ) / 3) *
          (((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((1 : ℝ) / 3) := by
            gcongr
      _ =
        (C ^ ((2 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
            have hmul :
                (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((2 : ℝ) / 3)
                  =
                (C ^ ((2 : ℝ) / 3)) *
                  (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3)) := by
              -- distribute rpow across the product (requires nonnegativity)
              simpa using (Real.mul_rpow hC_nonneg hD_nonneg (x := C)
                (y := ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) (z := ((2 : ℝ) / 3)))
            have hpow :
                (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3)) *
                    (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((1 : ℝ) / 3))
                  =
                ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
              -- combine the exponents `2/3 + 1/3 = 1`.
              have hy : 0 ≤ ((2 : ℝ) / 3) := by positivity
              have hz : 0 ≤ ((1 : ℝ) / 3) := by positivity
              have hsum : ((2 : ℝ) / 3) + (3 : ℝ)⁻¹ = (1 : ℝ) := by norm_num
              calc
                (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3)) *
                    (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((1 : ℝ) / 3))
                    =
                  ((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^
                    (((2 : ℝ) / 3) + ((1 : ℝ) / 3)) := by
                      simpa [Real.rpow_add_of_nonneg hD_nonneg hy hz] using
                        (Real.rpow_add_of_nonneg hD_nonneg hy hz).symm
                _ = ((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ (1 : ℝ) := by
                      simp [one_div, hsum]
                _ = ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
                      simp [Real.rpow_one]
            have hmul_inv :
                (C * ((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3)) ^ ((2 : ℝ) / 3)
                  =
                (C ^ ((2 : ℝ) / 3)) * (((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3) ^ ((2 : ℝ) / 3)) := by
              simpa [one_div] using hmul
            have hpow_inv :
                (((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3) ^ ((2 : ℝ) / 3)) *
                    (((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3) ^ ((1 : ℝ) / 3))
                  =
                ((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3) := by
              simpa [one_div] using hpow
            calc
              (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((2 : ℝ) / 3) *
                  (((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((1 : ℝ) / 3)
                  =
                ((C ^ ((2 : ℝ) / 3)) *
                      (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3))) *
                    (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((1 : ℝ) / 3)) := by
                    rw [hmul]
              _ =
                (C ^ ((2 : ℝ) / 3)) *
                  ((((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3)) *
                    (((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((1 : ℝ) / 3))) := by
                    simp [mul_assoc]
              _ = (C ^ ((2 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
                    rw [hpow]

  simpa using hmain

/-- If the third absolute moment of the split polynomial `polySplitB poly1 k` at stage `s` is at
most `C`, then `∫ |polySplitB| · coordF ≤ C^(1/3) (1/√(p0(1-p0)) + 3)`, by Hölder. -/
lemma integral_B1_mul_coordF_le_rpow
    (hp0 : 0 < p0) (hp1 : p0 < 1)
    (poly1 : MultilinearPoly n)
    (hk : k ∉ s)
    {C : ℝ}
    (hC :
      (∫ ω : CubeGaussian.Ω n,
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
          ∂(CubeGaussian.μΩ (n := n) p0)) ≤ C) :
    let B1 : CubeGaussian.Ω n → ℝ :=
      fun ω =>
        |Lindeberg.polySplitB poly1 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)|
    let coordF : CubeGaussian.Ω n → ℝ :=
      fun ω =>
        (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
          |LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
            (3 : ℕ))
    (∫ ω : CubeGaussian.Ω n, (B1 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
      ≤
    (C ^ ((1 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
  intro B1 coordF
  classical
  let B3 : CubeGaussian.Ω n → ℝ :=
    fun ω =>
      |Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)
  let μ : Measure (CubeGaussian.Ω n) := CubeGaussian.μΩ (n := n) p0

  have hB3coord :
      (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ)
        ≤ C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    simpa [μ, B3, coordF, mul_assoc, mul_left_comm, mul_comm] using
      (CubeGaussian.integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_of_polySplitB_bound
        (n := n) (p0 := p0) (s := s) (k := k) (hp0 := hp0) (hp1 := hp1)
        (poly := poly1) (hk := hk) (C := C) hC)

  have hcoord :
      (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ)
        ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    simpa [μ, coordF] using
      (integral_replaceOn_coord_add_le_standard
        (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1 hk)

  have hcoord_nonneg : 0 ≤ (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    simp [coordF, add_nonneg, abs_nonneg]

  have hC_nonneg : 0 ≤ C := by
    have hB3_nonneg : 0 ≤ (∫ ω : CubeGaussian.Ω n, B3 ω ∂μ) := by
      refine MeasureTheory.integral_nonneg ?_
      intro ω
      dsimp [B3]
      exact pow_nonneg (abs_nonneg _) _
    exact le_trans hB3_nonneg hC

  have hB3coord_int :
      Integrable (fun ω : CubeGaussian.Ω n => (B3 ω) * coordF ω) μ := by
    simpa [μ, B3, coordF, pow_three] using
      (CubeGaussian.integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn
        (n := n) (p0 := p0) hp0 hp1 (poly := poly1) (k := k) (s := s))

  have hcoord_int : Integrable coordF μ := by
    simpa [μ, coordF] using
      (TwoVarInvariance.RhsBound.CubeGaussian.coordFactor_integrable
        (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1)

  have hholder :=
    integral_rpow_two_thirds_mul_rpow_one_third_le μ
      coordF (fun ω => (B3 ω) * coordF ω)
      (fun ω => by simp [coordF, add_nonneg, abs_nonneg])
      (fun ω => mul_nonneg (by dsimp [B3]; positivity)
        (by simp [coordF, add_nonneg, abs_nonneg]))
      hcoord_int hB3coord_int

  have hEq_fg :
      (fun ω : CubeGaussian.Ω n =>
        (coordF ω) ^ ((2 : ℝ) / 3) * ((B3 ω) * coordF ω) ^ ((1 : ℝ) / 3)) =
        (fun ω : CubeGaussian.Ω n => (B1 ω) * coordF ω) := by
    funext ω
    have hB3_nonneg : 0 ≤ B3 ω := by
      dsimp [B3]
      positivity
    have hcoord_nonneg' : 0 ≤ coordF ω := by
      simp [coordF, add_nonneg, abs_nonneg]
    have hcoord_pow :
        (coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3) = coordF ω := by
      have hmul := Real.rpow_add_of_nonneg hcoord_nonneg'
        (by positivity : 0 ≤ ((2 : ℝ) / 3)) (by positivity : 0 ≤ ((1 : ℝ) / 3))
      calc
        (coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3) =
            (coordF ω) ^ (((2 : ℝ) / 3) + ((1 : ℝ) / 3)) := hmul.symm
        _ = (coordF ω) ^ (1 : ℝ) := by norm_num
        _ = coordF ω := by simp [Real.rpow_one]
    have hB3_pow : (B3 ω) ^ ((1 : ℝ) / 3) = B1 ω := by
      dsimp [B3, B1]
      exact cube_rpow_one_third_eq_self (abs_nonneg _)
    calc
      (coordF ω) ^ ((2 : ℝ) / 3) * ((B3 ω) * coordF ω) ^ ((1 : ℝ) / 3) =
          (coordF ω) ^ ((2 : ℝ) / 3) *
            ((B3 ω) ^ ((1 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3)) := by
        rw [Real.mul_rpow hB3_nonneg hcoord_nonneg']
      _ = (B3 ω) ^ ((1 : ℝ) / 3) *
            ((coordF ω) ^ ((2 : ℝ) / 3) * (coordF ω) ^ ((1 : ℝ) / 3)) := by
        ring
      _ = (B3 ω) ^ ((1 : ℝ) / 3) * coordF ω := by rw [hcoord_pow]
      _ = (B1 ω) * coordF ω := by rw [hB3_pow]

  have hInt_fg :
      (∫ ω : CubeGaussian.Ω n,
        (coordF ω) ^ ((2 : ℝ) / 3) * ((B3 ω) * coordF ω) ^ ((1 : ℝ) / 3) ∂μ) =
        ∫ ω : CubeGaussian.Ω n, (B1 ω) * coordF ω ∂μ := by
    exact congrArg (fun h : CubeGaussian.Ω n → ℝ => ∫ ω, h ω ∂μ) hEq_fg

  have hfg :
      (∫ ω : CubeGaussian.Ω n, (B1 ω) * (coordF ω) ∂μ) ≤
        (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) ^ ((2 : ℝ) / 3) *
          (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ) ^ ((1 : ℝ) / 3) := by
    rw [← hInt_fg]
    exact hholder

  -- Insert the bounds and simplify the `rpow` factors.
  have hD_nonneg : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) : ℝ) + 3 := by
    have : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) : ℝ) := by positivity
    exact add_nonneg this (by positivity)
  calc
    (∫ ω : CubeGaussian.Ω n, (B1 ω) * (coordF ω) ∂μ)
        ≤
      (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) ^ ((2 : ℝ) / 3) *
        (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ) ^ ((1 : ℝ) / 3) := hfg
    _ ≤
      ((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3) *
        (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((1 : ℝ) / 3) := by
      have hB3coord_nonneg :
          0 ≤ ∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ :=
        MeasureTheory.integral_nonneg (fun ω => mul_nonneg (by positivity [B3]) (by positivity [coordF]))
      have h1 :
          (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) ^ ((2 : ℝ) / 3)
            ≤ ((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hcoord_nonneg hcoord (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
      have h2 :
          (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ) ^ ((1 : ℝ) / 3)
            ≤ (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hB3coord_nonneg hB3coord (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      have hb_nonneg : 0 ≤ ((1 / Real.sqrt (p0 * (1 - p0))) + 3) ^ ((2 : ℝ) / 3) := by
        exact Real.rpow_nonneg hD_nonneg ((2 : ℝ) / 3)
      have hc_nonneg :
          0 ≤ (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ) ^ ((1 : ℝ) / 3) := by
        exact Real.rpow_nonneg hB3coord_nonneg ((1 : ℝ) / 3)
      exact mul_le_mul h1 h2 hc_nonneg hb_nonneg
    _ =
      (C ^ ((1 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
      set D : ℝ := (1 / Real.sqrt (p0 * (1 - p0))) + 3 with hD
      have hD_nonneg' : 0 ≤ D := by simpa [hD] using hD_nonneg
      have hmul : (C * D) ^ ((1 : ℝ) / 3) = (C ^ ((1 : ℝ) / 3)) * (D ^ ((1 : ℝ) / 3)) := by
        simpa using (Real.mul_rpow hC_nonneg hD_nonneg' (x := C) (y := D) (z := ((1 : ℝ) / 3)))
      have hpow : (D ^ ((2 : ℝ) / 3)) * (D ^ ((1 : ℝ) / 3)) = D := by
        have hy : 0 ≤ ((2 : ℝ) / 3) := by positivity
        have hz : 0 ≤ ((1 : ℝ) / 3) := by positivity
        have hmul' :
            D ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) = D ^ (((2 : ℝ) / 3) + ((1 : ℝ) / 3)) := by
          simpa [Real.rpow_add_of_nonneg hD_nonneg' hy hz] using
            (Real.rpow_add_of_nonneg hD_nonneg' hy hz).symm
        have hsum : ((2 : ℝ) / 3) + (3 : ℝ)⁻¹ = (1 : ℝ) := by norm_num
        calc
          D ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) = D ^ (((2 : ℝ) / 3) + ((1 : ℝ) / 3)) := hmul'
          _ = D ^ (1 : ℝ) := by simp [one_div, hsum]
          _ = D := by simp [Real.rpow_one]
      rw [hmul]
      have hac :
          D ^ ((2 : ℝ) / 3) * ((C ^ ((1 : ℝ) / 3)) * (D ^ ((1 : ℝ) / 3))) =
            (C ^ ((1 : ℝ) / 3)) * (D ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) := by
        ac_rfl
      have hpow' : (C ^ ((1 : ℝ) / 3)) * (D ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) = (C ^ ((1 : ℝ) / 3)) * D :=
        congrArg (fun t => (C ^ ((1 : ℝ) / 3)) * t) hpow
      calc
        D ^ ((2 : ℝ) / 3) * ((C ^ ((1 : ℝ) / 3)) * (D ^ ((1 : ℝ) / 3)))
            = (C ^ ((1 : ℝ) / 3)) * (D ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) := hac
        _ = (C ^ ((1 : ℝ) / 3)) * D := hpow'

set_option maxHeartbeats 150000 in
/-- Hölder-based bound on one stage term of the two-variable Lindeberg replacement: if the
third absolute moment of `polySplitB poly1 k` at stage `s` is at most `C` and `k ∉ s`, the
integral of the four-term Taylor remainder envelope is at most
`(Mψ Aχ0 C + 3 Aψ2 Aχ1 n^{-1/2} C^{2/3} + 3 Aψ1 Aχ2 n^{-1} C^{1/3} + Aψ0 Mχ n^{-3/2})
· (1/√(p0(1-p0)) + 3)`. -/
lemma stage_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound_holder
    (hp0 : 0 < p0) (hp1 : p0 < 1)
    (poly1 : MultilinearPoly n)
    (hk : k ∉ s)
    (Aψ0 Aψ1 Aψ2 Mψ Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    {C : ℝ}
    (hAψ0 : 0 ≤ Aψ0) (hAψ1 : 0 ≤ Aψ1) (hAψ2 : 0 ≤ Aψ2) (hMψ : 0 ≤ Mψ)
    (hAχ0 : 0 ≤ Aχ0) (hAχ1 : 0 ≤ Aχ1) (hAχ2 : 0 ≤ Aχ2) (hMχ : 0 ≤ Mχ)
    (hC :
      (∫ ω : CubeGaussian.Ω n,
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
          ∂(CubeGaussian.μΩ (n := n) p0)) ≤ C) :
    (∫ ω : CubeGaussian.Ω n,
        ((Mψ * Aχ0) *
              (|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^
                (3 : ℕ)) +
            (3 * Aψ2 * Aχ1) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^
                    (2 : ℕ)) *
              |(1 / Real.sqrt (n : ℝ))| +
          (3 * Aψ1 * Aχ2) *
              |Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| *
            (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
        (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
          ((|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ)) +
            (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
              (3 : ℕ))) ∂(CubeGaussian.μΩ (n := n) p0))
      ≤
      ((Mψ * Aχ0) * C +
          (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C ^ ((2 : ℝ) / 3)) +
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C ^ ((1 : ℝ) / 3)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
      ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
  -- Abbreviations matching those of `TwoVarInvariance.RhsBound`.
  set B3 : CubeGaussian.Ω n → ℝ :=
    fun ω =>
      |Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)
  set B2 : CubeGaussian.Ω n → ℝ :=
    fun ω =>
      |Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (2 : ℕ)
  set B1 : CubeGaussian.Ω n → ℝ :=
    fun ω =>
      |Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)|
  set coordF : CubeGaussian.Ω n → ℝ :=
    fun ω =>
      (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
        |LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
          (3 : ℕ))

  let μ : Measure (CubeGaussian.Ω n) := CubeGaussian.μΩ (n := n) p0

  have hB3coord :
      (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂μ)
        ≤ C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    simpa [B3, coordF, mul_assoc, mul_left_comm, mul_comm] using
      (CubeGaussian.integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_of_polySplitB_bound
        (n := n) (p0 := p0) (s := s) (k := k) (hp0 := hp0) (hp1 := hp1)
        (poly := poly1) (hk := hk) (C := C) hC)

  have hcoord :
      (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ)
        ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    simpa [μ, coordF] using
      (integral_replaceOn_coord_add_le_standard
        (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1 hk)

  have hB2coord :
      (∫ ω : CubeGaussian.Ω n, (B2 ω) * (coordF ω) ∂μ)
        ≤ (C ^ ((2 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    simpa [B3, B2, coordF] using
      (integral_B2_mul_coordF_le_rpow (n := n) (p0 := p0) (s := s) (k := k)
        hp0 hp1 poly1 hk (C := C) hC)

  -- A similar Hölder bound for `B1`, with exponents `1/3` and `2/3`.
  have hB1coord :
      (∫ ω : CubeGaussian.Ω n, (B1 ω) * (coordF ω) ∂μ)
        ≤ (C ^ ((1 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    simpa [B3, B1, coordF] using
      (integral_B1_mul_coordF_le_rpow (n := n) (p0 := p0) (s := s) (k := k)
        (hp0 := hp0) (hp1 := hp1) (poly1 := poly1) (hk := hk) (C := C) hC)

  have hcoord_only :
      (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ)
        ≤ ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := hcoord

  -- Assemble the four terms by linearity of the integral.
  have hIntB3coord :
      Integrable (fun ω : CubeGaussian.Ω n => (B3 ω) * coordF ω) μ := by
    simpa [B3, coordF, pow_three] using
      (CubeGaussian.integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn
        (n := n) (p0 := p0) hp0 hp1 (poly := poly1) (k := k) (s := s))

  have hIntCoord : Integrable coordF μ := by
    simpa [coordF] using
      (TwoVarInvariance.RhsBound.CubeGaussian.coordFactor_integrable (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1)

  -- Integrability of `B2*coordF` and `B1*coordF`, as in `TwoVarInvariance.RhsBound`.
  have hB2_le : ∀ ω, B2 ω ≤ B3 ω + 1 := by
    intro ω
    simpa [B2, B3, pow_succ, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (TwoVarInvariance.RhsBound.CubeGaussian.abs_sq_le_abs_pow_three_add_one
        (x := (Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω))))
  have hB1_le : ∀ ω, B1 ω ≤ B3 ω + 1 := by
    intro ω
    simpa [B1, B3] using
      (TwoVarInvariance.RhsBound.CubeGaussian.abs_le_abs_pow_three_add_one
        (x := (Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω))))

  have hInt_upper : Integrable (fun ω : CubeGaussian.Ω n => (B3 ω + 1) * coordF ω) μ := by
    simpa [Pi.add_def, mul_add, add_mul, one_mul, add_assoc] using (hIntB3coord.add hIntCoord)

  have hIntB2coord :
      Integrable (fun ω : CubeGaussian.Ω n => (B2 ω) * coordF ω) μ := by
    -- Dominate by `(B3+1) * coordF`.
    refine hInt_upper.mono' ?_ ?_
    ·
      have hmeas_poly :
          Measurable (fun ω : CubeGaussian.Ω n =>
            Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)) := by
        simpa using
          (Invariance.FKMW.CubeGaussian.measurable_polySplitB_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s))
      have hmeasB2 : Measurable B2 := by
        simpa [B2] using (hmeas_poly.abs.pow_const (2 : ℕ))
      have hmeasCoordF : Measurable coordF := by
        have hmeasX :
            Measurable (fun ω : CubeGaussian.Ω n =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω) := by
          simpa using (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k))
        have hmeasY :
            Measurable (fun ω : CubeGaussian.Ω n =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω) := by
          simpa using (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := insert k s) (i := k))
        simpa [Pi.add_def, coordF] using
          ((hmeasX.abs.pow_const (3 : ℕ)).add (hmeasY.abs.pow_const (3 : ℕ)))
      exact (hmeasB2.mul hmeasCoordF).aestronglyMeasurable
    ·
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hcoord_nonneg' : 0 ≤ coordF ω := by
        simp [coordF, add_nonneg, abs_nonneg]
      have hB2_nonneg : 0 ≤ B2 ω := by
        dsimp [B2]
        exact pow_nonneg (abs_nonneg _) _
      have hB3_nonneg : 0 ≤ B3 ω := by
        dsimp [B3]
        exact pow_nonneg (abs_nonneg _) _
      have hB2_le' : B2 ω ≤ B3 ω + 1 := hB2_le ω
      have : |B2 ω * coordF ω| ≤ (B3 ω + 1) * coordF ω := by
        have : B2 ω * coordF ω ≤ (B3 ω + 1) * coordF ω :=
          mul_le_mul_of_nonneg_right hB2_le' hcoord_nonneg'
        simpa [abs_of_nonneg (mul_nonneg hB2_nonneg hcoord_nonneg')] using this
      simpa [Real.norm_eq_abs] using this

  have hIntB1coord :
      Integrable (fun ω : CubeGaussian.Ω n => (B1 ω) * coordF ω) μ := by
    refine hInt_upper.mono' ?_ ?_
    ·
      have hmeas_poly :
          Measurable (fun ω : CubeGaussian.Ω n =>
            Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)) := by
        simpa using
          (Invariance.FKMW.CubeGaussian.measurable_polySplitB_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s))
      have hmeasB1 : Measurable B1 := by
        simpa [B1] using hmeas_poly.abs
      have hmeasCoordF : Measurable coordF := by
        have hmeasX :
            Measurable (fun ω : CubeGaussian.Ω n =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω) := by
          simpa using (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k))
        have hmeasY :
            Measurable (fun ω : CubeGaussian.Ω n =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω) := by
          simpa using (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := insert k s) (i := k))
        simpa [Pi.add_def, coordF] using
          ((hmeasX.abs.pow_const (3 : ℕ)).add (hmeasY.abs.pow_const (3 : ℕ)))
      exact (hmeasB1.mul hmeasCoordF).aestronglyMeasurable
    ·
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hcoord_nonneg' : 0 ≤ coordF ω := by
        simp [coordF, add_nonneg, abs_nonneg]
      have hB1_nonneg : 0 ≤ B1 ω := by
        dsimp [B1]
        exact abs_nonneg _
      have hB3_nonneg : 0 ≤ B3 ω := by
        dsimp [B3]
        exact pow_nonneg (abs_nonneg _) _
      have hB1_le' : B1 ω ≤ B3 ω + 1 := hB1_le ω
      have : |B1 ω * coordF ω| ≤ (B3 ω + 1) * coordF ω := by
        have : B1 ω * coordF ω ≤ (B3 ω + 1) * coordF ω :=
          mul_le_mul_of_nonneg_right hB1_le' hcoord_nonneg'
        simpa [abs_of_nonneg (mul_nonneg hB1_nonneg hcoord_nonneg')] using this
      simpa [Real.norm_eq_abs] using this

  have hsplit :
      (∫ ω : CubeGaussian.Ω n,
          ((Mψ * Aχ0) * (B3 ω) +
                (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
              (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
              coordF ω ∂μ)
        =
      (Mψ * Aχ0) * (∫ ω : CubeGaussian.Ω n, (B3 ω) * coordF ω ∂μ) +
          (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
              (∫ ω : CubeGaussian.Ω n, (B2 ω) * coordF ω ∂μ) +
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
            (∫ ω : CubeGaussian.Ω n, (B1 ω) * coordF ω ∂μ) +
      (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ) := by
    classical
    -- Split the integral of the sum into the four terms.
    let f3 : CubeGaussian.Ω n → ℝ := fun ω => (B3 ω) * coordF ω
    let f2 : CubeGaussian.Ω n → ℝ := fun ω => (B2 ω) * coordF ω
    let f1 : CubeGaussian.Ω n → ℝ := fun ω => (B1 ω) * coordF ω
    let f0 : CubeGaussian.Ω n → ℝ := fun ω => coordF ω
    let c3 : ℝ := (Mψ * Aχ0)
    let c2 : ℝ := (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))|
    let c1 : ℝ := (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ))
    let c0 : ℝ := (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))

    have hIntf3 : Integrable f3 μ := by simpa [f3] using hIntB3coord
    have hIntf2 : Integrable f2 μ := by simpa [f2] using hIntB2coord
    have hIntf1 : Integrable f1 μ := by simpa [f1] using hIntB1coord
    have hIntf0 : Integrable f0 μ := by simpa [f0] using hIntCoord

    have hIntt3 : Integrable (fun ω => c3 * f3 ω) μ := hIntf3.const_mul c3
    have hIntt2 : Integrable (fun ω => c2 * f2 ω) μ := hIntf2.const_mul c2
    have hIntt1 : Integrable (fun ω => c1 * f1 ω) μ := hIntf1.const_mul c1
    have hIntt0 : Integrable (fun ω => c0 * f0 ω) μ := hIntf0.const_mul c0

    have hcongr :
        (fun ω : CubeGaussian.Ω n =>
            ((Mψ * Aχ0) * (B3 ω) +
                  (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
                (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * coordF ω) =
          (fun ω : CubeGaussian.Ω n =>
            c3 * f3 ω + (c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω))) := by
      funext ω
      dsimp [c3, c2, c1, c0, f3, f2, f1, f0]
      ring

    have hsplitA :
        (∫ ω : CubeGaussian.Ω n, (c3 * f3 ω + (c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω))) ∂μ) =
          (∫ ω : CubeGaussian.Ω n, c3 * f3 ω ∂μ) +
            (∫ ω : CubeGaussian.Ω n, (c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω)) ∂μ) := by
      simpa using (MeasureTheory.integral_add hIntt3 (hIntt2.add (hIntt1.add hIntt0)))

    have hsplitB :
        (∫ ω : CubeGaussian.Ω n, (c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω)) ∂μ) =
          (∫ ω : CubeGaussian.Ω n, c2 * f2 ω ∂μ) +
            (∫ ω : CubeGaussian.Ω n, (c1 * f1 ω + c0 * f0 ω) ∂μ) := by
      simpa using (MeasureTheory.integral_add hIntt2 (hIntt1.add hIntt0))

    have hsplitC :
        (∫ ω : CubeGaussian.Ω n, (c1 * f1 ω + c0 * f0 ω) ∂μ) =
          (∫ ω : CubeGaussian.Ω n, c1 * f1 ω ∂μ) +
            (∫ ω : CubeGaussian.Ω n, c0 * f0 ω ∂μ) := by
      simpa using (MeasureTheory.integral_add hIntt1 hIntt0)

    have h0 :
        (∫ ω : CubeGaussian.Ω n,
            ((Mψ * Aχ0) * (B3 ω) +
                  (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
                (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * coordF ω ∂μ)
          =
        c3 * (∫ ω : CubeGaussian.Ω n, f3 ω ∂μ) +
          (c2 * (∫ ω : CubeGaussian.Ω n, f2 ω ∂μ) +
            (c1 * (∫ ω : CubeGaussian.Ω n, f1 ω ∂μ) + c0 * (∫ ω : CubeGaussian.Ω n, f0 ω ∂μ))) := by
      have hcongrInt :
          (∫ ω : CubeGaussian.Ω n,
              ((Mψ * Aχ0) * (B3 ω) +
                    (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
                  (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
                (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * coordF ω ∂μ)
            =
          (∫ ω : CubeGaussian.Ω n, (c3 * f3 ω + (c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω))) ∂μ) := by
        simpa using congrArg (fun g => (∫ ω : CubeGaussian.Ω n, g ω ∂μ)) hcongr
      rw [hcongrInt]
      rw [hsplitA, hsplitB, hsplitC]
      rw [MeasureTheory.integral_const_mul (μ := μ) c3 f3]
      rw [MeasureTheory.integral_const_mul (μ := μ) c2 f2]
      rw [MeasureTheory.integral_const_mul (μ := μ) c1 f1]
      rw [MeasureTheory.integral_const_mul (μ := μ) c0 f0]

    simpa [c3, c2, c1, c0, f3, f2, f1, f0, add_assoc, mul_assoc, mul_left_comm, mul_comm] using h0

  -- Bound each of the four terms.
  have hbound :
      (∫ ω : CubeGaussian.Ω n,
          ((Mψ * Aχ0) * (B3 ω) +
                (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
              (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
              coordF ω ∂μ)
        ≤
    ((Mψ * Aχ0) * C +
          (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C ^ ((2 : ℝ) / 3)) +
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C ^ ((1 : ℝ) / 3)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
        ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    rw [hsplit]
    have h1 :
        (Mψ * Aχ0) * (∫ ω : CubeGaussian.Ω n, B3 ω * coordF ω ∂μ) ≤
          (Mψ * Aχ0) * (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ Mψ * Aχ0 := mul_nonneg hMψ hAχ0
      exact mul_le_mul_of_nonneg_left hB3coord h0
    have h2 :
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
            (∫ ω : CubeGaussian.Ω n, B2 ω * coordF ω ∂μ)
          ≤
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
            ((C ^ ((2 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| := by positivity
      exact mul_le_mul_of_nonneg_left hB2coord h0
    have h3 :
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
            (∫ ω : CubeGaussian.Ω n, B1 ω * coordF ω ∂μ)
          ≤
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
            ((C ^ ((1 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by positivity
      exact mul_le_mul_of_nonneg_left hB1coord h0
    have h4 :
        (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ)
          ≤
        (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            (((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := by positivity
      exact mul_le_mul_of_nonneg_left hcoord h0

    let boundSum : ℝ :=
      (Mψ * Aχ0) * (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
            ((C ^ ((2 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
              ((C ^ ((1 : ℝ) / 3)) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
              ((1 / Real.sqrt (p0 * (1 - p0))) + 3)

    have hsum_le :
        (Mψ * Aχ0) * (∫ ω : CubeGaussian.Ω n, B3 ω * coordF ω ∂μ) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  (∫ ω : CubeGaussian.Ω n, B2 ω * coordF ω ∂μ) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                (∫ ω : CubeGaussian.Ω n, B1 ω * coordF ω ∂μ) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
              (∫ ω : CubeGaussian.Ω n, coordF ω ∂μ)
          ≤ boundSum := by
      dsimp [boundSum]
      have h12 := add_le_add h1 h2
      have h34 := add_le_add h3 h4
      simpa [add_assoc] using add_le_add h12 h34

    have hR :
        boundSum =
          ((Mψ * Aχ0) * C +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
      dsimp [boundSum]
      ring_nf

    exact le_trans hsum_le (le_of_eq hR)
  simpa [B3, B2, B1, coordF, mul_assoc, mul_left_comm, mul_comm, add_assoc] using hbound

/-! ### The `stepSup` form of the Hölder-based stage bound -/

set_option maxHeartbeats 150000 in
/-- The bound of `stage_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound_holder`
for the supremum `stepSup` over all stages `s` of coordinate `k`, given third-moment bounds
`C k` at every stage with `k ∉ s`. -/
lemma stepSup_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound_holder
    (hp0 : 0 < p0) (hp1 : p0 < 1)
    (poly1 : MultilinearPoly n)
    (Aψ0 Aψ1 Aψ2 Mψ Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (C : Fin n → ℝ)
    (hC :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        (∫ ω : CubeGaussian.Ω n,
            (|Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
            ∂(CubeGaussian.μΩ (n := n) p0))
          ≤ C k)
    (hC_nonneg : ∀ k : Fin n, 0 ≤ C k)
    (hAψ0 : 0 ≤ Aψ0) (hAψ1 : 0 ≤ Aψ1) (hAψ2 : 0 ≤ Aψ2) (hMψ : 0 ≤ Mψ)
    (hAχ0 : 0 ≤ Aχ0) (hAχ1 : 0 ≤ Aχ1) (hAχ2 : 0 ≤ Aχ2) (hMχ : 0 ≤ Mχ) :
    LindebergTelescope.stepSup (n := n)
        (fun s k =>
          (1 / 6 : ℝ) *
            ∫ ω : CubeGaussian.Ω n,
              ((Mψ * Aχ0) *
                    (|Lindeberg.polySplitB poly1 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^
                        (3 : ℕ)) +
                  (3 * Aψ2 * Aχ1) *
                      (|Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^
                          (2 : ℕ)) *
                    |(1 / Real.sqrt (n : ℝ))| +
                (3 * Aψ1 * Aχ2) *
                    |Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| *
                  (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
                ((|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
                    (3 : ℕ)))
            ∂(CubeGaussian.μΩ (n := n) p0))
        k
      ≤
      (1 / 6 : ℝ) *
        (((Mψ * Aχ0) * (C k) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) ^ ((2 : ℝ) / 3)) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) ^ ((1 : ℝ) / 3)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
          ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
  classical
  unfold LindebergTelescope.stepSup
  refine (Finset.sup'_le_iff (s := _) (H := _) (f := _) (a := _)).2 ?_
  intro s hs
  by_cases hk : k ∈ s
  · -- Case `k ∈ s`: the stage term is `0`; show the right-hand side is nonnegative.
    have hR_nonneg :
        0 ≤
          ((Mψ * Aχ0) * C k +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
      have hK_nonneg : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) : ℝ) + 3 := by
        have : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) : ℝ) := by positivity
        exact add_nonneg this (by positivity)
      have hCk_nonneg : 0 ≤ C k := hC_nonneg k
      have hCk13_nonneg : 0 ≤ (C k) ^ ((1 : ℝ) / 3) := by
        simpa using Real.rpow_nonneg hCk_nonneg ((1 : ℝ) / 3)
      have hCk23_nonneg : 0 ≤ (C k) ^ ((2 : ℝ) / 3) := by
        simpa using Real.rpow_nonneg hCk_nonneg ((2 : ℝ) / 3)
      have hterm1 : 0 ≤ (Mψ * Aχ0) * C k := by
        have : 0 ≤ Mψ * Aχ0 := mul_nonneg hMψ hAχ0
        exact mul_nonneg this hCk_nonneg
      have hterm2 :
          0 ≤ (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k) ^ ((2 : ℝ) / 3) := by
        have : 0 ≤ (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| := by positivity
        exact mul_nonneg this hCk23_nonneg
      have hterm3 :
          0 ≤ (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k) ^ ((1 : ℝ) / 3) := by
        have : 0 ≤ (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by positivity
        exact mul_nonneg this hCk13_nonneg
      have hterm4 :
          0 ≤ (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := by positivity
      have hsum : 0 ≤
          (Mψ * Aχ0) * C k +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k) ^ ((2 : ℝ) / 3) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k) ^ ((1 : ℝ) / 3) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := by
        have h12 := add_nonneg hterm1 hterm2
        have h34 := add_nonneg hterm3 hterm4
        simpa [add_assoc] using add_nonneg h12 h34
      exact mul_nonneg hsum hK_nonneg
    have h16_nonneg : 0 ≤ (1 / 6 : ℝ) := by norm_num
    rw [ite_eq_left hk]
    exact mul_nonneg h16_nonneg hR_nonneg
  · -- Case `k ∉ s`: apply the Hölder per-stage bound.
    have hstage :=
      stage_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound_holder
        (n := n) (p0 := p0) (s := s) (k := k)
        hp0 hp1 poly1 hk
        (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
        (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
        (hAψ0 := hAψ0) (hAψ1 := hAψ1) (hAψ2 := hAψ2) (hMψ := hMψ)
        (hAχ0 := hAχ0) (hAχ1 := hAχ1) (hAχ2 := hAχ2) (hMχ := hMχ)
        (C := C k) (hC := hC s k hk)
    have h6_nonneg : 0 ≤ (6 : ℝ)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hstage h6_nonneg
    simpa [hk, mul_assoc, mul_left_comm, mul_comm, add_assoc] using this

end CubeGaussian

end RhsBound

end TwoVarInvariance

end

end

end Invariance.FKMW
