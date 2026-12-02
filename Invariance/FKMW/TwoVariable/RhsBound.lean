import Invariance.FKMW.TwoVariable.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.RhsBound
import Invariance.FKMW.CubeGaussian.IntegrabilityCore
open Finset

/-!
# The Lindeberg right-hand side for a linear-sum second polynomial

In the smooth two-variable invariance step, the second polynomial is the standardized linear sum
`L = (∑ i, x i)/√n`. This file bounds the Lindeberg error term of
`TwoVarInvariance.abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup_simplified`
for one swapped coordinate `k` and one hybrid set `s ∌ k`
(`stage_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound`), and then its maximum over
`s` (`stepSup_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound`). The bounds depend only
on a bound `C` for the third moment `∫ |polySplitB poly1 k|³` and on explicit constants in `p0` and
`n`; the lower moments `|t|²` and `|t|` are dominated by `|t|³ + 1`.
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

lemma abs_sq_le_abs_pow_three_add_one (x : ℝ) : |x| ^ (2 : ℕ) ≤ |x| ^ (3 : ℕ) + 1 := by
  -- Let `a = |x| ≥ 0`. If `a ≤ 1` then `a^2 ≤ 1`; else `a^2 ≤ a^3`.
  set a : ℝ := |x|
  have ha : 0 ≤ a := abs_nonneg x
  by_cases hle : a ≤ 1
  · -- `a^2 ≤ 1` when `0 ≤ a ≤ 1`.
    have hsq : a ^ (2 : ℕ) ≤ 1 := by
      have hmul : a * a ≤ (1 : ℝ) * 1 := by
        exact mul_le_mul hle hle ha (by positivity)
      simpa [pow_two] using hmul
    have hone : (1 : ℝ) ≤ a ^ (3 : ℕ) + 1 := by
      have : 0 ≤ a ^ (3 : ℕ) := pow_nonneg ha _
      exact le_add_of_nonneg_left this
    exact le_trans hsq hone
  · have hge : 1 ≤ a := le_of_not_ge hle
    have : a ^ (2 : ℕ) ≤ a ^ (3 : ℕ) := by
      have : a ^ (2 : ℕ) * 1 ≤ a ^ (2 : ℕ) * a := by
        exact mul_le_mul_of_nonneg_left hge (pow_nonneg ha _)
      simpa [pow_succ, mul_assoc] using this
    exact le_trans this (le_add_of_nonneg_right (by positivity))

lemma abs_le_abs_pow_three_add_one (x : ℝ) : |x| ≤ |x| ^ (3 : ℕ) + 1 := by
  set a : ℝ := |x|
  have ha : 0 ≤ a := abs_nonneg x
  by_cases hle : a ≤ 1
  · -- `a ≤ 1 ≤ a^3 + 1` since `a^3 ≥ 0`.
    have hone : (1 : ℝ) ≤ a ^ (3 : ℕ) + 1 := by
      have : 0 ≤ a ^ (3 : ℕ) := pow_nonneg ha _
      exact le_add_of_nonneg_left this
    exact le_trans hle hone
  · have hge : 1 ≤ a := le_of_not_ge hle
    -- `a ≤ a^3` when `a ≥ 1`.
    have h1 : a ≤ a ^ (2 : ℕ) := by
      have : a * 1 ≤ a * a := by
        exact mul_le_mul_of_nonneg_left hge ha
      simpa [pow_two] using this
    have h2 : a ^ (2 : ℕ) ≤ a ^ (3 : ℕ) := by
      have : a ^ (2 : ℕ) * 1 ≤ a ^ (2 : ℕ) * a := by
        exact mul_le_mul_of_nonneg_left hge (pow_nonneg ha _)
      simpa [pow_succ, mul_assoc] using this
    have : a ≤ a ^ (3 : ℕ) := le_trans h1 h2
    exact le_trans this (le_add_of_nonneg_right (by positivity))

lemma coordFactor_integrable (hp0 : 0 < p0) (hp1 : p0 < 1) :
    Integrable
      (fun ω : CubeGaussian.Ω n =>
        (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
          |LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
            (3 : ℕ)))
      (CubeGaussian.μΩ (n := n) p0) := by
  -- Both summands are coordinate moments.
  have h1 :=
    CubeGaussian.integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) (m := 3)
  have h2 :=
    CubeGaussian.integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1
      (s := insert k s) (k := k) (m := 3)
  simpa [Pi.add_def, pow_three] using (h1.add h2)

set_option maxHeartbeats 150000 in
/-- One Lindeberg step for the test `ψ(poly1) · χ(L)`: for a hybrid set `s` with `k ∉ s` and
`∫ |polySplitB poly1 k|³ ≤ C` on the hybrid `s`, the expected error term (polySplitB moments of
orders 3, 2, 1 weighted by `Mψ Aχ0`, `3 Aψ2 Aχ1 n^{-1/2}`, `3 Aψ1 Aχ2 n^{-1}`, plus `Aψ0 Mχ n^{-3/2}`,
times `|X_k|³ + |Y_k|³`) is at most
`(Mψ Aχ0 C + 3 Aψ2 Aχ1 n^{-1/2} (C+1) + 3 Aψ1 Aχ2 n^{-1} (C+1) + Aψ0 Mχ n^{-3/2})
(1/√(p0(1-p0)) + 3)`. All the derivative bounds are assumed nonnegative. -/
lemma stage_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound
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
          (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C + 1) +
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C + 1) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
      ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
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

  have hcoord_nonneg : 0 ≤ᵐ[CubeGaussian.μΩ (n := n) p0] coordF := by
    refine Filter.Eventually.of_forall ?_
    intro ω
    have : 0 ≤ coordF ω := by
      simp [coordF, add_nonneg, abs_nonneg]
    exact this

  -- Bound `∫ B3 * coordF` using the standard coordinate factor bound.
  have hB3coord :
      (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
        ≤ C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    simpa [B3, coordF, mul_assoc, mul_left_comm, mul_comm] using
      (CubeGaussian.integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_of_polySplitB_bound
        (n := n) (p0 := p0) (s := s) (k := k) (hp0 := hp0) (hp1 := hp1)
        (poly := poly1) (hk := hk) (C := C) hC)

  -- Bound `∫ coordF` similarly (no `polySplitB` factor).
  have hcoord :
      (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
        ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    have h0 :=
      CubeGaussian.integral_abs_pow_three_replaceOn_coord_add_le (n := n) (p0 := p0) hp0 hp1 s k hk
    have hstd :
        (∫ b : Bool, |CubeGaussian.stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
          ≤ 1 / Real.sqrt (p0 * (1 - p0)) :=
      CubeGaussian.integral_abs_pow_three_stdBool_le_inv_sqrt (p0 := p0) hp0 hp1
    have hadd :
        (∫ b : Bool, |CubeGaussian.stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3
        ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
      simpa [add_comm] using add_le_add_right hstd 3
    have : (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
        ≤ (∫ b : Bool, |CubeGaussian.stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) + 3 := by
      simpa [coordF] using h0
    exact this.trans (by simpa using hadd)

  -- Pointwise domination bounds for `B2` and `B1` by `B3 + 1`.
  have hB2_le : ∀ ω, B2 ω ≤ B3 ω + 1 := by
    intro ω
    simpa [B2, B3, pow_succ, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (abs_sq_le_abs_pow_three_add_one
        (x := (Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω))))
  have hB1_le : ∀ ω, B1 ω ≤ B3 ω + 1 := by
    intro ω
    simpa [B1, B3] using
      (abs_le_abs_pow_three_add_one
        (x := (Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω))))

  have hIntB3coord :
      Integrable (fun ω : CubeGaussian.Ω n => (B3 ω) * coordF ω) (CubeGaussian.μΩ (n := n) p0) := by
    simpa [B3, coordF, pow_three] using
      (CubeGaussian.integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn
        (n := n) (p0 := p0) hp0 hp1 (poly := poly1) (k := k) (s := s))
  have hIntCoord : Integrable coordF (CubeGaussian.μΩ (n := n) p0) := by
    simpa [coordF] using
      (coordFactor_integrable (n := n) (p0 := p0) (s := s) (k := k) hp0 hp1)
  have hIntUpper :
      Integrable (fun ω : CubeGaussian.Ω n => (B3 ω + 1) * coordF ω)
        (CubeGaussian.μΩ (n := n) p0) := by
    simpa [Pi.add_def, mul_add, add_mul, one_mul, add_assoc] using
      (hIntB3coord.add hIntCoord)
  have hsplit_upper :
      (∫ ω : CubeGaussian.Ω n, (B3 ω + 1) * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) =
        (∫ ω : CubeGaussian.Ω n, (B3 ω) * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
          (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) := by
    simp [add_mul, one_mul, MeasureTheory.integral_add hIntB3coord hIntCoord]
  have hupper_le :
      (∫ ω : CubeGaussian.Ω n, (B3 ω + 1) * coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
        ≤ (C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    rw [hsplit_upper]
    have hsum_le :
        (∫ ω : CubeGaussian.Ω n, (B3 ω) * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
            (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
          ≤ C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) +
              1 * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
      exact add_le_add hB3coord (by simpa [one_mul] using hcoord)
    simpa [mul_add, add_mul, one_mul, add_assoc, add_left_comm, add_comm, mul_assoc] using hsum_le

  -- Bound `∫ B2 * coordF` by `∫ (B3*coordF) + ∫ coordF`.
  have hB2coord :
      (∫ ω : CubeGaussian.Ω n, (B2 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
        ≤ (C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    -- Use `B2 ≤ B3 + 1` pointwise and monotonicity of the integral under `coordF ≥ 0`.
    have h_le_ae :
        (fun ω => (B2 ω) * (coordF ω)) ≤ᵐ[CubeGaussian.μΩ (n := n) p0]
          fun ω => (B3 ω + 1) * (coordF ω) := by
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hmul := mul_le_mul_of_nonneg_right (hB2_le ω) (by
        have : 0 ≤ coordF ω := by simp [coordF, add_nonneg, abs_nonneg]
        exact this)
      simpa [mul_add, add_mul, mul_assoc] using hmul
    have hf_nonneg : 0 ≤ᵐ[CubeGaussian.μΩ (n := n) p0] fun ω => (B2 ω) * (coordF ω) := by
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hB2_nonneg : 0 ≤ (B2 ω) := by
        dsimp [B2]
        exact pow_nonneg (abs_nonneg _) _
      have hcoord_nonneg' : 0 ≤ coordF ω := by
        simp [coordF, add_nonneg, abs_nonneg]
      exact mul_nonneg hB2_nonneg hcoord_nonneg'
    have hmono :=
      MeasureTheory.integral_mono_of_nonneg (hf := hf_nonneg) (hgi := hIntUpper) h_le_ae
    exact le_trans hmono hupper_le

  -- Bound `∫ B1 * coordF` similarly.
  have hB1coord :
      (∫ ω : CubeGaussian.Ω n, (B1 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
        ≤ (C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    have h_le_ae :
        (fun ω => (B1 ω) * (coordF ω)) ≤ᵐ[CubeGaussian.μΩ (n := n) p0]
          fun ω => (B3 ω + 1) * (coordF ω) := by
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hmul := mul_le_mul_of_nonneg_right (hB1_le ω) (by
        have : 0 ≤ coordF ω := by simp [coordF, add_nonneg, abs_nonneg]
        exact this)
      simpa [mul_add, add_mul, mul_assoc] using hmul
    have hf_nonneg : 0 ≤ᵐ[CubeGaussian.μΩ (n := n) p0] fun ω => (B1 ω) * (coordF ω) := by
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hB1_nonneg : 0 ≤ (B1 ω) := by
        dsimp [B1]
        exact abs_nonneg _
      have hcoord_nonneg' : 0 ≤ coordF ω := by
        simp [coordF, add_nonneg, abs_nonneg]
      exact mul_nonneg hB1_nonneg hcoord_nonneg'
    have hmono :=
      MeasureTheory.integral_mono_of_nonneg (hf := hf_nonneg) (hgi := hIntUpper) h_le_ae
    exact le_trans hmono hupper_le

  -- Assemble the four terms by linearity of the integral.
  have hIntB2coord :
      Integrable (fun ω : CubeGaussian.Ω n => (B2 ω) * coordF ω) (CubeGaussian.μΩ (n := n) p0) := by
    -- Dominate by `(B3+1) * coordF`.
    refine hIntUpper.mono' ?_ ?_
    ·
      -- Measurability comes from measurability of `polySplitB` on `replaceOn` and of the coordinate factors.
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
      -- `|B2*coordF| ≤ (B3+1)*coordF` since everything is nonnegative.
      have : |B2 ω * coordF ω| ≤ (B3 ω + 1) * coordF ω := by
        have : B2 ω * coordF ω ≤ (B3 ω + 1) * coordF ω :=
          mul_le_mul_of_nonneg_right hB2_le' hcoord_nonneg'
        simpa [abs_of_nonneg (mul_nonneg hB2_nonneg hcoord_nonneg')] using this
      simpa [Real.norm_eq_abs] using this

  have hIntB1coord :
      Integrable (fun ω : CubeGaussian.Ω n => (B1 ω) * coordF ω) (CubeGaussian.μΩ (n := n) p0) := by
    refine hIntUpper.mono' ?_ ?_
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

  -- Split the integral into the four terms (linearity).
  have hsplit_main :
      (∫ ω : CubeGaussian.Ω n,
          ((Mψ * Aχ0) * (B3 ω) +
              (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
            (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * (coordF ω)
        ∂(CubeGaussian.μΩ (n := n) p0))
        =
      (Mψ * Aχ0) * (∫ ω : CubeGaussian.Ω n, (B3 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
        +
      (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
        (∫ ω : CubeGaussian.Ω n, (B2 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
        +
      (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
        (∫ ω : CubeGaussian.Ω n, (B1 ω) * (coordF ω) ∂(CubeGaussian.μΩ (n := n) p0))
        +
      (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
        (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) := by
    classical
    let μ := CubeGaussian.μΩ (n := n) p0
    let f3 : CubeGaussian.Ω n → ℝ := fun ω => (B3 ω) * (coordF ω)
    let f2 : CubeGaussian.Ω n → ℝ := fun ω => (B2 ω) * (coordF ω)
    let f1 : CubeGaussian.Ω n → ℝ := fun ω => (B1 ω) * (coordF ω)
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

    have hadd1 :
        (fun ω => c3 * f3 ω + c2 * f2 ω + c1 * f1 ω + c0 * f0 ω) =
          fun ω => c3 * f3 ω + (c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω)) := by
      funext ω
      ac_rfl
    have hadd2 :
        (fun ω => c2 * f2 ω + c1 * f1 ω + c0 * f0 ω) =
          fun ω => c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω) := by
      funext ω
      ac_rfl
    have hadd3 :
        (fun ω => c1 * f1 ω + c0 * f0 ω) =
          fun ω => c1 * f1 ω + c0 * f0 ω := rfl

    have hcongr :
        (fun ω : CubeGaussian.Ω n =>
            ((Mψ * Aχ0) * (B3 ω) +
                (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
              (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * (coordF ω)) =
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
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * (coordF ω) ∂μ)
          =
        c3 * (∫ ω : CubeGaussian.Ω n, f3 ω ∂μ) +
          (c2 * (∫ ω : CubeGaussian.Ω n, f2 ω ∂μ) +
            (c1 * (∫ ω : CubeGaussian.Ω n, f1 ω ∂μ) + c0 * (∫ ω : CubeGaussian.Ω n, f0 ω ∂μ))) := by
      have hcongrInt :
          (∫ ω : CubeGaussian.Ω n,
              ((Mψ * Aχ0) * (B3 ω) +
                  (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
                (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * (coordF ω) ∂μ)
            =
          (∫ ω : CubeGaussian.Ω n, (c3 * f3 ω + (c2 * f2 ω + (c1 * f1 ω + c0 * f0 ω))) ∂μ) := by
        simpa using congrArg (fun g => (∫ ω : CubeGaussian.Ω n, g ω ∂μ)) hcongr
      rw [hcongrInt]
      rw [hsplitA, hsplitB, hsplitC]
      rw [MeasureTheory.integral_const_mul (μ := μ) c3 f3]
      rw [MeasureTheory.integral_const_mul (μ := μ) c2 f2]
      rw [MeasureTheory.integral_const_mul (μ := μ) c1 f1]
      rw [MeasureTheory.integral_const_mul (μ := μ) c0 f0]

    simpa [μ, c3, c2, c1, c0, f3, f2, f1, f0, add_assoc, mul_assoc, mul_left_comm, mul_comm] using h0

  -- Use the earlier bounds on each integral.
  have hbound :
      (∫ ω : CubeGaussian.Ω n,
          ((Mψ * Aχ0) * (B3 ω) +
              (3 * Aψ2 * Aχ1) * (B2 ω) * |(1 / Real.sqrt (n : ℝ))| +
            (3 * Aψ1 * Aχ2) * (B1 ω) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * (coordF ω)
        ∂(CubeGaussian.μΩ (n := n) p0))
        ≤
      ((Mψ * Aχ0) * C +
          (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C + 1) +
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C + 1) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
        ((1 / Real.sqrt (p0 * (1 - p0))) + 3) := by
    rw [hsplit_main]
    have hK_nonneg : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
      have : 0 ≤ 1 / Real.sqrt (p0 * (1 - p0)) := by positivity
      exact add_nonneg this (by positivity)
    -- Bound each integral with `hB3coord`, `hB2coord`, `hB1coord`, `hcoord`.
    have h1 : (Mψ * Aχ0) * (∫ ω : CubeGaussian.Ω n, B3 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
        ≤ (Mψ * Aχ0) * (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ Mψ * Aχ0 := mul_nonneg hMψ hAχ0
      exact mul_le_mul_of_nonneg_left hB3coord h0
    have h2 :
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
            (∫ ω : CubeGaussian.Ω n, B2 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
          ≤
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| := by
        have h3 : 0 ≤ (3 : ℝ) := by norm_num
        have : 0 ≤ 3 * Aψ2 * Aχ1 := mul_nonneg (mul_nonneg h3 hAψ2) hAχ1
        exact mul_nonneg this (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left hB2coord h0
    have h3 :
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
            (∫ ω : CubeGaussian.Ω n, B1 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
          ≤
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by
        have h3 : 0 ≤ (3 : ℝ) := by norm_num
        have : 0 ≤ 3 * Aψ1 * Aχ2 := mul_nonneg (mul_nonneg h3 hAψ1) hAχ2
        exact mul_nonneg this (pow_nonneg (abs_nonneg _) _)
      exact mul_le_mul_of_nonneg_left hB1coord h0
    have h4 :
        (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
          ≤
        (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
      have h0 : 0 ≤ (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := by
        have : 0 ≤ Aψ0 * Mχ := mul_nonneg hAψ0 hMχ
        exact mul_nonneg this (pow_nonneg (abs_nonneg _) _)
      exact mul_le_mul_of_nonneg_left hcoord h0
    have hsum_le :
        (Mψ * Aχ0) * (∫ ω : CubeGaussian.Ω n, B3 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
              ((3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                    (∫ ω : CubeGaussian.Ω n, B2 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
                  ((3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                        (∫ ω : CubeGaussian.Ω n, B1 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
                    (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
                        (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0))))
          ≤
        (Mψ * Aχ0) * (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
              ((3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
                  ((3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                        ((C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
                    (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
                        (((1 / Real.sqrt (p0 * (1 - p0))) + 3)))) := by
      refine add_le_add h1 ?_
      refine add_le_add h2 ?_
      refine add_le_add h3 h4
    have hR :
        (Mψ * Aχ0) * (C * ((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3)) +
              ((3 * Aψ2 * Aχ1) * (|Real.sqrt (n : ℝ)|)⁻¹ * ((C + 1) * ((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3)) +
                  ((3 * Aψ1 * Aχ2) * (n : ℝ)⁻¹ *
                        ((C + 1) * ((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3)) +
                    (Aψ0 * Mχ) * (|Real.sqrt (n : ℝ)| ^ (3 : ℕ))⁻¹ *
                        (((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3)))) =
          ((Mψ * Aχ0) * C +
                (3 * Aψ2 * Aχ1) * (|Real.sqrt (n : ℝ)|)⁻¹ * (C + 1) +
              (3 * Aψ1 * Aχ2) * (n : ℝ)⁻¹ * (C + 1) +
            (Aψ0 * Mχ) * (|Real.sqrt (n : ℝ)| ^ (3 : ℕ))⁻¹) *
            ((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3) := by
      ring
    have hsum_le' :
        (Mψ * Aχ0) * (∫ ω : CubeGaussian.Ω n, B3 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  (∫ ω : CubeGaussian.Ω n, B2 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                (∫ ω : CubeGaussian.Ω n, B1 ω * coordF ω ∂(CubeGaussian.μΩ (n := n) p0)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
              (∫ ω : CubeGaussian.Ω n, coordF ω ∂(CubeGaussian.μΩ (n := n) p0))
          ≤
        (Mψ * Aχ0) * (C * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
              ((3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
                  ((3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                        ((C + 1) * ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
                    (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
                        (((1 / Real.sqrt (p0 * (1 - p0))) + 3)))) := by
      simpa [add_assoc] using hsum_le
    simpa [hR, add_assoc] using hsum_le'

  simpa only [B3, B2, B1, coordF, mul_assoc, mul_left_comm, mul_comm, add_assoc,
    one_mul, mul_one] using hbound

/-- The maximum over hybrid sets of the Lindeberg error term at coordinate `k`: if
`∫ |polySplitB poly1 k|³ ≤ C k` on every hybrid `s ∌ k` and `C k ≥ 0`, then the `stepSup` term at
`k` is at most `(1/6) (Mψ Aχ0 C k + 3 Aψ2 Aχ1 n^{-1/2} (C k + 1) + 3 Aψ1 Aχ2 n^{-1} (C k + 1)
+ Aψ0 Mχ n^{-3/2}) (1/√(p0(1-p0)) + 3)`. Summed over `k`, this turns the right-hand side of
`abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup_simplified` into an explicit
sum over coordinates. -/
lemma stepSup_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound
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
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) + 1) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) + 1) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
          ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
  classical
  -- `stepSup` is a maximum over `s ⊆ univ`, with the convention `0` when `k ∈ s`.
  unfold LindebergTelescope.stepSup
  refine (Finset.sup'_le_iff (s := _) (H := _) (f := _) (a := _)).2 ?_
  intro s hs
  by_cases hk : k ∈ s
  · -- Case `k ∈ s`: the candidate value is `0`.
    have hR_nonneg :
        0 ≤
          (Mψ * Aχ0 * C k +
                3 * Aψ2 * Aχ1 * (|Real.sqrt (n : ℝ)|)⁻¹ * (C k + 1) +
              3 * Aψ1 * Aχ2 * (n : ℝ)⁻¹ * (C k + 1) +
            Aψ0 * Mχ * (|Real.sqrt (n : ℝ)| ^ (3 : ℕ))⁻¹) *
            ((Real.sqrt (p0 * (1 - p0)))⁻¹ + 3) := by
      have hK_nonneg : 0 ≤ (Real.sqrt (p0 * (1 - p0)))⁻¹ + 3 := by
        have h0 : 0 ≤ Real.sqrt (p0 * (1 - p0)) := Real.sqrt_nonneg _
        have : 0 ≤ (Real.sqrt (p0 * (1 - p0)))⁻¹ := inv_nonneg.2 h0
        exact add_nonneg this (by positivity)
      have hCk_nonneg : 0 ≤ C k := hC_nonneg k
      have hCk1_nonneg : 0 ≤ (C k) + 1 := add_nonneg hCk_nonneg (by positivity)
      have hterm1 : 0 ≤ Mψ * Aχ0 * C k := by
        have : 0 ≤ Mψ * Aχ0 := mul_nonneg hMψ hAχ0
        exact mul_nonneg this hCk_nonneg
      have hterm2 : 0 ≤ 3 * Aψ2 * Aχ1 * (|Real.sqrt (n : ℝ)|)⁻¹ * (C k + 1) := by
        have h0 : 0 ≤ 3 * Aψ2 * Aχ1 := by
          have : 0 ≤ (3 : ℝ) := by norm_num
          exact mul_nonneg (mul_nonneg this hAψ2) hAχ1
        have hinv : 0 ≤ (|Real.sqrt (n : ℝ)|)⁻¹ := inv_nonneg.2 (abs_nonneg _)
        have : 0 ≤ (3 * Aψ2 * Aχ1) * (|Real.sqrt (n : ℝ)|)⁻¹ := mul_nonneg h0 hinv
        exact mul_nonneg this hCk1_nonneg
      have hterm3 : 0 ≤ 3 * Aψ1 * Aχ2 * (n : ℝ)⁻¹ * (C k + 1) := by
        have h0 : 0 ≤ 3 * Aψ1 * Aχ2 := by
          have : 0 ≤ (3 : ℝ) := by norm_num
          exact mul_nonneg (mul_nonneg this hAψ1) hAχ2
        have hninv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (by positivity : (0 : ℝ) ≤ (n : ℝ))
        have : 0 ≤ (3 * Aψ1 * Aχ2) * (n : ℝ)⁻¹ := mul_nonneg h0 hninv
        exact mul_nonneg this hCk1_nonneg
      have hterm4 : 0 ≤ Aψ0 * Mχ * (|Real.sqrt (n : ℝ)| ^ (3 : ℕ))⁻¹ := by
        have h0 : 0 ≤ Aψ0 * Mχ := mul_nonneg hAψ0 hMχ
        have hinv : 0 ≤ (|Real.sqrt (n : ℝ)| ^ (3 : ℕ))⁻¹ :=
          inv_nonneg.2 (pow_nonneg (abs_nonneg _) _)
        exact mul_nonneg h0 hinv
      have hsum : 0 ≤
          Mψ * Aχ0 * C k +
                3 * Aψ2 * Aχ1 * (|Real.sqrt (n : ℝ)|)⁻¹ * (C k + 1) +
              3 * Aψ1 * Aχ2 * (n : ℝ)⁻¹ * (C k + 1) +
            Aψ0 * Mχ * (|Real.sqrt (n : ℝ)| ^ (3 : ℕ))⁻¹ := by
        have h12 : 0 ≤
            Mψ * Aχ0 * C k +
              3 * Aψ2 * Aχ1 * (|Real.sqrt (n : ℝ)|)⁻¹ * (C k + 1) := add_nonneg hterm1 hterm2
        have h34 : 0 ≤
            3 * Aψ1 * Aχ2 * (n : ℝ)⁻¹ * (C k + 1) +
              Aψ0 * Mχ * (|Real.sqrt (n : ℝ)| ^ (3 : ℕ))⁻¹ := add_nonneg hterm3 hterm4
        simpa [add_assoc] using add_nonneg h12 h34
      exact mul_nonneg hsum hK_nonneg
    -- With `k ∈ s`, the `stepSup` candidate is `0`, so it suffices to show the RHS is nonnegative.
    simp [hk]
    have h16_nonneg : 0 ≤ (1 / 6 : ℝ) := by norm_num
    have hK_nonneg : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) + 3) := by
      have h0 : 0 ≤ Real.sqrt (p0 * (1 - p0)) := Real.sqrt_nonneg _
      have h1 : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0)) : ℝ) := by
        simp [one_div]
      exact add_nonneg h1 (by positivity)
    have hCk_nonneg : 0 ≤ C k := hC_nonneg k
    have hCk1_nonneg : 0 ≤ (C k) + 1 := add_nonneg hCk_nonneg (by positivity)
    have hterm1' : 0 ≤ (Mψ * Aχ0) * C k := by
      have : 0 ≤ Mψ * Aχ0 := mul_nonneg hMψ hAχ0
      exact mul_nonneg this hCk_nonneg
    have hterm2' : 0 ≤ (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k + 1) := by
      have h0 : 0 ≤ (3 * Aψ2 * Aχ1 : ℝ) := by
        have : 0 ≤ (3 : ℝ) := by norm_num
        exact mul_nonneg (mul_nonneg this hAψ2) hAχ1
      have habs : 0 ≤ |(1 / Real.sqrt (n : ℝ))| := abs_nonneg _
      have : 0 ≤ (3 * Aψ2 * Aχ1 : ℝ) * |(1 / Real.sqrt (n : ℝ))| := mul_nonneg h0 habs
      exact mul_nonneg this hCk1_nonneg
    have hterm3' :
        0 ≤ (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k + 1) := by
      have h0 : 0 ≤ (3 * Aψ1 * Aχ2 : ℝ) := by
        have : 0 ≤ (3 : ℝ) := by norm_num
        exact mul_nonneg (mul_nonneg this hAψ1) hAχ2
      have habs2 : 0 ≤ (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) :=
        pow_nonneg (abs_nonneg _) _
      have : 0 ≤ (3 * Aψ1 * Aχ2 : ℝ) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) :=
        mul_nonneg h0 habs2
      exact mul_nonneg this hCk1_nonneg
    have hterm4' : 0 ≤ (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := by
      have h0 : 0 ≤ Aψ0 * Mχ := mul_nonneg hAψ0 hMχ
      have habs3 : 0 ≤ (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) :=
        pow_nonneg (abs_nonneg _) _
      exact mul_nonneg h0 habs3
    have hsum' : 0 ≤
        (Mψ * Aχ0) * C k +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k + 1) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k + 1) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := by
      have h12 : 0 ≤
          (Mψ * Aχ0) * C k +
            (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k + 1) := add_nonneg hterm1' hterm2'
      have h34 : 0 ≤
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k + 1) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := add_nonneg hterm3' hterm4'
      simpa [add_assoc] using add_nonneg h12 h34
    have hS_nonneg :
        0 ≤
          (1 / 6 : ℝ) *
            ((Mψ * Aχ0) * C k +
                  (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k + 1) +
                (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k + 1) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) := by
      exact mul_nonneg h16_nonneg hsum'
    have hfinal :
        0 ≤
          ((1 / 6 : ℝ) *
              ((Mψ * Aχ0) * C k +
                    (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k + 1) +
                  (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k + 1) +
                (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)))) *
            (1 / Real.sqrt (p0 * (1 - p0)) + 3) := by
      exact mul_nonneg hS_nonneg hK_nonneg
    simpa [mul_assoc] using hfinal
  · -- Case `k ∉ s`: apply the one-step bound and multiply by `1/6`.
    have hstage :=
      stage_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound
        (n := n) (p0 := p0) (s := s) (k := k)
        hp0 hp1 poly1 hk
        (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
        (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
        (hAψ0 := hAψ0) (hAψ1 := hAψ1) (hAψ2 := hAψ2) (hMψ := hMψ)
        (hAχ0 := hAχ0) (hAχ1 := hAχ1) (hAχ2 := hAχ2) (hMχ := hMχ)
        (C := C k) (hC := hC s k hk)
    have h16_nonneg : 0 ≤ (1 / 6 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_left hstage h16_nonneg
    simpa only [hk, ite_false, mul_assoc, mul_left_comm, mul_comm, add_assoc, one_mul, mul_one] using this

end CubeGaussian

end RhsBound

end TwoVarInvariance

end

end

end Invariance.FKMW
