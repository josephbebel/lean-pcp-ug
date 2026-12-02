import Invariance.FKMW.TwoVariable.Smooth
import Invariance.FKMW.TwoVariable.Harmonic
import Invariance.FKMW.Influence.SumBounds
import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
open Finset

/-!
# Explicit bounds for the smooth two-variable invariance step

For a slice function `f` of degree at most `d` whose harmonic extension has `p0`-biased cube
influences at most `τ`, and smooth tests `ψ, χ` with bounded derivatives up to order three, this
file bounds
`|E_γ[ψ(f̃(√(p0(1-p0)) z)) χ(∑ zᵢ/√n)] - E_{p0}[ψ(f̃) χ(∑ stdBool p0 xᵢ/√n)]|` explicitly. It
applies the low-degree / low-influence bound on `polySplitBThirdMomentSup`
(`lowDegree_lowInfluence_implies_polySplitBThirdMomentSup`) to the coordinate-wise sum bound
`abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSup`.

This is the product-test analogue of the one-variable theorem
`invariance_smooth_slice_raw_uniformInfluence_lowDegree` (in `Invariance.FKMW.Smooth.Raw`).
This step belongs to the proof of the invariance principle on the slice of Filmus–Kindler–
Mossel–Wimmer (CCC 2016).

## Main results

* `abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_explicit_lowDegree_uniformInfluence`:
  the bound in terms of `n · B`, `B = √((replaceOnK p0)^(2d) τ³)`.
* `abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_explicit_lowDegree_uniformInfluence_of_sumInfluence_le`:
  the bound in terms of a bound `T` on the sum of the cube influences.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace TwoVarInvariance
open Slice Boolean

open CutoffMassCube

  variable {n r : ℕ}

namespace InfluenceSumBounds

open scoped BigOperators
open Real

lemma sqrt_pow_three_le_sqrt_mul_self {τ x : ℝ}
    (hx_nonneg : 0 ≤ x) (hx_le : x ≤ τ) :
    Real.sqrt (x ^ (3 : ℕ)) ≤ Real.sqrt τ * x := by
  exact Invariance.FKMW.InfluenceSumBounds.sqrt_pow_three_le_sqrt_mul_self_of_le hx_nonneg hx_le

lemma sqrt_mul_pow_three_rpow_twoThird {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    (Real.sqrt (A * x ^ (3 : ℕ))) ^ ((2 : ℝ) / 3) =
      (Real.sqrt A) ^ ((2 : ℝ) / 3) * x := by
  have hx3_nonneg : 0 ≤ x ^ (3 : ℕ) := by positivity
  have hAx3_nonneg : 0 ≤ A * x ^ (3 : ℕ) := mul_nonneg hA hx3_nonneg
  -- Rewrite the nat power `x^3` into an rpow so `rpow_mul` can fire.
  have hx3_rpow : x ^ (3 : ℕ) = x ^ (3 : ℝ) := by
    simp
  calc
    (Real.sqrt (A * x ^ (3 : ℕ))) ^ ((2 : ℝ) / 3)
        = ((A * x ^ (3 : ℕ)) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
              simp [Real.sqrt_eq_rpow]
    _ = (A * x ^ (3 : ℕ)) ^ (((1 : ℝ) / 2) * ((2 : ℝ) / 3)) := by
          simp [Real.rpow_mul hAx3_nonneg]
    _ = (A * x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by ring_nf
    _ = (A * x ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [hx3_rpow]
    _ = (A ^ ((1 : ℝ) / 3)) * ((x ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Real.mul_rpow (x := A) (y := x ^ (3 : ℝ)) (z := ((1 : ℝ) / 3)) hA
              (Real.rpow_nonneg hx _))
    _ = (A ^ ((1 : ℝ) / 3)) * x := by
          -- `(x^3)^(1/3) = x` for `x ≥ 0`.
          have : (x ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = x := by
            calc
              (x ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)
                  = x ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by
                      simpa [mul_assoc] using
                        (Real.rpow_mul (hx := hx) (x := x) (y := (3 : ℝ)) (z := ((1 : ℝ) / 3))).symm
              _ = x ^ (1 : ℝ) := by
                    congr 1
                    ring
              _ = x := by simp
          rw [this]
    _ = ((A ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) * x := by
          -- `A^(1/3) = (A^(1/2))^(2/3)` for `A ≥ 0`.
          have hA_oneThird :
              A ^ ((1 : ℝ) / 3) = (A ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
            have h :=
                (Real.rpow_mul (hx := hA) (x := A) (y := ((1 : ℝ) / 2)) (z := ((2 : ℝ) / 3)))
            have hExp : (2⁻¹ : ℝ) * ((2 : ℝ) / 3) = (3⁻¹ : ℝ) := by ring_nf
            simpa [hExp, mul_assoc] using h
          -- Avoid `simp` here: it rewrites `a * x = b * x` into `a = b ∨ x = 0`.
          rw [hA_oneThird]
    _ = (Real.sqrt A) ^ ((2 : ℝ) / 3) * x := by
          rw [Real.sqrt_eq_rpow (x := A)]

lemma sqrt_mul_pow_three_rpow_oneThird {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    (Real.sqrt (A * x ^ (3 : ℕ))) ^ ((1 : ℝ) / 3) =
      (Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt x := by
  have hx3_nonneg : 0 ≤ x ^ (3 : ℕ) := by positivity
  have hAx3_nonneg : 0 ≤ A * x ^ (3 : ℕ) := mul_nonneg hA hx3_nonneg
  have hx3_rpow : x ^ (3 : ℕ) = x ^ (3 : ℝ) := by
    simp
  calc
    (Real.sqrt (A * x ^ (3 : ℕ))) ^ ((1 : ℝ) / 3)
        = ((A * x ^ (3 : ℕ)) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := by
              simp [Real.sqrt_eq_rpow]
    _ = (A * x ^ (3 : ℕ)) ^ (((1 : ℝ) / 2) * ((1 : ℝ) / 3)) := by
          simp [Real.rpow_mul hAx3_nonneg]
    _ = (A * x ^ (3 : ℕ)) ^ ((1 : ℝ) / 6) := by ring_nf
    _ = (A * x ^ (3 : ℝ)) ^ ((1 : ℝ) / 6) := by
          rw [hx3_rpow]
    _ = (A ^ ((1 : ℝ) / 6)) * ((x ^ (3 : ℝ)) ^ ((1 : ℝ) / 6)) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Real.mul_rpow (x := A) (y := x ^ (3 : ℝ)) (z := ((1 : ℝ) / 6)) hA
              (Real.rpow_nonneg hx _))
    _ = (A ^ ((1 : ℝ) / 6)) * (x ^ ((1 : ℝ) / 2)) := by
          -- `(x^3)^(1/6) = x^(1/2)` for `x ≥ 0`.
          have hx_oneSix :
              (x ^ (3 : ℝ)) ^ ((1 : ℝ) / 6) = x ^ ((1 : ℝ) / 2) := by
            have h :=
              (Real.rpow_mul (hx := hx) (x := x) (y := (3 : ℝ)) (z := (6⁻¹ : ℝ))).symm
            have hExp : (3 : ℝ) * (6⁻¹ : ℝ) = (2⁻¹ : ℝ) := by ring
            simpa [hExp] using h
          rw [hx_oneSix]
    _ = ((A ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3)) * Real.sqrt x := by
          -- `A^(1/6) = (A^(1/2))^(1/3)` and `x^(1/2)=sqrt x`.
          have hA6 :
              A ^ ((1 : ℝ) / 6) = (A ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := by
            have h :=
              (Real.rpow_mul (hx := hA) (x := A) (y := ((1 : ℝ) / 2)) (z := ((1 : ℝ) / 3)))
            have hExp : (2⁻¹ : ℝ) * (3⁻¹ : ℝ) = (6⁻¹ : ℝ) := by ring_nf
            simpa [hExp, mul_assoc] using h
          -- Avoid `simp` here: it rewrites `a * x = b * x` into `a = b ∨ x = 0`.
          rw [hA6]
          rw [(Real.sqrt_eq_rpow (x := x)).symm]
    _ = (Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt x := by
          rw [Real.sqrt_eq_rpow (x := A)]

end InfluenceSumBounds

set_option maxHeartbeats 325000 in
/-- Explicit form of the smooth two-variable invariance bound for a degree-`≤ d` slice function
whose harmonic extension has `p0`-biased cube influences at most `τ`: with
`B = √((replaceOnK p0)^(2d) τ³)`, the difference between the Gaussian and cube expectations of
`ψ(f̃) · χ(linearSumPoly n)` is at most
`(1/6) (Mψ Aχ0 n B + 3 Aψ2 Aχ1 n^{-1/2} n B^{2/3} + 3 Aψ1 Aχ2 n^{-1} n B^{1/3} + Aψ0 Mχ n^{-3/2} n)
· (1/√(p0(1-p0)) + 3)`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_explicit_lowDegree_uniformInfluence
    (f : Slice n r → ℝ) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p0
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ) :
    let B : ℝ :=
      Real.sqrt ((((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ))
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            χ ((linearSumPoly n).eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (harmonicExtensionBool (n := n) (r := r) f x) *
            χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))|
      ≤
      (1 / 6 : ℝ) *
        (((Mψ * Aχ0) *
              ((n : ℝ) * B) +
            (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
              ((n : ℝ) * B ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((n : ℝ) * B ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) *
          ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
  classical
  -- The uniform per-coordinate bound `B` on the third-moment suprema.
  let B : ℝ := Real.sqrt ((((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ))

  have h_polySplitB_sup :
      ∀ k : Fin n,
      Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k ≤ B := by
    intro k
    -- The general-`p` low-degree / low-influence bound on each coordinate.
    simpa [B] using
      (Invariance.FKMW.CubeGaussian.lowDegree_lowInfluence_implies_polySplitBThirdMomentSup
        (n := n) (r := r) (f := f) (p := p0) (d := d) (τ := τ)
        (hp0 := hp0) (hp1 := hp1) hd hdeg h_infl_le k)

  have h_polySplitB_nonneg :
      ∀ k : Fin n,
        0 ≤ Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k := by
    intro k
    simpa using
      (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup_nonneg
        (n := n) (r := r) (f := f) (p := p0) k)

  have hsumC :
      (∑ k : Fin n, Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k)
        ≤ (n : ℝ) * B := by
    exact
      Invariance.FKMW.CubeGaussian.sum_polySplitBThirdMomentSup_le_of_uniform_bound
        (n := n) (r := r) (f := f) (p := p0) (B := B) h_polySplitB_sup

  have hsumC_twoThird :
      (∑ k : Fin n,
            (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((2 : ℝ) / 3))
        ≤ (n : ℝ) * (B ^ ((2 : ℝ) / 3)) := by
    simpa using
      (InfluenceSumBounds.sum_rpow_le_card_mul_rpow_of_nonneg
        (C := fun k : Fin n =>
          Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k)
        (B := B) (q := (2 : ℝ) / 3)
        h_polySplitB_nonneg h_polySplitB_sup (by norm_num))

  have hsumC_oneThird :
      (∑ k : Fin n,
            (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((1 : ℝ) / 3))
        ≤ (n : ℝ) * (B ^ ((1 : ℝ) / 3)) := by
    simpa using
      (InfluenceSumBounds.sum_rpow_le_card_mul_rpow_of_nonneg
        (C := fun k : Fin n =>
          Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k)
        (B := B) (q := (1 : ℝ) / 3)
        h_polySplitB_nonneg h_polySplitB_sup (by norm_num))

  -- Nonnegativity of the envelope constants follows from the absolute-value hypotheses.
  have hAψ0 : 0 ≤ Aψ0 := le_trans (abs_nonneg (ψ 0)) (hψ0 0)
  have hAψ1 : 0 ≤ Aψ1 := le_trans (abs_nonneg (deriv ψ 0)) (hψ1 0)
  have hAψ2 : 0 ≤ Aψ2 := le_trans (abs_nonneg (iteratedDeriv 2 ψ 0)) (hψ2 0)
  have hMψ : 0 ≤ Mψ := le_trans (abs_nonneg (iteratedDeriv 3 ψ 0)) (hψ3 0)
  have hAχ0 : 0 ≤ Aχ0 := le_trans (abs_nonneg (χ 0)) (hχ0 0)
  have hAχ1 : 0 ≤ Aχ1 := le_trans (abs_nonneg (deriv χ 0)) (hχ1 0)
  have hAχ2 : 0 ≤ Aχ2 := le_trans (abs_nonneg (iteratedDeriv 2 χ 0)) (hχ2 0)
  have hMχ : 0 ≤ Mχ := le_trans (abs_nonneg (iteratedDeriv 3 χ 0)) (hχ3 0)

  have hK_nonneg : 0 ≤ (1 / Real.sqrt (p0 * (1 - p0))) + 3 := by
    have : 0 ≤ 1 / Real.sqrt (p0 * (1 - p0)) := by positivity
    exact add_nonneg this (by norm_num)

  -- The coordinate-wise sum bound.
  have hbase :=
    abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSup
      (n := n) (r := r) (f := f) (p0 := p0) hp0 hp1
      (ψ := ψ) (χ := χ) (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)

  -- Bound the coordinate sum by a linear expression in `∑ Ck` and `∑ (Ck+1)`.
  have hsum_bound :
      (∑ k : Fin n,
          ((Mψ * Aχ0) * (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) )
        ≤
        (Mψ * Aχ0) * ((n : ℝ) * B) +
          (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((n : ℝ) * (B ^ ((2 : ℝ) / 3))) +
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((n : ℝ) * (B ^ ((1 : ℝ) / 3))) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) := by
    set Ck : Fin n → ℝ := fun k => Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k
    have hsumC' : (∑ k : Fin n, Ck k) ≤ (n : ℝ) * B := by simpa [Ck] using hsumC
    have hsumC_twoThird' :
        (∑ k : Fin n, (Ck k) ^ ((2 : ℝ) / 3)) ≤ (n : ℝ) * (B ^ ((2 : ℝ) / 3)) := by
      simpa [Ck] using hsumC_twoThird
    have hsumC_oneThird' :
        (∑ k : Fin n, (Ck k) ^ ((1 : ℝ) / 3)) ≤ (n : ℝ) * (B ^ ((1 : ℝ) / 3)) := by
      simpa [Ck] using hsumC_oneThird
    have hsum_one : (∑ _k : Fin n, (1 : ℝ)) = (n : ℝ) := by
      simp [Fintype.card_fin, Finset.card_univ]

    -- Rewrite the LHS sum as a linear combination of `∑ Ck`, `∑ Ck^(2/3)`, `∑ Ck^(1/3)`, and `∑ 1`.
    have hrewrite :
        (∑ k : Fin n,
          ((Mψ * Aχ0) * (Ck k) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((Ck k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((Ck k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) )
          =
        (Mψ * Aχ0) * (∑ k : Fin n, Ck k) +
          (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (∑ k : Fin n, (Ck k) ^ ((2 : ℝ) / 3)) +
          (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (∑ k : Fin n, (Ck k) ^ ((1 : ℝ) / 3)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (∑ _k : Fin n, (1 : ℝ)) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc, add_comm]
      ring

    rw [hrewrite]
    have hα_nonneg : 0 ≤ Mψ * Aχ0 := mul_nonneg hMψ hAχ0
    have hβ_nonneg : 0 ≤ (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| := by
      have : 0 ≤ (3 * Aψ2 * Aχ1) := by
        have : 0 ≤ (3 : ℝ) := by norm_num
        exact mul_nonneg (mul_nonneg this hAψ2) hAχ1
      exact mul_nonneg this (abs_nonneg _)
    have hγ_nonneg : 0 ≤ (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by
      have : 0 ≤ (3 * Aψ1 * Aχ2) := by
        have : 0 ≤ (3 : ℝ) := by norm_num
        exact mul_nonneg (mul_nonneg this hAψ1) hAχ2
      exact mul_nonneg this (pow_nonneg (abs_nonneg _) _)
    have hδ_nonneg : 0 ≤ (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := by
      have : 0 ≤ Aψ0 * Mχ := mul_nonneg hAψ0 hMχ
      exact mul_nonneg this (pow_nonneg (abs_nonneg _) _)

    have h1 :
        (Mψ * Aχ0) * (∑ k : Fin n, Ck k) ≤ (Mψ * Aχ0) * ((n : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hsumC' hα_nonneg
    have h2 :
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (∑ k : Fin n, (Ck k) ^ ((2 : ℝ) / 3))
          ≤ (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((n : ℝ) * (B ^ ((2 : ℝ) / 3))) :=
      mul_le_mul_of_nonneg_left hsumC_twoThird' hβ_nonneg
    have h3 :
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (∑ k : Fin n, (Ck k) ^ ((1 : ℝ) / 3))
          ≤ (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((n : ℝ) * (B ^ ((1 : ℝ) / 3))) :=
      mul_le_mul_of_nonneg_left hsumC_oneThird' hγ_nonneg
    have h4 :
        (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (∑ _k : Fin n, (1 : ℝ))
          ≤ (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) := by
      simp [hsum_one]

    simpa [add_assoc] using Invariance.FKMW.sum_four_le_sum_four h1 h2 h3 h4

  -- Multiply by the common nonnegative factor `K` and `1/6`.
  have hK :
      (∑ k : Fin n,
          ((Mψ * Aχ0) * (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3))
        ≤
        (((Mψ * Aχ0) * ((n : ℝ) * B) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((n : ℝ) * (B ^ ((2 : ℝ) / 3))) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((n : ℝ) * (B ^ ((1 : ℝ) / 3))) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) *
          ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
    set K : ℝ := (1 / Real.sqrt (p0 * (1 - p0))) + 3
    set inner : Fin n → ℝ :=
      fun k =>
        (Mψ * Aχ0) * (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((2 : ℝ) / 3)) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                  ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((1 : ℝ) / 3)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))
    have hsumK : (∑ k : Fin n, inner k * K) = (∑ k : Fin n, inner k) * K := by
      simp [Finset.sum_mul]
    have hsumK' :
        (∑ k : Fin n, inner k * K) ≤
          (((Mψ * Aχ0) * ((n : ℝ) * B) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((n : ℝ) * (B ^ ((2 : ℝ) / 3))) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((n : ℝ) * (B ^ ((1 : ℝ) / 3))) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) * K) := by
      have hmul :
          (∑ k : Fin n, inner k) * K
            ≤
            (((Mψ * Aχ0) * ((n : ℝ) * B) +
                  (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((n : ℝ) * (B ^ ((2 : ℝ) / 3))) +
                (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((n : ℝ) * (B ^ ((1 : ℝ) / 3))) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) * K) := by
        have : (∑ k : Fin n, inner k) ≤
            (Mψ * Aχ0) * ((n : ℝ) * B) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((n : ℝ) * (B ^ ((2 : ℝ) / 3))) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((n : ℝ) * (B ^ ((1 : ℝ) / 3))) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) := by
          simpa [inner] using hsum_bound
        exact mul_le_mul_of_nonneg_right this (by simpa [K] using hK_nonneg)
      simpa [hsumK] using hmul
    simpa [inner, K] using hsumK'

  have h16_nonneg : 0 ≤ (1 / 6 : ℝ) := by norm_num
  have hfinal := mul_le_mul_of_nonneg_left hK h16_nonneg
  exact le_trans hbase (by
    simpa [B, mul_assoc, add_assoc] using hfinal)

set_option maxHeartbeats 250000 in
/-- Variant of
`abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_explicit_lowDegree_uniformInfluence` in
terms of a bound `T` on the **sum** of the cube influences instead of `n` times the maximum. With
`A = (replaceOnK p0)^(2d)`, the three influence sums are bounded by `√A √τ T`, `(√A)^{2/3} T` and
`(√A)^{1/3} √n √T` (the last by Cauchy–Schwarz). When the total influence is bounded (for
example through the `L²` norm), this avoids the growth in `n` of the `n · B` form. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_explicit_lowDegree_uniformInfluence_of_sumInfluence_le
    (f : Slice n r → ℝ) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p0
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    (T : ℝ)
    (hSumInfl :
      (∑ k : Fin n,
          MultilinearPoly.cubeInfluenceBool n p0
            (harmonicExtensionBool (n := n) (r := r) f) k) ≤ T)
    {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ) :
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            χ ((linearSumPoly n).eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (harmonicExtensionBool (n := n) (r := r) f x) *
            χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))|
      ≤
      (1 / 6 : ℝ) *
        (((Mψ * Aχ0) *
              ((Real.sqrt ((((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)) * Real.sqrt τ) * T) +
            (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
              ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)) ^ ((2 : ℝ) / 3) * T) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)) ^ ((1 : ℝ) / 3) *
                      Real.sqrt (n : ℝ) * Real.sqrt T) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) *
          ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
  classical
  let A : ℝ := (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)
  let C : Fin n → ℝ := fun k =>
    Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k
  let I : Fin n → ℝ := fun k =>
    MultilinearPoly.cubeInfluenceBool n p0 (harmonicExtensionBool (n := n) (r := r) f) k
  let K : ℝ := (1 / Real.sqrt (p0 * (1 - p0))) + 3

  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity

  have hI_nonneg : ∀ k : Fin n, 0 ≤ I k := by
    intro k
    unfold I MultilinearPoly.cubeInfluenceBool
    have hp1_pos : 0 < (1 - p0 : ℝ) := sub_pos.mpr hp1
    have hpq_pos : 0 < p0 * (1 - p0) := mul_pos hp0 hp1_pos
    have hfac_nonneg : 0 ≤ (1 / (p0 * (1 - p0) : ℝ)) := by
      exact one_div_nonneg.2 (le_of_lt hpq_pos)
    have hsum_nonneg :
        0 ≤ ∑ S : Finset (Fin n),
            (if k ∈ S then
              (MultilinearPoly.cubeFourierCoeff n p0
                (harmonicExtensionBool (n := n) (r := r) f) S) ^ (2 : ℕ)
            else 0) := by
      exact Finset.sum_nonneg (fun _S _ => by split_ifs <;> positivity)
    exact mul_nonneg hfac_nonneg hsum_nonneg

  have hSumInfl_nonneg :
      0 ≤ ∑ k : Fin n, I k := by
    exact Finset.sum_nonneg (fun k _ => hI_nonneg k)

  have hT_nonneg : 0 ≤ T := le_trans hSumInfl_nonneg hSumInfl

  have hC_nonneg : ∀ k : Fin n, 0 ≤ C k := by
    intro k
    simpa [C] using
      (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup_nonneg
        (n := n) (r := r) (f := f) (p := p0) k)

  have hC_le_sqrt :
      ∀ k : Fin n, C k ≤ Real.sqrt (A * (I k) ^ (3 : ℕ)) := by
    intro k
    simpa [A, C, I, mul_assoc, mul_left_comm, mul_comm] using
      (Invariance.FKMW.CubeGaussian.lowDegree_implies_polySplitBThirdMomentSup_le_of_cubeInfluence
        (n := n) (r := r) (f := f) (p := p0) hp0 hp1 (d := d) hd hdeg k)

  -- Pointwise bound for `C k` in terms of cube influence `I k`.
  have hC_le_sqrtA_mul_sqrtτ_mul_I :
      ∀ k : Fin n, C k ≤ Real.sqrt A * Real.sqrt τ * I k := by
    intro k
    have hIk_nonneg : 0 ≤ I k := hI_nonneg k
    have hIk_le : I k ≤ τ := h_infl_le k
    have hsplit :
        Real.sqrt (A * (I k) ^ (3 : ℕ)) ≤ Real.sqrt A * (Real.sqrt τ * I k) := by
      have hsqrt_mul :
          Real.sqrt (A * (I k) ^ (3 : ℕ)) = Real.sqrt A * Real.sqrt ((I k) ^ (3 : ℕ)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Real.sqrt_mul hA_nonneg ((I k) ^ (3 : ℕ)))
      have hsqrt_pow :
          Real.sqrt ((I k) ^ (3 : ℕ)) ≤ Real.sqrt τ * I k :=
        InfluenceSumBounds.sqrt_pow_three_le_sqrt_mul_self (τ := τ) (x := I k) hIk_nonneg hIk_le
      calc
        Real.sqrt (A * (I k) ^ (3 : ℕ))
            = Real.sqrt A * Real.sqrt ((I k) ^ (3 : ℕ)) := hsqrt_mul
        _ ≤ Real.sqrt A * (Real.sqrt τ * I k) := by
              gcongr
    exact le_trans (hC_le_sqrt k) (by simpa [mul_assoc] using hsplit)

  -- Bound the three sums appearing in the smooth invariance formula.
  have hsumC :
      (∑ k : Fin n, C k) ≤ (Real.sqrt A * Real.sqrt τ) * T := by
    exact InfluenceSumBounds.sum_le_sqrtA_sqrtτ_mul_sumI_of_pointwise_cuberoot
      (ι := Fin n) hA_nonneg hI_nonneg h_infl_le hSumInfl hC_le_sqrt

  have hsumC_twoThird :
      (∑ k : Fin n, (C k) ^ ((2 : ℝ) / 3)) ≤ (Real.sqrt A) ^ ((2 : ℝ) / 3) * T := by
    have hpoint :
        ∀ k : Fin n, (C k) ^ ((2 : ℝ) / 3) ≤ (Real.sqrt A) ^ ((2 : ℝ) / 3) * I k := by
      intro k
      have hC_nonneg := hC_nonneg k
      have hexp_nonneg : 0 ≤ ((2 : ℝ) / 3) := by norm_num
      have hrpow := Real.rpow_le_rpow hC_nonneg (hC_le_sqrt k) hexp_nonneg
      have hIk_nonneg : 0 ≤ I k := hI_nonneg k
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (le_trans hrpow (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (le_of_eq (InfluenceSumBounds.sqrt_mul_pow_three_rpow_twoThird (A := A) (x := I k) hA_nonneg hIk_nonneg))))
    have hsum :
        (∑ k : Fin n, (C k) ^ ((2 : ℝ) / 3)) ≤ ∑ k : Fin n, ((Real.sqrt A) ^ ((2 : ℝ) / 3) * I k) := by
      exact Finset.sum_le_sum (fun k _ => hpoint k)
    have hsum' :
        (∑ k : Fin n, ((Real.sqrt A) ^ ((2 : ℝ) / 3) * I k)) =
          (Real.sqrt A) ^ ((2 : ℝ) / 3) * (∑ k : Fin n, I k) := by
      simp [Finset.mul_sum]
    have hconst_nonneg : 0 ≤ (Real.sqrt A) ^ ((2 : ℝ) / 3) := by
      exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    calc
      (∑ k : Fin n, (C k) ^ ((2 : ℝ) / 3))
          ≤ ∑ k : Fin n, ((Real.sqrt A) ^ ((2 : ℝ) / 3) * I k) := hsum
      _ = (Real.sqrt A) ^ ((2 : ℝ) / 3) * (∑ k : Fin n, I k) := hsum'
      _ ≤ (Real.sqrt A) ^ ((2 : ℝ) / 3) * T := by
            exact mul_le_mul_of_nonneg_left hSumInfl hconst_nonneg

  have hsumC_oneThird :
      (∑ k : Fin n, (C k) ^ ((1 : ℝ) / 3)) ≤
        (Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) * Real.sqrt T := by
    have hpoint :
        ∀ k : Fin n, (C k) ^ ((1 : ℝ) / 3) ≤ (Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (I k) := by
      intro k
      have hC_nonneg := hC_nonneg k
      have hexp_nonneg : 0 ≤ ((1 : ℝ) / 3) := by norm_num
      have hrpow := Real.rpow_le_rpow hC_nonneg (hC_le_sqrt k) hexp_nonneg
      have hIk_nonneg : 0 ≤ I k := hI_nonneg k
      simpa [mul_assoc, mul_left_comm, mul_comm, Real.sqrt_eq_rpow] using
        (le_trans hrpow (by
          simpa [mul_assoc, mul_left_comm, mul_comm, Real.sqrt_eq_rpow] using
            (le_of_eq (InfluenceSumBounds.sqrt_mul_pow_three_rpow_oneThird (A := A) (x := I k) hA_nonneg hIk_nonneg))))
    have hsum :
        (∑ k : Fin n, (C k) ^ ((1 : ℝ) / 3)) ≤
          ∑ k : Fin n, ((Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (I k)) := by
      exact Finset.sum_le_sum (fun k _ => hpoint k)
    -- Cauchy-Schwarz: `∑ √(I k) ≤ √(∑ I k) * √n`.
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have hcs :
        (∑ k : Fin n, Real.sqrt (I k)) ≤ Real.sqrt (∑ k : Fin n, I k) * Real.sqrt (n : ℝ) := by
      simpa using
        (Real.sum_sqrt_mul_sqrt_le (s := (Finset.univ : Finset (Fin n)))
          (f := fun k : Fin n => I k) (g := fun _k : Fin n => (1 : ℝ))
          (hf := fun k => hI_nonneg k) (hg := fun _k => by norm_num))
    have hsum' :
        (∑ k : Fin n, ((Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (I k))) =
          (Real.sqrt A) ^ ((1 : ℝ) / 3) * (∑ k : Fin n, Real.sqrt (I k)) := by
      simp [Finset.mul_sum]
    have hconst_nonneg : 0 ≤ (Real.sqrt A) ^ ((1 : ℝ) / 3) := by
      exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hsumInfl_sqrt :
        Real.sqrt (∑ k : Fin n, I k) ≤ Real.sqrt T := by
      exact Real.sqrt_le_sqrt hSumInfl
    calc
      (∑ k : Fin n, (C k) ^ ((1 : ℝ) / 3))
          ≤ ∑ k : Fin n, ((Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (I k)) := hsum
      _ = (Real.sqrt A) ^ ((1 : ℝ) / 3) * (∑ k : Fin n, Real.sqrt (I k)) := hsum'
      _ ≤ (Real.sqrt A) ^ ((1 : ℝ) / 3) * (Real.sqrt (∑ k : Fin n, I k) * Real.sqrt (n : ℝ)) := by
            gcongr
      _ ≤ (Real.sqrt A) ^ ((1 : ℝ) / 3) * (Real.sqrt T * Real.sqrt (n : ℝ)) := by
            have : Real.sqrt (∑ k : Fin n, I k) * Real.sqrt (n : ℝ) ≤ Real.sqrt T * Real.sqrt (n : ℝ) := by
              exact mul_le_mul_of_nonneg_right hsumInfl_sqrt (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left this hconst_nonneg
      _ = (Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) * Real.sqrt T := by ring

  -- Nonnegativity of envelope constants from the abs-value bounds.
  have hAψ0 : 0 ≤ Aψ0 := le_trans (abs_nonneg (ψ 0)) (hψ0 0)
  have hAψ1 : 0 ≤ Aψ1 := le_trans (abs_nonneg (deriv ψ 0)) (hψ1 0)
  have hAψ2 : 0 ≤ Aψ2 := le_trans (abs_nonneg (iteratedDeriv 2 ψ 0)) (hψ2 0)
  have hMψ : 0 ≤ Mψ := le_trans (abs_nonneg (iteratedDeriv 3 ψ 0)) (hψ3 0)
  have hAχ0 : 0 ≤ Aχ0 := le_trans (abs_nonneg (χ 0)) (hχ0 0)
  have hAχ1 : 0 ≤ Aχ1 := le_trans (abs_nonneg (deriv χ 0)) (hχ1 0)
  have hAχ2 : 0 ≤ Aχ2 := le_trans (abs_nonneg (iteratedDeriv 2 χ 0)) (hχ2 0)
  have hMχ : 0 ≤ Mχ := le_trans (abs_nonneg (iteratedDeriv 3 χ 0)) (hχ3 0)
  have hK_nonneg : 0 ≤ K := by
    have : 0 ≤ 1 / Real.sqrt (p0 * (1 - p0)) := by positivity
    simpa [K] using add_nonneg this (by norm_num)

  -- The coordinate-wise sum bound.
  have hbase :=
    abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSup
      (n := n) (r := r) (f := f) (p0 := p0) hp0 hp1
      (ψ := ψ) (χ := χ) (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)

  -- Replace the three sums using `hsumC`, `hsumC_twoThird`, `hsumC_oneThird`.
  have hmain :
      (∑ k : Fin n,
          (((Mψ * Aχ0) * C k +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k) ^ ((2 : ℝ) / 3) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k) ^ ((1 : ℝ) / 3) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * K))
        ≤
        (((Mψ * Aχ0) * ((Real.sqrt A * Real.sqrt τ) * T) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((Real.sqrt A) ^ ((2 : ℝ) / 3) * T) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
              (((Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) * Real.sqrt T)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) * K) := by
    have hsum_eq :
        (∑ k : Fin n,
            (((Mψ * Aχ0) * C k +
                  (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (C k) ^ ((2 : ℝ) / 3) +
                (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (C k) ^ ((1 : ℝ) / 3) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * K))
          =
        (((Mψ * Aχ0) * (∑ k : Fin n, C k) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (∑ k : Fin n, (C k) ^ ((2 : ℝ) / 3)) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
              (∑ k : Fin n, (C k) ^ ((1 : ℝ) / 3)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) * K) := by
      simp [C, K, mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, mul_left_comm,
        mul_comm]
    rw [hsum_eq]
    have hcoeff1 : 0 ≤ (Mψ * Aχ0 : ℝ) := mul_nonneg hMψ hAχ0
    have hcoeff2 : 0 ≤ (3 * Aψ2 * Aχ1 : ℝ) := by
      exact mul_nonneg (mul_nonneg (by norm_num) hAψ2) hAχ1
    have hcoeff3 : 0 ≤ (3 * Aψ1 * Aχ2 : ℝ) := by
      exact mul_nonneg (mul_nonneg (by norm_num) hAψ1) hAχ2
    have hcoeff4 : 0 ≤ (Aψ0 * Mχ : ℝ) := mul_nonneg hAψ0 hMχ
    have habs_nonneg : 0 ≤ |(1 / Real.sqrt (n : ℝ))| := abs_nonneg _
    have habs2_nonneg : 0 ≤ (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ) : ℝ) := by positivity
    have habs3_nonneg : 0 ≤ (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ) : ℝ) := by positivity
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have hK_nonneg' : 0 ≤ K := hK_nonneg

    have h1 :
        (Mψ * Aχ0) * (∑ k : Fin n, C k) ≤ (Mψ * Aχ0) * ((Real.sqrt A * Real.sqrt τ) * T) :=
      mul_le_mul_of_nonneg_left hsumC hcoeff1
    have h2 :
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (∑ k : Fin n, (C k) ^ ((2 : ℝ) / 3))
          ≤
        (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((Real.sqrt A) ^ ((2 : ℝ) / 3) * T) := by
      have htmp := mul_le_mul_of_nonneg_left hsumC_twoThird (mul_nonneg hcoeff2 habs_nonneg)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using htmp
    have h3 :
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (∑ k : Fin n, (C k) ^ ((1 : ℝ) / 3))
          ≤
        (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
            ((Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) * Real.sqrt T) := by
      have htmp := mul_le_mul_of_nonneg_left hsumC_oneThird (mul_nonneg hcoeff3 habs2_nonneg)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using htmp
    have h4 :
        (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)
          ≤ (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) := by rfl
    have hsum_le :
        ((Mψ * Aχ0) * (∑ k : Fin n, C k) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * (∑ k : Fin n, (C k) ^ ((2 : ℝ) / 3)) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
              (∑ k : Fin n, (C k) ^ ((1 : ℝ) / 3)) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ))
          ≤
        ((Mψ * Aχ0) * ((Real.sqrt A * Real.sqrt τ) * T) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((Real.sqrt A) ^ ((2 : ℝ) / 3) * T) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
              ((Real.sqrt A) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) * Real.sqrt T) +
          (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) := by
      simpa [add_assoc] using Invariance.FKMW.sum_four_le_sum_four h1 h2 h3 h4
    have := mul_le_mul_of_nonneg_right hsum_le hK_nonneg'
    simpa only [mul_assoc, mul_left_comm, mul_comm] using this

  have h16_nonneg : 0 ≤ (1 / 6 : ℝ) := by norm_num
  have hfinal := mul_le_mul_of_nonneg_left hmain h16_nonneg
  exact le_trans hbase (by
    simpa [A, C, I, K, mul_assoc, add_assoc, add_left_comm, add_comm] using hfinal)

end TwoVarInvariance

end

end

end Invariance.FKMW
