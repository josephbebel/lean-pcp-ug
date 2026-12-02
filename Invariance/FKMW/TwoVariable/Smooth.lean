import Invariance.FKMW.CubeGaussian.MainProdMeans
import Invariance.FKMW.Cutoff.LinearSumPoly
open Finset

/-!
# Lindeberg bound for a smooth product test with the linear sum

This file gives the cube-versus-Gaussian bound for `E[ψ(P) · χ(L)]`, where `P` is a multilinear
polynomial and `L = (∑ i, x i)/√n` is the standardized linear sum
(`CutoffMassCube.linearSumPoly`), as a sum over coordinates of Lindeberg error terms
(`LindebergTelescope.stepSup`). This is a step in the proof of the invariance principle of
Filmus–Kindler–Mossel–Wimmer. The error terms are bounded further in
`Invariance.FKMW.TwoVariable.RhsBound`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

open CutoffMassCube

namespace TwoVarInvariance
open Boolean

/-- Lindeberg bound for the test `ψ(P) · χ(L)` with `L = (∑ i, x i)/√n`: for `C³` functions `ψ, χ`
with derivative bounds `Aψj`, `Aχj` (`j ≤ 2`) and third-derivative bounds `Mψ`, `Mχ`, the
Gaussian and `p0`-biased cube means differ by at most `∑ₖ stepSup` of the expected third-order
error terms, which involve `polySplitB P k` and `polySplitB L k`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup
    {n : ℕ} (poly1 : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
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
          ψ (poly1.eval z) * χ ((linearSumPoly n).eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => CubeGaussian.stdBool p0 (x i))) *
            χ ((linearSumPoly n).eval (fun i => CubeGaussian.stdBool p0 (x i))))| ≤
      ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (1 / 6 : ℝ) *
                ∫ ω,
                  ((Mψ * Aχ0) *
                      (|Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)) +
                    (3 * Aψ2 * Aχ1) *
                        (|Lindeberg.polySplitB poly1 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (2 : ℕ)) *
                          |Lindeberg.polySplitB (linearSumPoly n) k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| +
                    (3 * Aψ1 * Aχ2) *
                        |Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| *
                          (|Lindeberg.polySplitB (linearSumPoly n) k (fun i =>
                                LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (2 : ℕ)) +
                    (Aψ0 * Mχ) *
                      (|Lindeberg.polySplitB (linearSumPoly n) k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))) *
                    ((|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ)) +
                      (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
                        (3 : ℕ)))
                  ∂(CubeGaussian.μΩ (n := n) p0))
            k := by
  simpa [linearSumPoly] using
    (CubeGaussian.abs_gaussianMean_sub_cubeMeanP_eval_stdBool_mul_eval_stdBool_le_sum_stepSup_singleSwap_prod
      (n := n) (poly1 := poly1) (poly2 := linearSumPoly n) (p0 := p0) hp0 hp1
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3))

/-- The bound of `abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup` with
`polySplitB L k` replaced by its value, the constant `1/√n`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup_simplified
    {n : ℕ} (poly1 : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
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
          ψ (poly1.eval z) * χ ((linearSumPoly n).eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => CubeGaussian.stdBool p0 (x i))) *
            χ ((linearSumPoly n).eval (fun i => CubeGaussian.stdBool p0 (x i))))| ≤
      ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (1 / 6 : ℝ) *
                ∫ ω,
                  ((Mψ * Aχ0) *
                      (|Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)) +
                    (3 * Aψ2 * Aχ1) *
                        (|Lindeberg.polySplitB poly1 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (2 : ℕ)) *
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
            k := by
  have h :=
    abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup
      (poly1 := poly1) (p0 := p0) hp0 hp1
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)
  -- Simplify `polySplitB (linearSumPoly n)` to the constant `1/√n`.
  simpa [CutoffMassCube.polySplitB_linearSumPoly] using h

end TwoVarInvariance

end

end

end Invariance.FKMW
