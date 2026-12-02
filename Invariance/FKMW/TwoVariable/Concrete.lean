import Invariance.FKMW.TwoVariable.RhsBound
import Invariance.FKMW.TwoVariable.RhsBoundHolder
open Finset

/-!
# Coordinate-sum bound for the smooth two-variable invariance step

For `C³` test functions `ψ, χ` with bounded derivatives, this file bounds the difference between
the Gaussian and `p0`-biased cube expectations of `ψ(P) · χ(L)`, where `P` is a multilinear
polynomial and `L = (∑ i, x i)/√n`, by an explicit sum over coordinates `k`. The input is a bound
`C k` on the third absolute moment of `Lindeberg.polySplitB P k` (the part of `P` containing `x k`,
with `x k` removed) under every hybrid distribution. It combines the Lindeberg telescoping bound
`TwoVarInvariance.abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup_simplified`
with the per-step estimate (via Hölder's inequality)
`TwoVarInvariance.RhsBound.CubeGaussian.stepSup_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound_holder`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace TwoVarInvariance
open Boolean

/-- Two-variable invariance for the product test `ψ(P) · χ(L)`, with `L = (∑ i, x i)/√n`: if
`∫ |polySplitB P k|³ ≤ C k` (with `C k ≥ 0`) under every hybrid distribution in which the
coordinates in a set `s ∌ k` are Gaussian and the others are standardized `p0`-biased bits, then
the Gaussian and `p0`-biased cube means of `ψ(P) · χ(L)` differ by at most
`(1/6) ∑ₖ (Mψ Aχ0 C k + 3 Aψ2 Aχ1 n^{-1/2} (C k)^{2/3} + 3 Aψ1 Aχ2 n^{-1} (C k)^{1/3}
+ Aψ0 Mχ n^{-3/2}) (1/√(p0(1-p0)) + 3)`. Here `Aψj`, `Aχj` (`j ≤ 2`) bound the `j`-th derivatives
of `ψ`, `χ` and `Mψ`, `Mχ` their third derivatives. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_of_polySplitBThirdMomentBound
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
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ)
    (C : Fin n → ℝ)
    (hC :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        (∫ ω : CubeGaussian.Ω n,
            (|Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n)
                    (CubeGaussian.X n p0)
                    (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
            ∂(CubeGaussian.μΩ (n := n) p0))
          ≤ C k)
    (hC_nonneg : ∀ k : Fin n, 0 ≤ C k) :
  |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψ (poly1.eval z) * χ ((CutoffMassCube.linearSumPoly n).eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => CubeGaussian.stdBool p0 (x i))) *
            χ ((CutoffMassCube.linearSumPoly n).eval (fun i => CubeGaussian.stdBool p0 (x i))))|
      ≤
      (1 / 6 : ℝ) *
        ∑ k : Fin n,
          (((Mψ * Aχ0) * (C k) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
  classical
  -- Nonnegativity of the bound-constants follows from the absolute-value hypotheses.
  have hAψ0 : 0 ≤ Aψ0 := by
    have := le_trans (abs_nonneg (ψ 0)) (hψ0 0)
    exact this
  have hAψ1 : 0 ≤ Aψ1 := by
    have := le_trans (abs_nonneg (deriv ψ 0)) (hψ1 0)
    exact this
  have hAψ2 : 0 ≤ Aψ2 := by
    have := le_trans (abs_nonneg (iteratedDeriv 2 ψ 0)) (hψ2 0)
    exact this
  have hMψ : 0 ≤ Mψ := by
    have := le_trans (abs_nonneg (iteratedDeriv 3 ψ 0)) (hψ3 0)
    exact this
  have hAχ0 : 0 ≤ Aχ0 := by
    have := le_trans (abs_nonneg (χ 0)) (hχ0 0)
    exact this
  have hAχ1 : 0 ≤ Aχ1 := by
    have := le_trans (abs_nonneg (deriv χ 0)) (hχ1 0)
    exact this
  have hAχ2 : 0 ≤ Aχ2 := by
    have := le_trans (abs_nonneg (iteratedDeriv 2 χ 0)) (hχ2 0)
    exact this
  have hMχ : 0 ≤ Mχ := by
    have := le_trans (abs_nonneg (iteratedDeriv 3 χ 0)) (hχ3 0)
    exact this

  have hraw :=
    abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_stepSup_simplified
      (poly1 := poly1) (p0 := p0) hp0 hp1
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)

  refine le_trans hraw ?_
  -- Bound each `stepSup` term using the analytic reduction.
  have hterm :
      ∀ k : Fin n,
        LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (1 / 6 : ℝ) *
                ∫ ω,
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
                    ((|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^
                          (3 : ℕ)) +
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
    intro k
    exact
      RhsBound.CubeGaussian.stepSup_integral_prod_linearSumPoly_le_of_polySplitBThirdMomentBound_holder
        (n := n) (p0 := p0) (k := k)
        hp0 hp1 (poly1 := poly1)
        (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
        (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
        (C := C) (hC := hC) (hC_nonneg := hC_nonneg)
        (hAψ0 := hAψ0) (hAψ1 := hAψ1) (hAψ2 := hAψ2) (hMψ := hMψ)
        (hAχ0 := hAχ0) (hAχ1 := hAχ1) (hAχ2 := hAχ2) (hMχ := hMχ)

  have hsum :
      (∑ k : Fin n,
          LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (1 / 6 : ℝ) *
                ∫ ω,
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
                    ((|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^
                          (3 : ℕ)) +
                      (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
                        (3 : ℕ)))
                  ∂(CubeGaussian.μΩ (n := n) p0))
            k)
        ≤
        ∑ k : Fin n,
          (1 / 6 : ℝ) *
            (((Mψ * Aχ0) * (C k) +
                  (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) ^ ((2 : ℝ) / 3)) +
                (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) ^ ((1 : ℝ) / 3)) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
              ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact hterm k

  -- Factor out the constant `1/6`.
  have :
      (∑ k : Fin n,
          (1 / 6 : ℝ) *
            (((Mψ * Aχ0) * (C k) +
                  (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) ^ ((2 : ℝ) / 3)) +
                (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) ^ ((1 : ℝ) / 3)) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
              ((1 / Real.sqrt (p0 * (1 - p0))) + 3)))
        =
        (1 / 6 : ℝ) *
          ∑ k : Fin n,
            (((Mψ * Aχ0) * (C k) +
                  (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) ^ ((2 : ℝ) / 3)) +
                (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) ^ ((1 : ℝ) / 3)) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
              ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
    simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

  calc
    (∑ k : Fin n,
        LindebergTelescope.stepSup (n := n)
          (fun s k =>
            (1 / 6 : ℝ) *
              ∫ ω,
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
                  ((|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s k ω| ^
                        (3 : ℕ)) +
                    (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (insert k s) k ω| ^
                      (3 : ℕ)))
                ∂(CubeGaussian.μΩ (n := n) p0))
          k)
      ≤
      (1 / 6 : ℝ) *
        ∑ k : Fin n,
          (((Mψ * Aχ0) * (C k) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| * ((C k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * ((C k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
        exact le_trans hsum (le_of_eq this)

end TwoVarInvariance

end

end

end Invariance.FKMW
