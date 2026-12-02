import Invariance.FKMW.TwoVariable.Concrete
open Finset

/-!
# Two-variable invariance with the maximal hybrid third moment

This file defines `RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly poly1 p0 k`, the maximum over
hybrid sets `s ∌ k` of `∫ |polySplitB poly1 k|³`, and substitutes it for the bound `C k` in
`abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_of_polySplitBThirdMomentBound`, which
removes that theorem's moment hypothesis
(`abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSupPoly`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace TwoVarInvariance
open Boolean

namespace RhsBound

namespace CubeGaussian

variable {n : ℕ} {p0 : ℝ}

/-- The maximum, over hybrid sets `s` with `k ∉ s`, of the third absolute moment
`∫ |polySplitB poly1 k|³` when the coordinates in `s` are Gaussian and the others are
standardized `p0`-biased bits. -/
noncomputable def polySplitBThirdMomentSupPoly (poly1 : MultilinearPoly n) (p0 : ℝ) (k : Fin n) : ℝ :=
  Finset.sup'
    ((Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)))
    (by
      refine ⟨∅, ?_⟩
      simp)
    (fun s =>
      ∫ ω : CubeGaussian.Ω n,
        (|Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
        ∂(CubeGaussian.μΩ (n := n) p0))

lemma le_polySplitBThirdMomentSupPoly
    (poly1 : MultilinearPoly n) (p0 : ℝ) (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (∫ ω : CubeGaussian.Ω n,
        (|Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
        ∂(CubeGaussian.μΩ (n := n) p0))
      ≤ polySplitBThirdMomentSupPoly (n := n) poly1 p0 k := by
  classical
  unfold polySplitBThirdMomentSupPoly
  refine
    Finset.le_sup'
      (s := (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)))
      (f := fun s =>
        ∫ ω : CubeGaussian.Ω n,
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
          ∂(CubeGaussian.μΩ (n := n) p0))
      ?_
  simp [hk]

lemma polySplitBThirdMomentSupPoly_nonneg (poly1 : MultilinearPoly n) (p0 : ℝ) (k : Fin n) :
    0 ≤ polySplitBThirdMomentSupPoly (n := n) poly1 p0 k := by
  classical
  unfold polySplitBThirdMomentSupPoly
  -- Use the witness `s = ∅` and the fact that the integral of a nonnegative function is nonnegative.
  have hs0 :
      (∅ : Finset (Fin n)) ∈ (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)) := by
    simp
  have hInt_nonneg :
      0 ≤
        (∫ ω : CubeGaussian.Ω n,
            (|Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (∅ : Finset (Fin n)) i ω)| ^
                (3 : ℕ))
            ∂(CubeGaussian.μΩ (n := n) p0)) := by
    refine integral_nonneg ?_
    intro ω
    exact pow_nonneg (abs_nonneg _) _
  -- `sup'` is ≥ the value at `∅`.
  have hle :
      (∫ ω : CubeGaussian.Ω n,
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) (∅ : Finset (Fin n)) i ω)| ^
              (3 : ℕ))
          ∂(CubeGaussian.μΩ (n := n) p0))
        ≤
        Finset.sup'
          (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s))
          (by
            refine ⟨∅, ?_⟩
            simp)
          (fun s =>
            ∫ ω : CubeGaussian.Ω n,
              (|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
              ∂(CubeGaussian.μΩ (n := n) p0)) := by
    exact Finset.le_sup' (s := (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)))
      (f := fun s =>
        ∫ ω : CubeGaussian.Ω n,
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p0) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
          ∂(CubeGaussian.μΩ (n := n) p0)) hs0
  exact le_trans hInt_nonneg hle

end CubeGaussian

end RhsBound

/-- The smooth two-variable invariance bound for `ψ(P) · χ(L)`, `L = (∑ i, x i)/√n`, with no
moment hypothesis: the Gaussian and `p0`-biased cube means differ by at most
`(1/6) ∑ₖ (Mψ Aχ0 Bₖ + 3 Aψ2 Aχ1 n^{-1/2} Bₖ^{2/3} + 3 Aψ1 Aχ2 n^{-1} Bₖ^{1/3}
+ Aψ0 Mχ n^{-3/2}) (1/√(p0(1-p0)) + 3)`, where `Bₖ = polySplitBThirdMomentSupPoly P p0 k`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSupPoly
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
          ψ (poly1.eval z) * χ ((CutoffMassCube.linearSumPoly n).eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => CubeGaussian.stdBool p0 (x i))) *
            χ ((CutoffMassCube.linearSumPoly n).eval (fun i => CubeGaussian.stdBool p0 (x i))))|
      ≤
      (1 / 6 : ℝ) *
        ∑ k : Fin n,
          (((Mψ * Aχ0) * (RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly (n := n) poly1 p0 k) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  ((RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly (n := n) poly1 p0 k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly (n := n) poly1 p0 k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
  classical
  -- Apply the coordinate-sum bound with `C k := polySplitBThirdMomentSupPoly poly1 p0 k`.
  refine
    abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_of_polySplitBThirdMomentBound
      (poly1 := poly1) (p0 := p0) hp0 hp1
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)
      (C := fun k => RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly (n := n) poly1 p0 k)
      (hC := by
        intro s k hk
        exact RhsBound.CubeGaussian.le_polySplitBThirdMomentSupPoly
          (n := n) (poly1 := poly1) (p0 := p0) (s := s) (k := k) hk)
      (hC_nonneg := by
        intro k
        exact RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly_nonneg (n := n) (poly1 := poly1) (p0 := p0) (k := k))

end TwoVarInvariance

end

end

end Invariance.FKMW
