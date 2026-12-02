import Invariance.FKMW.TwoVariable.ThirdMomentSup
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
open Finset

/-!
# Smooth two-variable invariance for harmonic extensions

This file specializes the smooth two-variable invariance bound
(`TwoVarInvariance.abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSupPoly`)
to the polynomial `scaleByCard (√(p(1-p))) (toMultilinearPoly (harmonicExtension f))` coming
from a function `f` on the slice, as in the proof of the invariance principle of
Filmus–Kindler–Mossel–Wimmer. With this choice the cube endpoint is `harmonicExtensionBool f`
and the Gaussian endpoint is `harmonicExtension f` evaluated at `√(p(1-p)) z` for a standard
Gaussian `z`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace TwoVarInvariance
open Slice Boolean

open CutoffMassCube

namespace RhsBound

namespace CubeGaussian

variable {n r : ℕ} [DecidableEq (Fin n)]
variable {p0 : ℝ}

lemma polySplitBThirdMomentSupPoly_eq_polySplitBThirdMomentSup
      (f : Slice n r → ℝ) (p0 : ℝ) (k : Fin n) :
    RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly
        (n := n)
        (poly1 :=
          MultilinearPoly.scaleByCard (Real.sqrt (p0 * (1 - p0)))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)))
        p0 k
      =
      Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k := by
  classical
  -- Both sides unfold to the same `Finset.sup'`; `polySplitBThirdMomentSup` fixes the polynomial
  -- to the scaled harmonic extension of `f`.
  unfold RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly
  unfold Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup
  -- The only remaining definitional mismatch is the `Nonempty` witness proof (proof-irrelevant).
  congr

end CubeGaussian

end RhsBound

/-- The smooth two-variable invariance bound for `f : Slice n r → ℝ`: for `C³` functions `ψ, χ`
whose derivatives of order `j ≤ 2` are bounded by `Aψj`, `Aχj` and third derivatives by `Mψ`, `Mχ`,
the Gaussian mean of `ψ(Hf(√(p0(1-p0)) z)) · χ(L z)` and the `p0`-biased cube mean of
`ψ(harmonicExtensionBool f x) · χ(L(stdBool x))`, with `L = (∑ i, x i)/√n`, differ by at most
`(1/6) ∑ₖ (Mψ Aχ0 Bₖ + 3 Aψ2 Aχ1 n^{-1/2} Bₖ^{2/3} + 3 Aψ1 Aχ2 n^{-1} Bₖ^{1/3}
+ Aψ0 Mχ n^{-3/2}) (1/√(p0(1-p0)) + 3)`, where `Bₖ = polySplitBThirdMomentSup f p0 k`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSup
    (f : Slice n r → ℝ) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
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
        ∑ k : Fin n,
          (((Mψ * Aχ0) * (Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((2 : ℝ) / 3)) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k) ^ ((1 : ℝ) / 3)) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
  classical
  set σ : ℝ := Real.sqrt (p0 * (1 - p0))
  let poly1 : MultilinearPoly n :=
    MultilinearPoly.scaleByCard σ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))

  -- Start from the abstract polynomial bound.
  have hmain :=
    abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSupPoly
      (poly1 := poly1) (p0 := p0) hp0 hp1
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)

  -- Rewrite the cube and Gaussian endpoints.
  have hcube :
      (fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) *
            χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))
        =
      (fun x : Fin n → Bool =>
          ψ (harmonicExtensionBool (n := n) (r := r) f x) *
            χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))) := by
    funext x
    have hpoly :
        poly1.eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)) =
          harmonicExtensionBool (n := n) (r := r) f x := by
      simpa [poly1, σ] using
        (Invariance.FKMW.CubeGaussian.scaled_harmonicExtension_eval_stdBool_eq_harmonicExtensionBool
          (n := n) (r := r) (f := f) (p := p0) hp0 hp1 x)
    simp [hpoly]

  have hgauss :
      (fun z : Fin n → ℝ =>
          ψ (poly1.eval z) * χ ((linearSumPoly n).eval z))
        =
      (fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => σ * z i)) *
            χ ((linearSumPoly n).eval z)) := by
    funext z
    -- `eval (scaleByCard σ q) z = q.eval (σ*z)` and `q.eval = harmonicExtension` for the
    -- harmonic extension polynomial.
    have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
      (harmonicExtension_spec f).multilinear
    have heval :
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval (fun i => σ * z i) =
          harmonicExtension (n := n) (r := r) f (fun i => σ * z i) :=
      toMultilinearPoly_eval_eq_of_multilinear (n := n) hf_multi _
    have hscale :
        poly1.eval z =
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)).eval (fun i => σ * z i) := by
      simpa [poly1] using
        (MultilinearPoly.eval_scaleByCard (n := n) (c := σ)
          (p := toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)) (x := z))
    simp [hscale, heval, σ]

  -- Rewrite the RHS `polySplitBThirdMomentSupPoly` in terms of the canonical `polySplitBThirdMomentSup`.
  have hsup :
      (fun k : Fin n => RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly (n := n) poly1 p0 k)
        =
      fun k : Fin n => Invariance.FKMW.CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p0 k := by
    funext k
    simpa [poly1, σ] using
      (RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly_eq_polySplitBThirdMomentSup
        (n := n) (r := r) (f := f) (p0 := p0) k)

  simpa [hcube, hgauss, hsup, σ, poly1] using hmain

end TwoVarInvariance

end

end

end Invariance.FKMW
