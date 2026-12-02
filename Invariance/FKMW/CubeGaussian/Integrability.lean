import Invariance.FKMW.CubeGaussian.Bridge
import Invariance.FKMW.CubeGaussian.IntegrabilityCore
open Finset

/-!
# Smooth cube → Gaussian telescope with bounded derivatives

`cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped_of_bounded` states the
Lindeberg cube-to-Gaussian inequality for a `C³` test function `ψ` with `|ψ'''| ≤ M` and bounded
`ψ`, `ψ'`, `ψ''`, with no separate integrability hypotheses. It has the same statement as
`CubeGaussian.cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped` and is proved by
applying it.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean Slice

variable {n : ℕ} [DecidableEq (Fin n)]

/-! ### Cube → Gaussian bound from bounded derivatives -/

/-- Cube-to-Gaussian comparison for `ψ` of class `C³` with `|ψ'''| ≤ M` and bounded `ψ`, `ψ'`,
`ψ''`: `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|` is at most the sum over coordinates `k` of the largest
Lindeberg error `(M/6) ∫ |polySplitB q k|³ (|Z_k|³ + |Z'_k|³)` over the hybrid steps, where `q` is the scaled multilinear
polynomial of the harmonic extension and `Z`, `Z'` are the hybrid inputs before and after
replacing coordinate `k`. -/
theorem cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped_of_bounded
    {r : ℕ} (f : Slice n r → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (A0 A1 A2 : ℝ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB
                        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p))
            k := by
  classical
  have hp0' : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := le_of_lt hp1
  -- Measurability of `ψ` and its derivatives.
  have hψ_meas : Measurable ψ := hψ.continuous.measurable
  have hderiv_meas : Measurable (deriv ψ) := by
    have hcont : Continuous (deriv ψ) := hψ.continuous_deriv (by
      norm_num)
    exact hcont.measurable
  have hderiv2_meas : Measurable (iteratedDeriv 2 ψ) := by
    have hcont : Continuous (iteratedDeriv 2 ψ) :=
      hψ.continuous_iteratedDeriv 2 (by norm_num)
    exact hcont.measurable

  let q : MultilinearPoly n :=
    MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))

  exact
    (CubeGaussian.cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped (n := n) (r := r)
      (f := f) (p := p) hp0 hp1 (hψ := hψ) (M := M) (hM := hM)
      (A0 := A0) (A1 := A1) (A2 := A2)
      (hψ_bdd := hψ_bdd) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd))


end CubeGaussian

end

end Invariance.FKMW
