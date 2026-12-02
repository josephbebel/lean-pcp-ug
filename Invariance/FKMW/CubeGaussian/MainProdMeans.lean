import Invariance.FKMW.CubeGaussian.MainProd
import Invariance.FKMW.CubeGaussian.Bridge
import Invariance.FKMW.CubeGaussian.Telescoped
open Finset

/-!
# Cube → Gaussian invariance for product tests, in `cubeMeanP`/`gaussianMean` form

This file restates
`CubeGaussian.abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup_singleSwap_prod`
by identifying the `replaceOn ∅` and `replaceOn univ` endpoints with:

* `cubeMeanP n p` of the standardized-Bernoulli evaluation `i ↦ stdBool p (x i)`,
* `gaussianMean n` of the Gaussian evaluation `i ↦ z i`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-- Cube → Gaussian invariance for product test functions, for `0 < p0 < 1` and `C³` functions
`ψ, χ` with the stated derivative bounds: `|E_G[ψ(poly1) χ(poly2)] - E_{x∼μ_p0}[ψ(poly1(stdBool x))
χ(poly2(stdBool x))]|` is at most the right-hand side of
`abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup_singleSwap_prod`. -/
theorem abs_gaussianMean_sub_cubeMeanP_eval_stdBool_mul_eval_stdBool_le_sum_stepSup_singleSwap_prod
    (poly1 poly2 : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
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
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ (poly1.eval z) * χ (poly2.eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => stdBool p0 (x i))) * χ (poly2.eval (fun i => stdBool p0 (x i))))| ≤
      ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (1 / 6 : ℝ) *
                ∫ ω,
                  ((Mψ * Aχ0) *
                      (|Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
                    (3 * Aψ2 * Aχ1) *
                        (|Lindeberg.polySplitB poly1 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                          |Lindeberg.polySplitB poly2 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
                    (3 * Aψ1 * Aχ2) *
                        |Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                          (|Lindeberg.polySplitB poly2 k (fun i =>
                                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
                    (Aψ0 * Mχ) *
                      (|Lindeberg.polySplitB poly2 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
                    ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                      (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
                  ∂(μΩ (n := n) p0))
            k := by
  classical
  have hcore :=
    CubeGaussian.abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup_singleSwap_prod
      (n := n) (poly1 := poly1) (poly2 := poly2) (p0 := p0) hp0 hp1
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)
  -- Identify the endpoints.
  have hempty :
      (∫ ω,
            ψ (poly1.eval (fun i => X n p0 i ω)) * χ (poly2.eval (fun i => X n p0 i ω))
          ∂(μΩ (n := n) p0)) =
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => stdBool p0 (x i))) * χ (poly2.eval (fun i => stdBool p0 (x i)))) := by
    -- Map to the Bool cube.
    have hproj :=
      integral_comp_projBool_eq_cubeMeanP (n := n) (p := p0) (hp0 := hp0.le) (hp1 := hp1.le)
        (g := fun x : Fin n → Bool =>
          ψ (poly1.eval (fun i => stdBool p0 (x i))) * χ (poly2.eval (fun i => stdBool p0 (x i))))
    have hx :
        (fun ω : Ω n =>
            ψ (poly1.eval (fun i => X n p0 i ω)) * χ (poly2.eval (fun i => X n p0 i ω))) =
          fun ω : Ω n =>
            (fun x : Fin n → Bool =>
                ψ (poly1.eval (fun i => stdBool p0 (x i))) * χ (poly2.eval (fun i => stdBool p0 (x i))))
              (projBool n ω) := by
      funext ω
      simp [projBool, X]
    simpa [μΩ, hx] using hproj
  have huniv :
      (∫ ω,
            ψ (poly1.eval (fun i => Y n i ω)) * χ (poly2.eval (fun i => Y n i ω))
          ∂(μΩ (n := n) p0)) =
        Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ (poly1.eval z) * χ (poly2.eval z)) := by
    -- Map to Gaussian product space along `projGauss`.
    have hproj :=
      integral_comp_projGauss_eq_gaussianMean (n := n) (p := p0) (hp0 := hp0.le) (hp1 := hp1.le)
        (F := fun z : Fin n → ℝ => ψ (poly1.eval z) * χ (poly2.eval z))
        (hF := by
          have hψmeas : Measurable ψ := hψ.continuous.measurable
          have hχmeas : Measurable χ := hχ.continuous.measurable
          exact (hψmeas.comp (MultilinearPoly.measurable_eval (p := poly1))).mul
            (hχmeas.comp (MultilinearPoly.measurable_eval (p := poly2))))
    have hy :
        (fun ω : Ω n =>
            ψ (poly1.eval (fun i => Y n i ω)) * χ (poly2.eval (fun i => Y n i ω))) =
          fun ω : Ω n =>
            (fun z : Fin n → ℝ => ψ (poly1.eval z) * χ (poly2.eval z)) (projGauss n ω) := by
      funext ω
      rfl
    simpa [μΩ, hy] using hproj
  -- Rewrite the endpoints of `hcore` and swap the difference.
  simpa [huniv, hempty, LindebergTelescope.replaceOn, abs_sub_comm] using hcore

end CubeGaussian

end

end Invariance.FKMW
