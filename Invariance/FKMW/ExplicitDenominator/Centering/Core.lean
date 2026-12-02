import Invariance.FKMW.ExplicitDenominator.ParameterChoiceCore
import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Sigma.Expressions

/-!
# Explicit-`Ed` invariance bound: transferring the centered bound

The centering step of `Invariance.FKMW.ExplicitDenominator.Centering.Basic`: a bound for the
centered function `f - avg f` and the translated test function `translateByAvg f ψ` is
transferred back to `f` and `ψ`, with the Gaussian second moment of `harmonicExtension f - avg f`
in the error term.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- A slice-versus-Gaussian bound for the centered function `CenteredSlice.centered f` and the
translated test function `CenteredSlice.translateByAvg f ψ` gives the same bound for `f` and `ψ`;
the Gaussian second moment of the harmonic extension of the centered function becomes that of
`f̃ - avg f`, with `f̃` the harmonic extension of `f`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_centered_core
    {n r : ℕ}
    [Nonempty (Slice n r)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ)
    (σ : ℝ)
    (EnBoundCentered : ℝ)
    (hbase :
      |gaussianMeanP n p (fun x =>
          CenteredSlice.translateByAvg f ψ
            (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x)) -
          sliceAvgBool n r (fun x =>
            CenteredSlice.translateByAvg f ψ
              (harmonicExtensionBool (n := n) (r := r) (CenteredSlice.centered f) x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (EnBoundCentered +
              (C *
                  Real.sqrt (gaussianMeanP n p (fun x =>
                    (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x) ^ (2 : ℕ)))) *
                ((27 : ℝ) *
                    (((∫ t : ℝ,
                          |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                      ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                      (xDenOf n σ) ^ (3 : ℕ) +
                  2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)))) /
            (σ / 32)) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      σ * StandardizedWeight.s n p *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
        (EnBoundCentered +
            (C *
                Real.sqrt (gaussianMeanP n p (fun x =>
                  (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
              ((27 : ℝ) *
                  (((∫ t : ℝ,
                        |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                    ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                    (xDenOf n σ) ^ (3 : ℕ) +
                2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)))) /
          (σ / 32) := by
  classical
  let μ : ℝ := avg f
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
  have hr_pos : 0 < r := by
    exact Invariance.FKMW.CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
  have hr_lt_n : r < n := by
    exact Invariance.FKMW.CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r) hn_pos hp hp_lt_one
  have hdeg' : ∀ s : ℕ, d < s → @degreeProj n r (instDecidableEqFin n) s f = 0 := by
    intro s hs
    simpa using hdeg s hs
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
    simpa [f0] using
      (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
        (hr := hr_pos) (hrn := hr_lt_n) (hdeg := hdeg'))
  have hhe0 :
      harmonicExtension (n := n) (r := r) f0 =
        fun x => harmonicExtension (n := n) (r := r) f x - μ := by
    simpa [f0, μ] using
      (CenteredSlice.harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f))
  have hheb0 :
      harmonicExtensionBool (n := n) (r := r) f0 =
        fun x => harmonicExtensionBool (n := n) (r := r) f x - μ := by
    simpa [f0, μ] using
      (CenteredSlice.harmonicExtensionBool_centered_eq_sub_avg (hrn := hrn) (f := f))
  have hL_gauss :
      gaussianMeanP n p (fun x => ψμ (harmonicExtension (n := n) (r := r) f0 x)) =
        gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) := by
    simpa [f0, ψμ, μ] using
      (CenteredSlice.gaussianMeanP_translate_centered_eq (hrn := hrn) (p := p) (f := f) (ψ := ψ))
  have hL_slice :
      sliceAvgBool n r (fun x => ψμ (harmonicExtensionBool (n := n) (r := r) f0 x)) =
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
    simpa [f0, ψμ, μ] using
      (CenteredSlice.sliceAvgBool_translate_centered_eq (hrn := hrn) (f := f) (ψ := ψ))
  have hmoment :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ (2 : ℕ)) =
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
    simpa [f0] using
      (CenteredSlice.gaussianCenteredSecondMoment_eq (hrn := hrn) (p := p) (f := f))
  simpa [f0, ψμ, μ, hL_gauss, hL_slice, hmoment] using hbase

end

end

end

end Invariance.FKMW
