import Invariance.FKMW.ExplicitDenominator.ParameterChoiceCore
import Invariance.FKMW.ExplicitDenominator.ChooseKDen.CutoffPow4
open Finset

/-!
# Explicit denominator, `kFromSigmaPow4` cutoff: bounding the Gaussian mean term

This file proves the invariance error bound for the explicit-denominator estimate with the
truncation index `kChi := kFromSigmaPow4 σ`, after `M` and `kDen` have been chosen: the remaining
Gaussian mean term `|gaussianMeanP n p (centeredAtZero ψ (harmonicExtension f))|` is bounded by
`C * sqrt (E[(harmonicExtension f)^2])`, giving a bound on
`|gaussianMeanP n p (ψ ∘ harmonicExtension f) - sliceAvgBool n r (ψ ∘ harmonicExtensionBool f)|`.

It is the `kFromSigmaPow4` counterpart of `Invariance.FKMW.ExplicitDenominator.ParameterChoice`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Invariance bound for a `C`-Lipschitz `ψ` and a degree-`d` slice function `f` with variance at
most `1` and slice influences at most `τslice`, using the `kFromSigmaPow4 σ` cutoff: the
difference between the Gaussian and slice means of `ψ ∘ f` is at most the explicit expression
in `σ`, `En = EnBound_prod_triBump_chooseM_cutoffPow4 …` and `C * sqrt (E[f^2])`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_cutoffPow4
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM_cutoffPow4 n r p f d τslice σ ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              (C *
                  Real.sqrt (gaussianMeanP n p (fun x =>
                    (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ)))) *
                ((27 : ℝ) *
                    (((∫ t : ℝ,
                          |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                      ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                      (xDenOf n σ) ^ (3 : ℕ) +
                  2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)))) /
            (σ / 32) := by
  classical
  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_cutoffPow4
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
        (hVar := hVar)
        (τslice := τslice) (h_low_influence := h_low_influence)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
        (hMass_large := hMass_large)
    with ⟨En, hEn, hbound⟩
  refine ⟨En, hEn, ?_⟩
  exact
    abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_core
      (n := n) (r := r) (hn_pos := hn_pos)
      (f := f)
      (d := d)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (σ := σ) (hσ_pos := hσ_pos)
      (EnBoundCentered := En)
      hbound

end

end

end

end Invariance.FKMW
