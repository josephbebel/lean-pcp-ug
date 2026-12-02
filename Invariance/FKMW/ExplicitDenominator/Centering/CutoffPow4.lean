import Invariance.FKMW.ExplicitDenominator.Centering.Core
import Invariance.FKMW.ExplicitDenominator.Centering.Helpers
import Invariance.FKMW.ExplicitDenominator.ParameterChoiceCutoffPow4
open Finset

/-!
# Explicit-`Ed` invariance bound: centering, finer cutoff mollification

The centering step of `Invariance.FKMW.ExplicitDenominator.Centering.Basic` (replace `f` by
`f - avg f` and translate `ψ`), for the variant with cutoff smoothing index
`kChi := kFromSigmaPow4 σ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- The explicit-`Ed` invariance bound for an arbitrary slice function `f`, with cutoff smoothing
index `kFromSigmaPow4 σ`: the error is
`mixture + (En + C √(gaussianMeanP ((f̃ - avg f)²)) · D) / (σ/32)`, where
`En = EnBound_prod_triBump_chooseM_cutoffPow4` of the centered function `f - avg f` and
`D = 27 (A/√n) x³ + 2 (1/σ)(1/x)`, `x = xDenOf n σ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_centered_cutoffPow4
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
        EnBound_prod_triBump_chooseM_cutoffPow4 n r p (fun S => f S - avg f) d τslice σ
          ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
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
  have : Nonempty (Slice n r) := centeredSlice_nonempty hrn
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
  have hsetup :=
    centered_explicit_prereqs (f := f) (d := d) (hdeg := hdeg) (p := p)
      (hn_pos := hn_pos) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar) (τslice := τslice) (h_low_influence := h_low_influence)
  dsimp [f0, ψμ] at hsetup
  rcases hsetup with ⟨hψμ_lip, hVar0, h_low_influence0, hdeg0⟩
  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_cutoffPow4
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f0)
        (d := d) (hd := by simpa [harmonicExtensionDegree] using hd)
        (hdeg := hdeg0)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψμ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψμ_lip)
        (hVar := hVar0)
        (τslice := τslice)
        (h_low_influence := h_low_influence0)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
        (hMass_large := hMass_large)
    with ⟨En, hEn, hbound⟩

  refine ⟨En, ?_, ?_⟩
  · exact centered_En_chooseM_rewrite_cutoffPow4 (f := f) (p := p) (d := d) (τslice := τslice)
      (σ := σ) (C := C) (hC_pos := hC_pos) (En := En) hEn
  ·
    exact
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_centered_core
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (ψ := ψ) (C := C)
        (σ := σ)
        (EnBoundCentered := En)
        hbound

end

end

end

end Invariance.FKMW
