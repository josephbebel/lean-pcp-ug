import Invariance.FKMW.ParameterChoice.Endgame
import Invariance.FKMW.Centering.NoEdHelpers
import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Sigma.Expressions
import Slice.Harmonic.Gaussian.Measure
open Finset

/-!
# Slice-versus-Gaussian bound for centered functions

The bound on `|E_gauss ψ(f) - E_slice ψ(f)|` for a Lipschitz test function `ψ`, with the moment
term expressed through `f - avg f`: replace `f` by `CenteredSlice.centered f` and `ψ` by
`CenteredSlice.translateByAvg f ψ`, which changes neither side. This is the normalization
`avg f = 0` made without loss of generality in the invariance principle of
Filmus–Kindler–Mossel–Wimmer.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Slice-versus-Gaussian bound for a `C`-Lipschitz test function `ψ` and a slice function `f` of
degree at most `d`, variance at most `1` and slice influences at most `τslice`:
`|E_gauss ψ(f) - E_slice ψ(f)| ≤ sigmaFirstTerm + En / (σ/32) + sigmaCenteredMomentTerm`, where the
last term is `C` times the root second moment of the harmonic extension of `f - avg f`.
It follows by applying
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd'`
to the centered function. The statement places no constraint on `En`, so the existential holds
for any sufficiently large `En`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd_centered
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
              pLikeKernelConst p *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (M : ℝ) (hM : 0 < M) :
    ∃ En : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        sigmaFirstTerm n p d σ C +
          (En / (σ / 32)) +
          sigmaCenteredMomentTerm n r p f C := by
  classical
  have : Nonempty (Slice n r) := centeredSlice_nonempty hrn
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ

  have hsetup :=
    centered_noEd_prereqs (f := f) (p := p) (hn_pos := hn_pos)
      (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar) (τslice := τslice) (h_low_influence := h_low_influence)
  dsimp [f0, ψμ] at hsetup
  rcases hsetup with ⟨hψμ_lip, hVar0, h_low_influence0, _hr_pos, _hr_lt_n⟩

  -- Apply the bound for general `f` to the centered function and the translated test function.
  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd'
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f0)
        (d := d) (hd := by simpa [harmonicExtensionDegree] using hd)
        (hdeg := degreeProj_vanish_of_centered_probRatio
          (f := f) (d := d) (hdeg := hdeg) (p := p)
          (hn_pos := hn_pos) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one))
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψμ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψμ_lip)
        (hVar := hVar0)
        (τslice := τslice) (h_low_influence := h_low_influence0)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
        (hMass_large := hMass_large)
        (M := M) (hM := hM)
    with ⟨En, hbound⟩

  refine ⟨En, ?_⟩
  exact centered_noEd_rewrite (hrn := hrn) (f := f) (p := p) (ψ := ψ)
    (C := C) (σ := σ) (d := d) (En := En) hbound

end

section
open Slice Probability

/-- The same bound as
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd_centered`,
without the auxiliary parameter `M`, derived from the corresponding `_chooseM` bound for general
`f`. As there, `En` is unconstrained by the statement. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd_centered_chooseM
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
              pLikeKernelConst p *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    ∃ En : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        sigmaFirstTerm n p d σ C +
          (En / (σ / 32)) +
          sigmaCenteredMomentTerm n r p f C := by
  classical
  have : Nonempty (Slice n r) := centeredSlice_nonempty hrn
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ

  have hsetup :=
    centered_noEd_prereqs (f := f) (p := p) (hn_pos := hn_pos)
      (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar) (τslice := τslice) (h_low_influence := h_low_influence)
  dsimp [f0, ψμ] at hsetup
  rcases hsetup with ⟨hψμ_lip, hVar0, h_low_influence0, _hr_pos, _hr_lt_n⟩

  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd'_chooseM
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f0)
        (d := d) (hd := by simpa [harmonicExtensionDegree] using hd)
        (hdeg := degreeProj_vanish_of_centered_probRatio
          (f := f) (d := d) (hdeg := hdeg) (p := p)
          (hn_pos := hn_pos) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one))
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψμ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψμ_lip)
        (hVar := hVar0)
        (τslice := τslice) (h_low_influence := h_low_influence0)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
        (hMass_large := hMass_large)
    with ⟨En, hbound⟩

  refine ⟨En, ?_⟩
  exact centered_noEd_rewrite (hrn := hrn) (f := f) (p := p) (ψ := ψ)
    (C := C) (σ := σ) (d := d) (En := En) hbound

end

end

end

end Invariance.FKMW
