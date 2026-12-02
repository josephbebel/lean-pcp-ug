import Invariance.FKMW.ExplicitDenominator.Centering.Core
import Invariance.FKMW.ExplicitDenominator.Centering.Helpers
import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.ExplicitDenominator.ParameterChoice
import Invariance.FKMW.Sigma.Expressions
open Finset

/-!
# Explicit-`Ed` invariance bound: centering

A step of the final estimate in the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer: `f` is replaced by `f - avg f` (and `ψ` translated accordingly),
which removes the dependence on `avg f`, as in the paper's normalization `E f = 0` without loss of
generality. The result is stated with the right-hand side `sigmaEndgameRhs`.

This is the explicit-`Ed` analogue of `Invariance.FKMW.Centering.Endgame`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- The explicit-`Ed` invariance bound for an arbitrary (not necessarily centered) slice function
`f`: the slice average and the `𝒢_p` Gaussian expectation of `ψ ∘ f` differ by at most
`sigmaEndgameRhs n r p d σ C En A f`, where `En` is the optimized numerator error
`EnBound_prod_triBump_chooseM` of the centered function `f - avg f` and
`A = (I₃/6) · pLikeKernelConst p`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_centered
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
      En = EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice σ ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let A : ℝ :=
          ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
            pLikeKernelConst p
        sigmaEndgameRhs n r p d σ C En A f := by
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
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound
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
  · exact centered_En_chooseM_rewrite (f := f) (p := p) (d := d) (τslice := τslice)
      (σ := σ) (C := C) (hC_pos := hC_pos) (En := En) hEn
  ·
    have hbound0 :=
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_centered_core
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (ψ := ψ) (C := C)
        (σ := σ)
        (EnBoundCentered := En)
        hbound
    have hσ32_pos : 0 < σ / 32 := sigma_div_32_pos hσ_pos
    have hσ32_ne : (σ / 32 : ℝ) ≠ 0 := ne_of_gt hσ32_pos
    set X : ℝ :=
      sigmaCenteredMomentTerm n r p f C *
        sigmaDenomFactor n σ
          (((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
            pLikeKernelConst p)
    have hraw :
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          sigmaFirstTerm n p d σ C +
            (En + X) / (σ / 32) := by
      simpa [sigmaFirstTerm, sigmaCenteredMomentTerm,
        sigmaDenomFactor, sigmaDenomBase, gaussianCenteredSecondMoment, pLikeKernelConst,
        plikeVarianceFactor, X, add_assoc, mul_assoc, mul_left_comm, mul_comm] using hbound0
    have hrhs :
        sigmaFirstTerm n p d σ C + (En + X) / (σ / 32) =
          sigmaFirstTerm n p d σ C + En / (σ / 32) + X / (σ / 32) := by
      field_simp [hσ32_ne]
      ring
    have hbound' :
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          sigmaFirstTerm n p d σ C +
            En / (σ / 32) +
            X / (σ / 32) := by
      convert hraw using 1
      symm
      exact hrhs
    simpa [sigmaEndgameRhs, sigmaCenteredMomentTerm, sigmaDenomFactor, sigmaDenomBase,
      gaussianCenteredSecondMoment, pLikeKernelConst, X, add_assoc, mul_assoc,
      mul_left_comm, mul_comm] using hbound'

end

end

end

end Invariance.FKMW
