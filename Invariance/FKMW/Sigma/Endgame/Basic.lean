import Invariance.FKMW.Sigma.Endgame.Core
import Invariance.FKMW.Sigma.Endgame.Helpers
import Invariance.FKMW.Sigma.Setup
import Invariance.FKMW.ExplicitDenominator.Centering.Basic
open Finset

/-!
# The Gaussian–slice bound at the paper's cutoff width

This file specializes the explicit Gaussian–slice comparison of the proof of the invariance
theorem of Filmus–Kindler–Mossel–Wimmer to the cutoff width chosen in the paper,
`σ = sigmaPaper p d τ n = ρ_p^{d/5} (τ^{1/12} + n^{-1/24})^{2/5} / d^{1/5}`. The resulting bound
`sigmaEndgameRhs` is still explicit; turning it into the `O_p(C δ)` form of the theorem is done
using the bounds of `Invariance.FKMW.Regime.DeltaBounds`.

* `abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper` assumes `σ < 1` and the cutoff-mass
  largeness condition directly;
* `abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime` derives them from
  `τ ≤ I^{-d}`, `I^d ≤ n`, `2 ρ_p^{1/5} ≤ I^{1/60}` and
  `cutoffMassConst p · d^{7/5} ≤ n^{23/60}`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-! ### The Gaussian–slice bound at `σ = sigmaPaper` -/

/-- Let `f` be a slice function whose degree projections above `d > 0` vanish (with
`d ≤ harmonicExtensionDegree f`), with variance at most `1` and all slice influences at most
`τslice`, let `0 < p = r/n ≤ 1/2` with `n ≥ d² / (p(1-p))`, and let `ψ` be `C`-Lipschitz. If
`σ = sigmaPaper p d τslice n < 1` and the cutoff-mass condition
`64 · 130³ · berryEsseenKernelConst p 0 · σ^{-7} ≤ √n` holds, then the difference between the
Gaussian mean of `ψ` of the harmonic extension and the slice average of `ψ ∘ f` is at most
`sigmaEndgameRhs n r p d σ C En A f`, where `En = EnBound_prod_triBump_chooseM ...` for the
centered function and `A = sigmaKernelA p`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper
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
    -- The cutoff width `sigmaPaper` is defined for `0 < d`.
    (hd_pos : 0 < d)
    -- Conditions of the cutoff argument: `σ < 1` and the cutoff-mass condition.
    (hσ_lt_one :
      Invariance.FKMW.sigmaPaper p d τslice n < 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              ((Invariance.FKMW.sigmaPaper p d τslice n)⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        let A : ℝ := sigmaKernelA p
        sigmaEndgameRhs n r p d σ C En A f := by
  classical
  exact abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_sideCond_core
    (EnProp := fun En =>
      En =
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        let A : ℝ := sigmaKernelA p
        sigmaEndgameRhs n r p d σ C En A f)
    (hSigma := by
      have hσ_pos :
          0 < Invariance.FKMW.sigmaPaper p d τslice n :=
        sigmaPaper_pos_of_uniform_le (n := n) (r := r) hrn hn_pos f d p τslice hd_pos
          h_low_influence
      have hσ_le_one : Invariance.FKMW.sigmaPaper p d τslice n ≤ 1 := le_of_lt hσ_lt_one
      simpa [sigmaEndgameRhs, sigmaKernelA, berryEsseenKernelConst, sigmaFirstTerm,
        sigmaCenteredMomentTerm, sigmaDenomFactor, sigmaDenomBase, gaussianCenteredSecondMoment,
        pLikeKernelConst, plikeVarianceFactor,
        add_div, mul_assoc, mul_left_comm, mul_comm] using
        (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_centered
          (n := n) (r := r)
          (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
          (hn_large := hn_large)
          (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
          (hVar := hVar)
          (τslice := τslice) (h_low_influence := h_low_influence)
          (σ := Invariance.FKMW.sigmaPaper p d τslice n)
          (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
          (hMass_large :=
            massLarge_expanded_of_berryEsseenKernelConst
              (n := n) (p := p) (σ := Invariance.FKMW.sigmaPaper p d τslice n)
              hMass_large)))

/-! ### The conditions on `sigmaPaper` from the parameter regime -/

/-- The bound of `abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper`, with its conditions on
`σ = sigmaPaper p d τslice n` derived from `1 ≤ I`, `τslice ≤ I^{-d}`, `I^d ≤ n`,
`2 ρ_p^{1/5} ≤ I^{1/60}` (with `ρ_p = CubeGaussian.replaceOnK p`) and
`cutoffMassConst p · d^{7/5} ≤ n^{23/60}`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime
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
    (hd_pos : 0 < d)
    -- The parameter regime, used to show `sigmaPaper < 1`.
    (I : ℝ) (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τslice ≤ I ^ (-(d : ℝ)))
    (hn_ge : (I ^ (d : ℝ)) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60))
    -- A growth condition that implies the cutoff-mass condition.
    (hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60)) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        let A : ℝ := sigmaKernelA p
        sigmaEndgameRhs n r p d σ C En A f := by
  classical
  exact
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_core
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) (hd_pos := hd_pos) (p := p)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (I := I) (hI_ge_one := hI_ge_one) (hτ_le := hτ_le) (hn_ge := hn_ge)
      (hI_big := hI_big) (hnd := hnd)
      (EnProp := fun En =>
        En =
          EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
            (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
          let A : ℝ := sigmaKernelA p
          sigmaEndgameRhs n r p d σ C En A f)
      (hSigma := by
        intro hσ_lt_one hMass_large
        simpa [sigmaEndgameRhs, sigmaKernelA, berryEsseenKernelConst, sigmaFirstTerm,
          sigmaCenteredMomentTerm, sigmaDenomFactor, sigmaDenomBase, gaussianCenteredSecondMoment,
          pLikeKernelConst, plikeVarianceFactor,
          add_div, mul_assoc, mul_left_comm, mul_comm] using
          abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper
            (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
            (f := f)
            (d := d) (hd := hd) (hdeg := hdeg)
            (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
            (hn_large := hn_large)
            (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
            (hVar := hVar)
            (τslice := τslice) (h_low_influence := h_low_influence)
            (hd_pos := hd_pos)
            (hσ_lt_one := hσ_lt_one)
            (hMass_large := hMass_large))

end

end

end

end Invariance.FKMW
