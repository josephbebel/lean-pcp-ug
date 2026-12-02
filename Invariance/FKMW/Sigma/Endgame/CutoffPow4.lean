import Invariance.FKMW.Sigma.Endgame.Core
import Invariance.FKMW.Sigma.Endgame.Helpers
import Invariance.FKMW.Sigma.Setup
import Invariance.FKMW.ExplicitDenominator.Centering.CutoffPow4
open Finset

/-!
# Invariance bound at the paper's `σ`, with smoothing index `⌈128/σ⁴⌉`

The variant of `Invariance.FKMW.Sigma.Endgame.Basic` in which the cutoff smoothing index is
`kFromSigmaPow4 σ = ⌈128/σ⁴⌉` instead of `kFromSigma σ = ⌈128/σ²⌉`. At the paper's cutoff width
`σ = sigmaPaper p d τ n` it bounds `|E_gauss ψ(f̃) - E_slice ψ(f)|`, where `f` is a degree-`d`
function on the slice with variance at most `1` and all influences at most `τ`, and `f̃` is its
harmonic extension. The error term is `EnBound_prod_triBump_chooseM_cutoffPow4`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-! ### The bound at the paper's `σ`, side conditions as hypotheses -/

/-- Gaussian-versus-slice bound at `σ = sigmaPaper p d τ n` with smoothing index
`⌈128/σ⁴⌉`: for `f` of degree `d` on the slice `([n] choose r)`, `p = r/n ≤ 1/2`,
`n ≥ d²/(p(1-p))`, `ψ` `C`-Lipschitz, `Var f ≤ 1` and all slice influences at most `τ`, if
`σ < 1` and `64 · 130³ · K_p · σ⁻⁷ ≤ √n`, then `|E_gauss ψ(f̃) - E_slice ψ(f)|` is at most the
explicit right-hand side, where `En = EnBound_prod_triBump_chooseM_cutoffPow4 …`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_cutoffPow4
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
    (hσ_lt_one :
      Invariance.FKMW.sigmaPaper p d τslice n < 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              ((Invariance.FKMW.sigmaPaper p d τslice n)⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM_cutoffPow4 n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              (C *
                  Real.sqrt (gaussianMeanP n p (fun x =>
                    (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
                ((27 : ℝ) *
                    (sigmaKernelA p / Real.sqrt (n : ℝ)) *
                      (xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n)) ^ (3 : ℕ) +
                  2 * ((1 / (Invariance.FKMW.sigmaPaper p d τslice n)) *
                    ((1 : ℝ) / xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n))))) /
            ((Invariance.FKMW.sigmaPaper p d τslice n) / 32) := by
  classical
  exact abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_sideCond_core
    (EnProp := fun En =>
      En =
        EnBound_prod_triBump_chooseM_cutoffPow4 n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              (C *
                  Real.sqrt (gaussianMeanP n p (fun x =>
                    (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
                ((27 : ℝ) *
                    (sigmaKernelA p / Real.sqrt (n : ℝ)) *
                      (xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n)) ^ (3 : ℕ) +
                  2 * ((1 / (Invariance.FKMW.sigmaPaper p d τslice n)) *
                    ((1 : ℝ) / xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n))))) /
            ((Invariance.FKMW.sigmaPaper p d τslice n) / 32))
    (hSigma := by
      have hσ_pos : 0 < Invariance.FKMW.sigmaPaper p d τslice n :=
        sigmaPaper_pos_of_uniform_le (n := n) (r := r) hrn hn_pos f d p τslice hd_pos
          h_low_influence
      have hσ_le_one : Invariance.FKMW.sigmaPaper p d τslice n ≤ 1 := le_of_lt hσ_lt_one
      simpa [sigmaKernelA, berryEsseenKernelConst, pLikeKernelConst] using
        (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_centered_cutoffPow4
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

/-! ### The bound at the paper's `σ` under the regime assumptions -/

/-- The bound of `abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_cutoffPow4`, with its two side
conditions on `σ` derived from the regime assumptions `1 ≤ I`, `τ ≤ I^{-d}`, `I^d ≤ n`,
`2 ρ_p^{1/5} ≤ I^{1/60}` and `cutoffMassConst p · d^{7/5} ≤ n^{23/60}`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_cutoffPow4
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
    (I : ℝ) (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τslice ≤ I ^ (-(d : ℝ)))
    (hn_ge : (I ^ (d : ℝ)) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60))
    (hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60)) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM_cutoffPow4 n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              (C *
                  Real.sqrt (gaussianMeanP n p (fun x =>
                    (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
                ((27 : ℝ) *
                    (sigmaKernelA p / Real.sqrt (n : ℝ)) *
                      (xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n)) ^ (3 : ℕ) +
                  2 * ((1 / (Invariance.FKMW.sigmaPaper p d τslice n)) *
                    ((1 : ℝ) / xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n))))) /
            ((Invariance.FKMW.sigmaPaper p d τslice n) / 32) := by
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
          EnBound_prod_triBump_chooseM_cutoffPow4 n r p (fun S => f S - avg f) d τslice
            (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
          σ * StandardizedWeight.s n p *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
            (En +
                (C *
                    Real.sqrt (gaussianMeanP n p (fun x =>
                      (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
                  ((27 : ℝ) *
                      (sigmaKernelA p / Real.sqrt (n : ℝ)) *
                        (xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n)) ^ (3 : ℕ) +
                    2 * ((1 / (Invariance.FKMW.sigmaPaper p d τslice n)) *
                      ((1 : ℝ) / xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n))))) /
                ((Invariance.FKMW.sigmaPaper p d τslice n) / 32))
      (hSigma := by
        intro hσ_lt_one hMass_large
        exact
          abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_cutoffPow4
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
