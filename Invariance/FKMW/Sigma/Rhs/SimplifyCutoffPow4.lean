import Invariance.FKMW.Sigma.Rhs.SimplifyCore
import Invariance.FKMW.Sigma.Endgame.CutoffPow4
import Invariance.FKMW.Sigma.Endgame.Helpers
import Invariance.FKMW.Sigma.Setup
open Finset

/-!
# Simplified right-hand side at the paper's `σ`, smoothing index `⌈128/σ⁴⌉`

The variant of `Invariance.FKMW.Sigma.Rhs.Simplify` with cutoff smoothing index
`kFromSigmaPow4 σ = ⌈128/σ⁴⌉`: the same simplification (first term bounded by
`√(80e) · C · paperRate p τ n d`, denominator factor rewritten through `(1/σ)(1/xDenOf n σ)`),
applied to `abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_cutoffPow4`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Gaussian-versus-slice bound at the paper's `σ` with smoothing index `⌈128/σ⁴⌉`, under the
regime assumptions, in simplified form: `|E_gauss ψ(f̃) - E_slice ψ(f)| ≤
√(80e) C · paperRate p τ n d + En/(σ/32) + M · (27A + 2)(1/σ)(1/xDenOf n σ)/(σ/32)`, with
`En = EnBound_prod_triBump_chooseM_cutoffPow4 …` and `M = C · √(E_gauss[(f̃ - E f)²])`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_cutoffPow4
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
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
          (let A : ℝ := sigmaKernelA p
           let base : ℝ :=
            (1 / (Invariance.FKMW.sigmaPaper p d τslice n) : ℝ) *
              ((1 : ℝ) / xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n))
           (C *
              Real.sqrt (gaussianMeanP n p (fun x =>
                (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
              (((27 : ℝ) * A + 2) * base) /
            ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) := by
  rcases
      Invariance.FKMW.abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_cutoffPow4
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
        (hVar := hVar)
        (τslice := τslice) (h_low_influence := h_low_influence)
        (hd_pos := hd_pos)
        (I := I) (hI_ge_one := hI_ge_one)
        (hτ_le := hτ_le) (hn_ge := hn_ge) (hI_big := hI_big)
        (hnd := hnd)
    with ⟨En, hEn, hbound⟩
  exact
    exists_sigmaPaper_regime_simplified_of_endgame
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (EnDef := EnBound_prod_triBump_chooseM_cutoffPow4 n r p (fun S => f S - avg f) d τslice
        (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩)
      (EnBoundCentered := En)
      hEn
      (by
        simpa [pLikeKernelConst, add_div, add_assoc, mul_assoc, mul_left_comm, mul_comm]
          using hbound)

end

end

end

end Invariance.FKMW
