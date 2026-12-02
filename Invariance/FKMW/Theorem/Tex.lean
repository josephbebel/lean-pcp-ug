import Invariance.FKMW.Theorem.NoHalf
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
open Finset

/-!
# The invariance theorem on the slice (FKMW, Theorem 5.8)

The statement of the invariance theorem (Theorem 5.8) of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice* (CCC 2016), in the paper's form, obtained from
`Invariance.FKMW.thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf` by rewriting the
slice term from `sliceAvgBool (ψ ∘ harmonicExtensionBool f)` to the slice expectation
`avg (ψ ∘ f)`. The final form is `thm_invariance`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Theorem 5.8 of FKMW in the paper's form. The constant `Cp` is chosen first and depends only on
`p`: it is quantified before `n`, `f`, `d`, `ψ`, `C`, `τ` and `δ`. (A constant chosen after the
data could be inflated to absorb the left-hand side, making the statement independent of the
regime hypotheses.) -/
theorem thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_tex
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ) (d : ℕ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C), LipschitzWith ⟨C, hC_nonneg⟩ ψ →
        avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1 →
        ∀ (τslice : ℝ),
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ) →
        (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ) →
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep p f ψ - avg (fun S : Slice n r => ψ (f S))| ≤
            Cp * C * δ := by
  classical
  refine ⟨CpPaperCubeGauss p + CpPaperGaussian p, ?_, ?_⟩
  ·
    have h1 : 0 ≤ CpPaperCubeGauss p := CpPaperCubeGauss_nonneg hp_pos hp_lt_one
    have h2 : 0 ≤ CpPaperGaussian p := CpPaperGaussian_nonneg hp_pos hp_lt_one
    exact add_nonneg h1 h2
  intro n r hrn hn_pos f d hd hdeg hp ψ C hC_nonneg hψ_lip hVar τslice h_low_influence δ hδ_pos
    hδ_le_one hτ_paper hn_paper ep
  -- Rewrite the slice term to `avg (ψ ∘ f)`.
  have havg :
      sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
        avg (fun S : Slice n r => ψ (f S)) := by
    simpa using
      (avg_psi_eq_sliceAvgBool_harmonicExtensionBool (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (ψ := ψ)).symm
  have hbound :=
    thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (hτ_paper := hτ_paper)
      (hn_paper := hn_paper)
  simpa [havg] using (hbound ep)

end

end

end

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- **Invariance principle on the slice** (FKMW, Theorem 5.8). Fix `0 < p < 1`. There is `Cp ≥ 0`,
depending only on `p`, such that: if `f` is a function on the slice `Slice n r` with `p = r/n`,
of degree at most `d` and variance at most `1`, `ψ` is `C`-Lipschitz, `0 < δ ≤ 1`, every slice
influence of `f` is at most `τ ≤ I_p^{-d} δ^{120}`, and `n ≥ I_p^d / δ^{120}` (with
`I_p = IpPaper p`), then for `π ∈ {𝒢_p, μ_p}`,
`|E_π[ψ(f)] − E_{ν_{pn}}[ψ(f)]| ≤ Cp · C · δ`, where `f` on `𝒢_p` and `μ_p` means its harmonic
multilinear extension. -/
theorem thm_invariance
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ) (d : ℕ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C), LipschitzWith ⟨C, hC_nonneg⟩ ψ →
        avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1 →
        ∀ (τ : ℝ),
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        τ ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ) →
        (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ) →
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep p f ψ - avg (fun S : Slice n r => ψ (f S))| ≤
            Cp * C * δ :=
  thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_tex p hp_pos hp_lt_one

end

end

end

end Invariance.FKMW
