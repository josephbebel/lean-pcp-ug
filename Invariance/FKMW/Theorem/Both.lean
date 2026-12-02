import Invariance.FKMW.Theorem.Endpoints
import Invariance.FKMW.Theorem.GaussianDeltaAbsorbK120Core
import Invariance.FKMW.Theorem.Cube
open Finset

/-!
# Theorem 5.8 of FKMW for both target distributions

Theorem 5.8 of Filmus–Kindler–Mossel–Wimmer (invariance principle on the slice) compares the
slice with the Gaussian measure `𝒢_p` and with the `p`-biased cube measure `μ_p`.
`thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120` combines
`thm_invariance_sigmaPaper_gaussian_IpPaper_K120` and `thm_invariance_sigmaPaper_cube_IpPaper_K120`
into one bound with the constant `CpPaperCubeGauss p + CpPaperGaussian p`, valid for both targets
(indexed by `Endpoint`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Theorem 5.8 of FKMW, both endpoints, at the paper's parameters: let `f` be a function on the
slice of degree at most `d` with variance at most `1`, `p = r/n ≤ 1/2`, `ψ` a `C`-Lipschitz
function, and `0 < δ ≤ 1`. If every slice influence of `f` is at most `I_p^{-d} δ^{120}` and
`n ≥ I_p^d / δ^{120}`, then for `π ∈ {𝒢_p, μ_p}`,
`|E_π ψ(Hf) - E_{ν_{pn}} ψ(f)| ≤ (CpPaperCubeGauss p + CpPaperGaussian p) · C · δ`. -/
theorem thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hψ_lip : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    ∀ ep : Endpoint,
      |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
  classical
  have hgauss :=
    thm_invariance_sigmaPaper_gaussian_IpPaper_K120
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (hτ_paper := hτ_paper)
      (hn_paper := hn_paper)
  have hcube :=
    thm_invariance_sigmaPaper_cube_IpPaper_K120
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (hτ_paper := hτ_paper)
      (hn_paper := hn_paper)
  intro ep
  have hCδ_nonneg : 0 ≤ C * δ := mul_nonneg hC_nonneg (le_of_lt hδ_pos)
  have hCp_nonneg : 0 ≤ CpPaperCubeGauss p := CpPaperCubeGauss_nonneg hp_pos hp_lt_one
  have hCp_le :
      CpPaperGaussian p ≤ CpPaperCubeGauss p + CpPaperGaussian p :=
    le_add_of_nonneg_left hCp_nonneg
  have hmul :
      CpPaperGaussian p * C * δ ≤ (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
    have := mul_le_mul_of_nonneg_right hCp_le hCδ_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hgauss' :
      |endpointMean (n := n) (r := r) Endpoint.gaussian p f ψ -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
    exact le_trans hgauss hmul
  have hcube' :
      |endpointMean (n := n) (r := r) Endpoint.cube p f ψ -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
    simpa [endpointMean, Endpoint.cube, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hcube
  exact
    endpoint_cases_of_bounds
      (B := fun ep =>
        |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ)
      (by simpa [endpointMean, Endpoint.gaussian] using hgauss')
      hcube'
      ep

end

end

end

end Invariance.FKMW
