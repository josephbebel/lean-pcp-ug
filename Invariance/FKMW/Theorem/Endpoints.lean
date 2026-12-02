import Invariance.FKMW.Theorem.EndpointsCore
import Invariance.FKMW.CubeGaussian.Endgame.ClosedCore
import Invariance.FKMW.CubeGaussian.Endgame.Lipschitz
import Invariance.FKMW.CubeGaussian.Endgame.ChooseM
open Finset

/-!
# Both endpoints at the paper's choice of `σ`

A single statement quantifying over the endpoint `π ∈ {𝒢_p, μ_p}` that proves the Gaussian and
cube bounds of the slice invariance theorem (FKMW, Theorem 5.8) together at
`σ = sigmaPaper p d τ n`, with the cube endpoint reduced to the Gaussian one plus a cube↔Gaussian
comparison bound.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

open CubeGaussian

/-- For both endpoints `ep`, `|E_ep ψ(Hf) - E_{ν_{pn}} ψ(f)| ≤ paperSigmaEndpointRhs ep …`, where
`En` is the smooth-error term `EnBound_prod_triBump_chooseM` at `σ = sigmaPaper p d τslice n` and
`cubeGaussErr` is an assumed bound on `|E_{μ_p} ψ(Hf) - E_{𝒢_p} ψ(Hf)|`. The regime hypotheses
on `I` are `τslice ≤ I^{-d}`, `I^d ≤ n`, `2 K(p)^{1/5} ≤ I^{1/60}` and
`cutoffMassConst p · d^{7/5} ≤ n^{23/60}`. -/
lemma abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime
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
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60))
    (cubeGaussErr : ℝ)
    (hCubeGauss :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))|
        ≤ cubeGaussErr) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      (∀ ep : Endpoint,
        |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          paperSigmaEndpointRhs (n := n) (r := r) ep p f d τslice En C cubeGaussErr) := by
  classical
  rcases
      Invariance.FKMW.abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime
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
    with ⟨En, hEn, hgauss⟩
  refine ⟨En, hEn, ?_⟩
  let rhs : ℝ :=
    Invariance.FKMW.sigmaPaper p d τslice n * StandardizedWeight.s n p *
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
                pLikeKernelConst p / Real.sqrt (n : ℝ)) *
                (xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n)) ^ (3 : ℕ) +
            2 * ((1 / (Invariance.FKMW.sigmaPaper p d τslice n)) *
              ((1 : ℝ) / xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n))))) /
      ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)
  have hgauss' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤ rhs := by
    simpa [rhs, pLikeKernelConst, add_div, add_assoc, mul_assoc, mul_left_comm, mul_comm]
      using hgauss
  have hendpoint :
      ∀ ep : Endpoint,
        |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          rhs + (if ep = Endpoint.cube then cubeGaussErr else 0) :=
    abs_endpointMean_sub_sliceAvg_le_of_gaussian_bound
      (n := n) (r := r) (f := f) (p := p) (ψ := ψ)
      (rhs := rhs) (cubeGaussErr := cubeGaussErr)
      (hgauss := hgauss') (hCubeGauss := hCubeGauss)
  simpa [paperSigmaEndpointRhs, paperSigmaGaussianRhs, rhs, StandardizedWeight.s]
    using hendpoint

/-- The form of `abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime` in which the
cube↔Gaussian error is not assumed but given by the explicit bound inside
`paperClosedCubeEndpointRhs`. -/
lemma abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime_closed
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
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      (∀ ep : Endpoint,
        |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          paperClosedCubeEndpointRhs (n := n) (r := r) ep p f d τslice En C) := by
  classical
  let cubeGaussErr : ℝ := paperClosedCubeGaussErr (n := n) (r := r) p f d τslice C
  have hCubeGauss :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        ≤ cubeGaussErr := by
    simpa [cubeGaussErr] using
      (abs_cubeMeanP_sub_gaussianMeanP_le_paperClosedCubeGaussErr
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
        (hVar := hVar)
        (τslice := τslice) (h_low_influence := h_low_influence)
        (hd_pos := hd_pos))
  rcases
      abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime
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
        (cubeGaussErr := cubeGaussErr) (hCubeGauss := hCubeGauss)
    with ⟨En, hEn, hboth⟩
  refine ⟨En, hEn, ?_⟩
  simpa [paperClosedCubeEndpointRhs, cubeGaussErr] using hboth

end

end

end
