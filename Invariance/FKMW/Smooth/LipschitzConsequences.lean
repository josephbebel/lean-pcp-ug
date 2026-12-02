import Invariance.FKMW.Smooth.Raw
import Invariance.FKMW.Smooth.HalfLowDegree
import Invariance.FKMW.Smooth.ApproximationBridge

/-!
# Lipschitz slice invariance from smooth invariance

Bounds on `|E_{ν_r} ψ(f) - gaussianMeanP n p (ψ ∘ P)|` for a test function `ψ`, where `P` is the
harmonic extension of `f` and `p = r/n`, obtained from the smooth (`C³`) invariance theorems by
approximating `ψ` with a smooth `ψs`: if `|ψ - ψs| ≤ δs` at the slice values and `≤ δg` at the
values of `P`, the smooth bound for `ψs` holds for `ψ` up to `δs + δg`. The variants differ in
how the third moments of the Lindeberg replacement steps are controlled:
* low degree at `p = 1/2` (`invariance_Lipschitz_slice_half_lowDegree_lowInfluence`);
* `CubeGaussian.StageDomination` (`invariance_Lipschitz_slice_uniformInfluence`), or its
  supremum form (`invariance_Lipschitz_slice_uniformInfluence_of_polySplitBThirdMomentSup_le`,
  `invariance_Lipschitz_slice_sliceInfluenceTransfer`), or a direct bound on
  `polySplitBThirdMomentSup` (`invariance_Lipschitz_slice_polySplitBSup`);
* low degree for general `p` (`invariance_Lipschitz_slice_uniformInfluence_lowDegree` and its
  variants), where `invariance_Lipschitz_slice_uniformInfluence_lowDegree_mollify` takes `ψs` to
  be a mollification of `ψ`.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-- Lipschitz-type invariance at `r/n = 1/2` from low degree and low influence.
Here `f` on the `r`-slice has degree at most `d` (with `0 < d ≤ min(r, n-r)`),
`Var f ≤ 1` and `(E f)² ≤ 1`, and `P` is its harmonic extension.
Let `ψs` be `C³` with `|ψs| ≤ 1`, `|ψs'| ≤ A1`, `|ψs''| ≤ A2`, `|ψs'''| ≤ M`, within `δs` of `ψ` at
the slice values and within `δg` of `ψ` at the values of `P`, and let `x ↦ ψ(P(1/2 + x/2))` be
integrable for the standard Gaussian. If every cube influence of `P` is at most `τ` and `C ≥ 1`,
  `|E_{ν_r} ψ(f) - gaussianMeanP n (1/2) (ψ ∘ P)|
    ≤ C (2 + (1-1/2)⁻¹) √d + n (M/6) √(τ³) (√2 / √(1-1/2) + 3) √(9^d) + δs + δg`.
The smooth bound is `invariance_smooth_slice_raw_half_lowDegree_stageCubeInfluence`, with the
stage fourth-moment bound from `stage_fourth_half_lowDegree`. -/
theorem invariance_Lipschitz_slice_half_lowDegree_lowInfluence
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hp : (1 / 2 : ℝ) = r / n)
    (ψ ψs : ℝ → ℝ) (C : ℝ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (h_int_ψ :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
        ψ (harmonicExtension f (fun i => (1 / 2 : ℝ) +
          Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n (1 / 2 : ℝ) (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * ((2 + (1 - (1 / 2 : ℝ))⁻¹) * Real.sqrt d)) +
      (n * ((M / 6) * (Real.sqrt (τ ^ 3) *
        ((Real.sqrt 2 * (Real.sqrt (1 - (1 / 2 : ℝ)))⁻¹ + 3) * Real.sqrt ((9 : ℝ) ^ d))))) +
      δs + δg := by
  have hψs_cont : Continuous ψs := ContDiff.continuous hψs
  have h_int_ψs :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
        ψs (harmonicExtension f (fun i => (1 / 2 : ℝ) +
          Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    have h_int_ψ_gauss :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => (1 / 2 : ℝ) +
            Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) * x i)))
          (Gaussian.gaussianPi n) := by
      simpa [Gaussian.gaussianPi] using h_int_ψ
    have h_int_ψs_gauss :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψs (harmonicExtension f (fun i => (1 / 2 : ℝ) +
            Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) * x i)))
          (Gaussian.gaussianPi n) := by
      have hclose' :
          ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg := by
        exact hgauss_pointwise
      simpa using
        (Invariance.FKMW.GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_pointwise_close
          (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ))
          (ψ := ψ) (ψs := ψs) (δ := δg)
          (hψs_cont := hψs_cont) (h_int_ψ := by
            simpa [one_div] using h_int_ψ_gauss)
          (hclose := hclose'))
    simpa [Gaussian.gaussianPi] using h_int_ψs_gauss
  have hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n (1 / 2 : ℝ) (fun z => ψs (harmonicExtension (n := n) (r := r) f z))| ≤
        (C * ((2 + (1 - (1 / 2 : ℝ))⁻¹) * Real.sqrt d)) +
        (n * ((M / 6) * (Real.sqrt (τ ^ 3) *
          ((Real.sqrt 2 * (Real.sqrt (1 - (1 / 2 : ℝ)))⁻¹ + 3) * Real.sqrt ((9 : ℝ) ^ d))))) := by
    have h_stage_fourth :
        ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
          (∫ ω : CubeGaussian.Ω n,
            |Lindeberg.polySplitB
              (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
              (fun i => LindebergTelescope.replaceOn
                (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (4 : ℕ)
            ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
            ≤
          ((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ)
              (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
      exact stage_fourth_half_lowDegree
        (n := n) (r := r) (f := f) (d := d) hd hdeg
    have h_stage_pack := CubeGaussian.polySplitB_stage_meas_abs2_abs4_half
      (n := n) (r := r) (f := f)
    have h_stage_meas := h_stage_pack.1
    have h_stage_abs2_int := h_stage_pack.2.1
    have h_stage_abs4_int := h_stage_pack.2.2
    exact invariance_smooth_slice_raw_half_lowDegree_stageCubeInfluence
      (n := n) (r := r) hrn hn_pos f d hd hdeg hp
      (ψ := ψs) hψs M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
      A1 A2 hderiv_bdd hderiv2_bdd
      (τ := τ) h_stage_fourth h_infl_le
  have happ :
      |avg (fun S : Slice n r => ψ (f S)) - avg (fun S : Slice n r => ψs (f S))| ≤ δs
      ∧
      |gaussianMeanP n (1 / 2 : ℝ) (fun x => ψ (harmonicExtension f x)) -
          gaussianMeanP n (1 / 2 : ℝ) (fun x => ψs (harmonicExtension f x))| ≤ δg :=
    smoothApprox_errors_of_pointwise
      (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ))
      (ψ := ψ) (ψs := ψs) (δs := δs) (δg := δg)
      hδs hδg hslice_pointwise hgauss_pointwise h_int_ψ h_int_ψs
  have hgauss :
      |gaussianMeanP n (1 / 2 : ℝ) (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n (1 / 2 : ℝ) (fun x => ψ (harmonicExtension f x))| ≤ δg := by
    simpa [abs_sub_comm] using happ.2
  have hfin := invariance_lipschitz_from_smooth_approx
      (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ))
      (ψ := ψ) (ψs := ψs)
      (B := (C * ((2 + (1 - (1 / 2 : ℝ))⁻¹) * Real.sqrt d)) +
          (n * ((M / 6) * (Real.sqrt (τ ^ 3) *
            ((Real.sqrt 2 * (Real.sqrt (1 - (1 / 2 : ℝ)))⁻¹ + 3) * Real.sqrt ((9 : ℝ) ^ d))))))
      (δs := δs) (δg := δg)
      happ.1 hsmooth hgauss
  simpa [add_assoc, add_left_comm, add_comm] using hfin

/-- Lipschitz invariance under stage domination.
Here `f` on the `r`-slice has degree at most `d` (with `0 < d ≤ min(r, n-r)`),
`Var f ≤ 1` and `(E f)² ≤ 1`, and `P` is its harmonic extension.
Let `ψ` be `C`-Lipschitz (`C ≥ 1`), and `ψs` a `C³` function as in
`invariance_Lipschitz_slice_half_lowDegree_lowInfluence`, within `δs`, `δg` of `ψ`. Assuming
`CubeGaussian.StageDomination f p` and that every cube influence of `P` is at most `τ`,
  `|E_{ν_r} ψ(f) - gaussianMeanP n p (ψ ∘ P)| ≤ C √d (1/p + 1/(1-p))
    + (M/6) (1/√(p(1-p)) + 3) n √(((p(1-p))ⁿ)⁻¹ τ³) + δs + δg`.
The factor `((p(1-p))ⁿ)⁻¹` comes from the dimension-dependent cube moment bound and grows
exponentially in `n`. -/
theorem invariance_Lipschitz_slice_uniformInfluence {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ : ℝ)
    (h_stage_dom :
      CubeGaussian.StageDomination (n := n) (r := r) f p)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) + δs + δg := by
  have hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤
        (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
    exact invariance_smooth_slice_raw_uniformInfluence
      (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
      (ψ := ψs) hψs M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
      A1 A2 hderiv_bdd hderiv2_bdd τ h_stage_dom h_infl_le
  simpa [add_assoc, add_left_comm, add_comm] using
    (invariance_lipschitz_from_bounded_smooth_pointwise
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (C := C) (hC_pos := hC_pos) (hψ := hψ)
      (B := (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))))
      (δs := δs) (δg := δg) hδs hδg
      (hψs_cont := ContDiff.continuous hψs) (hψs_bdd := hψ_bdd)
      hslice_pointwise hgauss_pointwise hsmooth)

/-- Lipschitz invariance from low degree, for general `p = r/n ∈ (0, 1)`. Under the hypotheses of
`invariance_Lipschitz_slice_uniformInfluence` without `StageDomination`, the bound is
  `|E_{ν_r} ψ(f) - gaussianMeanP n p (ψ ∘ P)| ≤ C √d (1/p + 1/(1-p))
    + (M/6) (1/√(p(1-p)) + 3) n √((replaceOnK p)^(2d) τ³) + δs + δg`. -/
theorem invariance_Lipschitz_slice_uniformInfluence_lowDegree {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))) +
      δs + δg := by
  have hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤
        (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))) := by
    exact invariance_smooth_slice_raw_uniformInfluence_lowDegree
      (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
      (ψ := ψs) hψs M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
      A1 A2 hderiv_bdd hderiv2_bdd τ h_infl_le
  simpa [add_assoc, add_left_comm, add_comm] using
    (invariance_lipschitz_from_bounded_smooth_pointwise
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (C := C) (hC_pos := hC_pos) (hψ := hψ)
      (B := (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))))
      (δs := δs) (δg := δg) hδs hδg
      (hψs_cont := ContDiff.continuous hψs) (hψs_bdd := hψ_bdd)
      hslice_pointwise hgauss_pointwise hsmooth)

/-- The bound of `invariance_Lipschitz_slice_uniformInfluence_lowDegree` with the pointwise
approximation hypotheses replaced by bounds on the averaged errors:
`|E_{ν_r} ψ(f) - E_{ν_r} ψs(f)| ≤ δs` and `|gaussianMeanP (ψs ∘ P) - gaussianMeanP (ψ ∘ P)| ≤ δg`.
No Lipschitz or integrability hypothesis on `ψ` is needed. -/
theorem invariance_Lipschitz_slice_uniformInfluence_lowDegree_from_smoothApprox {n r : ℕ}
    [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ ψs : ℝ → ℝ) (C : ℝ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    (δs δg : ℝ)
    (hslice :
      |avg (fun S : Slice n r => ψ (f S)) -
          avg (fun S : Slice n r => ψs (f S))| ≤ δs)
    (hgauss :
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤ δg) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))) +
      δs + δg := by
  have hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤
        (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))) := by
    exact invariance_smooth_slice_raw_uniformInfluence_lowDegree
      (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
      (ψ := ψs) hψs M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
      A1 A2 hderiv_bdd hderiv2_bdd τ h_infl_le
  have hfin :=
    invariance_lipschitz_from_smooth_approx
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (B := (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))))
      (δs := δs) (δg := δg)
      hslice hsmooth hgauss
  simpa [add_assoc, add_left_comm, add_comm] using hfin

/-- Lipschitz invariance from low degree with an explicit smoothing. For a `C`-Lipschitz `ψ`
with `|ψ| ≤ 1` (`C ≥ 1`), take `ψs = LipschitzSmoothApprox1D.mollify k ψ`.
Here `f` on the `r`-slice has degree at most `d` (with `0 < d ≤ min(r, n-r)`),
`Var f ≤ 1` and `(E f)² ≤ 1`, and `P` is its harmonic extension.
If every cube influence of `P` is at most `τ`, then with
`δ = C · (mollifierBump k).rOut` and `M = ∫ |(mollifierKernel k)'''|`,
  `|E_{ν_r} ψ(f) - gaussianMeanP n p (ψ ∘ P)| ≤ C √d (1/p + 1/(1-p))
    + (M/6) (1/√(p(1-p)) + 3) n √((replaceOnK p)^(2d) τ³) + 2δ`. -/
theorem invariance_Lipschitz_slice_uniformInfluence_lowDegree_mollify {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (k : ℕ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ : ℝ)
    (h_infl_le :
      ∀ i : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) i ≤ τ) :
    let δ : ℝ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
    let M : ℝ := ∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))) +
      δ + δ := by
  intro δ M
  classical
  let A1 : ℝ := ∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel k) t|
  let A2 : ℝ := ∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel k) t|
  -- The mollified approximant.
  let ψs : ℝ → ℝ := LipschitzSmoothApprox1D.mollify k ψ
  have hψ_cont : Continuous ψ := hψ.continuous
  have hψ_loc : MeasureTheory.LocallyIntegrable ψ (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    hψ_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
  have hψs_contDiffTop : ContDiff ℝ (⊤ : ℕ∞) ψs := by
    simpa [ψs] using LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψ) hψ_loc
  have hψs : ContDiff ℝ 3 ψs := by
    -- `3 ≤ ⊤` in `WithTop ℕ∞`, proved without `simp`, which would reduce it to `True`.
    refine hψs_contDiffTop.of_le ?_
    change ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact (WithTop.coe_le_coe (α := ℕ∞)).2 le_top
  have hψs_bdd : ∀ t : ℝ, |ψs t| ≤ 1 := by
    intro t
    simpa [ψs] using LipschitzSmoothApprox1D.abs_mollify_le_one_of_abs_le_one
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  have hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1 := by
    intro t
    simpa [ψs, A1] using LipschitzSmoothApprox1D.abs_deriv_mollify_le
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  have hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2 := by
    intro t
    simpa [ψs, A2] using LipschitzSmoothApprox1D.abs_iteratedDeriv_two_mollify_le
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  have hM : ∀ t : ℝ, |iteratedDeriv 3 ψs t| ≤ M := by
    intro t
    simpa [ψs, M] using LipschitzSmoothApprox1D.abs_iteratedDeriv_three_mollify_le
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  have hM_nonneg : 0 ≤ M := by
    -- `M` is an integral of a nonnegative function.
    have : 0 ≤ (fun t : ℝ => |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) := by
      intro t; exact abs_nonneg _
    simpa [M] using (MeasureTheory.integral_nonneg this)
  have hδ_nonneg : 0 ≤ δ := by
    have : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump k).rOut :=
      le_of_lt (LipschitzSmoothApprox1D.mollifierRadius_pos k)
    exact mul_nonneg (le_of_lt hC_pos) this
  have hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δ := by
    intro S
    have := LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith
      (f := ψ) (C := ⟨C, le_of_lt hC_pos⟩) hψ k (f S)
    -- `simpa` does not see through the coercion `((⟨C, _⟩ : NNReal) : ℝ) = C`; rewrite the
    -- absolute value first and close with `exact`.
    rw [abs_sub_comm] at this
    exact this
  have hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δ := by
    intro x
    have := LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith
      (f := ψ) (C := ⟨C, le_of_lt hC_pos⟩) hψ k (harmonicExtension f x)
    rw [abs_sub_comm] at this
    exact this
  -- Convert the pointwise approximation into the two averaged errors.
  have h_int_ψ :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    -- Bounded functions are integrable under a probability measure.
    have h_int_g :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
            harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
          (Gaussian.gaussianPi n) :=
      GaussianIntegrability.integrable_harmonicExtension_affine_gaussianPi (n := n) (r := r) f p
    have hmeas :
        MeasureTheory.AEStronglyMeasurable (fun x : Fin n → ℝ =>
            ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          (Gaussian.gaussianPi n) :=
      (hψ_cont.comp_aestronglyMeasurable h_int_g.aestronglyMeasurable)
    refine MeasureTheory.Integrable.mono'
      (g := fun _ : Fin n → ℝ => (1 : ℝ))
      (MeasureTheory.integrable_const (c := (1 : ℝ)))
      (by simpa [Gaussian.gaussianPi] using hmeas) ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs] using
      hψ_bdd (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
  have h_int_ψs :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    have h_int_g :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
            harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
          (Gaussian.gaussianPi n) :=
      GaussianIntegrability.integrable_harmonicExtension_affine_gaussianPi (n := n) (r := r) f p
    have hmeas :
        MeasureTheory.AEStronglyMeasurable (fun x : Fin n → ℝ =>
            ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          (Gaussian.gaussianPi n) :=
      ((ContDiff.continuous hψs).comp_aestronglyMeasurable h_int_g.aestronglyMeasurable)
    refine MeasureTheory.Integrable.mono'
      (g := fun _ : Fin n → ℝ => (1 : ℝ))
      (MeasureTheory.integrable_const (c := (1 : ℝ)))
      (by simpa [Gaussian.gaussianPi] using hmeas) ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs] using
      hψs_bdd (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
  have happ :
      |avg (fun S : Slice n r => ψ (f S)) - avg (fun S : Slice n r => ψs (f S))| ≤ δ
        ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤ δ :=
    smoothApprox_errors_of_pointwise
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (δs := δ) (δg := δ) hδ_nonneg hδ_nonneg
      hslice_pointwise hgauss_pointwise h_int_ψ h_int_ψs
  have hslice : |avg (fun S : Slice n r => ψ (f S)) - avg (fun S : Slice n r => ψs (f S))| ≤ δ :=
    happ.1
  have hgauss :
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤ δ := by
    simpa [abs_sub_comm] using happ.2
  simpa [δ, ψs] using
    (invariance_Lipschitz_slice_uniformInfluence_lowDegree_from_smoothApprox
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (ψs := ψs) (C := C) (hψs := hψs) (hψ_bdd := hψs_bdd)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (hVar := hVar) (hMean := hMean) (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (τ := τ) (h_infl_le := h_infl_le)
      (δs := δ) (δg := δ) hslice hgauss)

/-- `invariance_Lipschitz_slice_uniformInfluence` with `StageDomination` replaced by its supremum
form `polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every `k`; the
bound is the same. -/
theorem invariance_Lipschitz_slice_uniformInfluence_of_polySplitBThirdMomentSup_le
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ : ℝ)
    (h_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ CubeGaussian.harmonicBoolDerivThirdMoment (n := n) (r := r) f p k)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) + δs + δg := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f p := by
    exact CubeGaussian.stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
      (n := n) (r := r) (f := f) (p := p) h_sup
  exact invariance_Lipschitz_slice_uniformInfluence
    (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
    ψ ψs C hC_pos hψ hψs hψ_bdd A1 A2 hderiv_bdd hderiv2_bdd
    δs δg hδs hδg hslice_pointwise hgauss_pointwise
    M hM hM_nonneg hVar hMean hd_pos hC_ge_one
    τ h_stage_dom h_infl_le

/-- Lipschitz invariance from slice influences. Under the hypotheses of
`invariance_Lipschitz_slice_uniformInfluence_of_polySplitBThirdMomentSup_le`, with the cube
influence bound replaced by an affine transfer `Inf^cube_k[P] ≤ a · sliceInfluence f k + b`
(`a ≥ 0`) and `sliceInfluence f k ≤ τ` for every `k`, the bound holds with `τ` replaced by
`a τ + b`. -/
theorem invariance_Lipschitz_slice_sliceInfluenceTransfer {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ a b : ℝ)
    (ha_nonneg : 0 ≤ a)
    (h_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ CubeGaussian.harmonicBoolDerivThirdMoment (n := n) (r := r) f p k)
    (h_cube_from_slice :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b)
    (h_low_influence : ∀ k : Fin n, sliceInfluence (n := n) (r := r) f k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * (a * τ + b) ^ 3))) + δs + δg := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f p := by
    exact CubeGaussian.stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
      (n := n) (r := r) (f := f) (p := p) h_sup
  have h_infl_le' :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ a * τ + b := by
    exact cubeInfluenceBool_le_uniform_of_sliceInfluence_affine
      (n := n) (r := r) (f := f) (p := p) (a := a) (b := b) (τ := τ)
      ha_nonneg h_cube_from_slice h_low_influence
  exact invariance_Lipschitz_slice_uniformInfluence
    (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
    ψ ψs C hC_pos hψ hψs hψ_bdd A1 A2 hderiv_bdd hderiv2_bdd
    δs δg hδs hδg hslice_pointwise hgauss_pointwise
    M hM hM_nonneg hVar hMean hd_pos hC_ge_one
    (τ := a * τ + b) h_stage_dom h_infl_le'

/-- Lipschitz invariance from a direct bound on the Lindeberg third moments: if
`polySplitBThirdMomentSup f p k ≤ √(((p(1-p))ⁿ)⁻¹ τ³)` for every `k`, the bound of
`invariance_Lipschitz_slice_uniformInfluence` holds, with neither its `StageDomination` nor its
cube-influence hypothesis. -/
theorem invariance_Lipschitz_slice_polySplitBSup {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τ : ℝ)
    (h_polySplitB_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3)) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) + δs + δg := by
  have hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤
        (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
    exact invariance_smooth_slice_raw_polySplitBSup
      (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
      (ψ := ψs) hψs M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
      A1 A2 hderiv_bdd hderiv2_bdd τ h_polySplitB_sup
  simpa [add_assoc, add_left_comm, add_comm] using
    (invariance_lipschitz_from_bounded_smooth_pointwise
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (C := C) (hC_pos := hC_pos) (hψ := hψ)
      (B := (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))))
      (δs := δs) (δg := δg) hδs hδg
      (hψs_cont := ContDiff.continuous hψs) (hψs_bdd := hψ_bdd)
      hslice_pointwise hgauss_pointwise hsmooth)

/-- If `|lhs - rhs| ≤ main + tail` and `tail ≤ tail'`, then `|lhs - rhs| ≤ main + tail'`. -/
lemma invariance_smooth_slice_refine_tail
    {lhs rhs main tail tail' : ℝ}
    (hraw : |lhs - rhs| ≤ main + tail)
    (htail : tail ≤ tail') :
    |lhs - rhs| ≤ main + tail' := by
  have hmain : main + tail ≤ main + tail' := add_le_add_right htail main
  exact hraw.trans hmain

end Invariance.FKMW
