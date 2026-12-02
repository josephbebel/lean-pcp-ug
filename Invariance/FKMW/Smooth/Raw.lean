import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import ForMathlib.Data.Nat.DescFactorialRatio
import Boolean.Cube.BernoulliParam
import ForMathlib.Data.Nat.ChooseDescFactorial
import ForMathlib.Algebra.Order.WeightedDeviation
import Slice.Harmonic.CharacterNorm.Weights
import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Boolean.Cube.MonomialCoeff
import Boolean.Cube.Influence
import Invariance.FKMW.Influence.YoungCoeffBridge
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.CubeGaussian.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.Telescope
import Invariance.FKMW.CubeGaussian.Lindeberg.TelescopeSup
import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Main
import Invariance.FKMW.Smooth.SliceRaw
import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Lipschitz.ToSmooth
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.Truncation.Lipschitz
import Invariance.FKMW.Truncation.LipschitzError
import Boolean.Cube.JuntaCoeff
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.PolySplit.CubeL2FromFourthCore
import Invariance.FKMW.PolySplit.Fourth.BoundHalf
import Invariance.FKMW.PolySplit.IntegrabilityHalf
import Invariance.FKMW.PolySplit.SquareBridgeHalf
import Invariance.FKMW.PolySplit.ThirdMomentHalf
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.Cutoff.SliceMixture
import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Cutoff.MixtureBound
import Invariance.FKMW.Cutoff.RatioBound
import Invariance.FKMW.Cutoff.Mass.LowerBound
import Invariance.FKMW.Cutoff.Mass.Positivity
open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-!
# Smooth slice invariance with the Lindeberg term made explicit

The slice → `p`-biased cube → Gaussian comparison of Filmus–Kindler–Mossel–Wimmer (invariance
principle on the slice) for `C³` test functions `ψ` with `|ψ| ≤ 1`. The first theorem,
`invariance_smooth_slice_raw`, bounds the slice-versus-Gaussian difference by
`C √d (1/p + 1/(1-p))` plus the Lindeberg replacement sum, left explicit; it is
`CubeGaussian.sliceMean_close_gaussianMeanP_of_rawBounds`, which combines

* the coarse slice-to-cube bound `slice_to_cube_lipschitz_close`, and
* the cube-to-Gaussian bound
  `CubeGaussian.cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped`.

The remaining theorems bound the replacement sum by `n √((p(1-p))⁻ⁿ τ³)` or
`n √((replaceOnK p ^ 2) ^ d τ³)` under a uniform influence bound `τ`, using one of:
`CubeGaussian.StageDomination` (each hybrid third moment of `polySplitB` at `k` is at most the
cube third moment of the Boolean derivative at `k`), the low-degree estimate
`CubeGaussian.lowDegree_lowInfluence_implies_polySplitBThirdMomentSup`, a supremum-form
hypothesis on `polySplitBThirdMomentSup`, or an affine slice-to-cube influence transfer.

As in `Invariance.FKMW.Smooth.SliceRaw`, the slice-to-cube term is at least `4` while `|ψ| ≤ 1`
bounds the left-hand side by `2`, so these statements are weaker than the trivial bound; the
informative estimate is the cube-to-Gaussian part.
-/

/-- For `f` of degree `d` on the slice `S(n, r)` with `Var f ≤ 1`, `(E f)² ≤ 1`, `p = r/n ∈ (0,1)`,
and `ψ` of class `C³` with `|ψ| ≤ 1`, `|ψ'| ≤ A1`, `|ψ''| ≤ A2`, `|ψ'''| ≤ M`: the slice mean of
`ψ ∘ f` differs from the Gaussian mean of `ψ ∘ f̃` (`f̃` the harmonic extension) by at most
`C √d (1/p + 1/(1-p))` (any `C ≥ 1`) plus the sum over coordinates `k` of the worst-hybrid
Lindeberg replacement error at `k`. -/
theorem invariance_smooth_slice_raw {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    -- Bounds on `ψ'` and `ψ''`; they are used only to make the Lindeberg integrals finite.
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n,
          LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB
                        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                        (fun i => LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p)
                          (CubeGaussian.Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p) (CubeGaussian.Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (CubeGaussian.X n p) (CubeGaussian.Y n) (insert k s) k ω| ^ 3))
                    ∂(CubeGaussian.μΩ (n := n) p))
            k) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  simpa using
    (CubeGaussian.sliceMean_close_gaussianMeanP_of_rawBounds (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd))

/-- Smooth slice invariance with the Lindeberg sum bounded by
`(M/6)(1/√(p(1-p)) + 3) · n √((p(1-p))⁻ⁿ τ³)`, assuming `CubeGaussian.StageDomination f p` and
that every cube influence of the Boolean harmonic extension of `f` is at most `τ`. -/
theorem invariance_smooth_slice_raw_uniformInfluence {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (τ : ℝ)
    (h_stage_dom :
      CubeGaussian.StageDomination (n := n) (r := r) f p)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have h_polySplitB_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
    exact CubeGaussian.polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_and_cubeInfluence_le
      (n := n) (r := r) (f := f) (p := p) (τ := τ)
      (hp0 := hp_pos) (hp1 := hp_lt_one)
      h_stage_dom h_infl_le
  simpa using
    (CubeGaussian.sliceMean_close_gaussianMeanP_of_polySplitB_sup_direct
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (τ := τ) (h_polySplitB_sup := h_polySplitB_sup))

/-- Smooth slice invariance with the Lindeberg sum bounded by
`(M/6)(1/√(p(1-p)) + 3) · n √((replaceOnK p ^ 2) ^ d τ³)`, assuming only that every cube
influence of the Boolean harmonic extension of `f` is at most `τ` (no `StageDomination`
hypothesis); the low-degree estimate is
`CubeGaussian.lowDegree_lowInfluence_implies_polySplitBThirdMomentSup`. -/
theorem invariance_smooth_slice_raw_uniformInfluence_lowDegree {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have h_polySplitB_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)) := by
    exact CubeGaussian.lowDegree_lowInfluence_implies_polySplitBThirdMomentSup
      (n := n) (r := r) (f := f) (p := p) (d := d) (τ := τ)
      (hp0 := hp_pos) (hp1 := hp_lt_one) hd hdeg h_infl_le
  simpa using
    (CubeGaussian.sliceMean_close_gaussianMeanP_of_polySplitB_sup_direct_bound
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (B := Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τ ^ (3 : ℕ)))
      (h_polySplitB_sup := h_polySplitB_sup))

/-- The bound of `invariance_smooth_slice_raw_uniformInfluence`, with `StageDomination` replaced
by the hypothesis `polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every
`k`, which implies it. -/
theorem invariance_smooth_slice_raw_uniformInfluence_of_polySplitBThirdMomentSup_le
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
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
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f p := by
    exact CubeGaussian.stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
      (n := n) (r := r) (f := f) (p := p) h_sup
  exact invariance_smooth_slice_raw_uniformInfluence
    (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
    (ψ := ψ) hψ M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
    A1 A2 hderiv_bdd hderiv2_bdd
    τ h_stage_dom h_infl_le

/-- If every cube influence satisfies `cubeInfluence k ≤ a · sliceInfluence k + b` with `0 ≤ a`,
and every slice influence is at most `τ`, then every cube influence is at most `a τ + b`. -/
lemma cubeInfluenceBool_le_uniform_of_sliceInfluence_affine
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p a b τ : ℝ)
    (ha_nonneg : 0 ≤ a)
    (h_cube_from_slice :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b)
    (h_low_influence : ∀ k : Fin n, sliceInfluence (n := n) (r := r) f k ≤ τ) :
    ∀ k : Fin n,
      MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k ≤ a * τ + b := by
  intro k
  calc
    MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k
        ≤ a * sliceInfluence (n := n) (r := r) f k + b := h_cube_from_slice k
    _ ≤ a * τ + b := by
          gcongr
          exact h_low_influence k

/-- Smooth slice invariance with the Lindeberg sum bounded by
`(M/6)(1/√(p(1-p)) + 3) · n √((p(1-p))⁻ⁿ (a τ + b)³)`, assuming
1) `polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every `k`,
2) the influence transfer `cubeInfluence k ≤ a · sliceInfluence k + b` with `a, b ≥ 0`, and
3) every slice influence is at most `τ` (with `τ ≥ 0`). -/
theorem invariance_smooth_slice_raw_sliceInfluenceTransfer {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (τ a b : ℝ)
    (ha_nonneg : 0 ≤ a) (hb_nonneg : 0 ≤ b) (hτ_nonneg : 0 ≤ τ)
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
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * (a * τ + b) ^ 3))) := by
  have hτ'_nonneg : 0 ≤ a * τ + b := by
    exact add_nonneg (mul_nonneg ha_nonneg hτ_nonneg) hb_nonneg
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
  exact invariance_smooth_slice_raw_uniformInfluence
    (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
    (ψ := ψ) hψ M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
    A1 A2 hderiv_bdd hderiv2_bdd
    (τ := a * τ + b) h_stage_dom h_infl_le'

/-- Smooth slice invariance with the Lindeberg sum bounded by
`(M/6)(1/√(p(1-p)) + 3) · n √((p(1-p))⁻ⁿ τ³)`, assuming directly that
`polySplitBThirdMomentSup f p k ≤ √((p(1-p))⁻ⁿ τ³)` for every `k`. -/
theorem invariance_smooth_slice_raw_polySplitBSup {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (τ : ℝ)
    (h_polySplitB_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3)) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  simpa using
    (CubeGaussian.sliceMean_close_gaussianMeanP_of_polySplitB_sup_direct
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (τ := τ) (h_polySplitB_sup := h_polySplitB_sup))

end Invariance.FKMW
