import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.CubeGaussian.Integrability
import Invariance.FKMW.PolySplit.ThirdMomentBridge
open Finset

/-!
# Slice to cube to Gaussian, with the Lindeberg replacement sum

The comparison of the slice `ν_r` with the Gaussian measure `G_p` goes through the `p`-biased cube
`μ_p`:

  ν_r (slice)  ->  μ_p (biased cube)  ->  G_p (Gaussian).

`CubeGaussian.sliceMean_close_gaussianMeanP_of_rawBounds` combines, by the triangle inequality,
* the coarse slice-to-cube bound `slice_to_cube_lipschitz_close`, and
* the cube-to-Gaussian Lindeberg replacement inequality
  `cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped_of_bounded`.

The remaining theorems bound the replacement sum through `polySplitBThirdMomentSup`: by a
per-coordinate bound `B k`, by stage domination and a uniform cube-influence bound `τ`, or by a
direct uniform bound.

The slice-to-cube term `C √d (1/p + 1/(1-p))` (with `C ≥ 1`) is at least `4`, while `|ψ| ≤ 1`
already bounds the whole slice-versus-Gaussian difference by `2`. As stated, these theorems are
therefore weaker than that trivial bound; the informative estimate is the cube-to-Gaussian
inequality used in their proofs.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Slice Probability Boolean

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For `f` of degree `d` on the slice with `Var f ≤ 1`, `(E f)² ≤ 1`, `p = r/n ∈ (0,1)`, and `ψ`
of class `C³` with `|ψ| ≤ 1`, `|ψ'| ≤ A1`, `|ψ''| ≤ A2`, `|ψ'''| ≤ M`: the slice mean of `ψ ∘ f`
differs from the Gaussian mean of `ψ ∘ f̃` by at most `C √d (1/p + 1/(1-p))` (any `C ≥ 1`) plus
the sum over coordinates `k` of the worst-stage Lindeberg replacement error at `k`. -/
theorem sliceMean_close_gaussianMeanP_of_rawBounds
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    -- Slice -> cube hypotheses (those of the coarse bound `slice_to_cube_lipschitz_close`).
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    -- Boundedness of the first two derivatives (used only to auto-discharge integrability).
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
                        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p))
            k) := by
  classical
  -- Normalize `DecidableEq (Fin n)` so `degreeProj`/`harmonicExtensionDegree` arguments match.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hp_lt_one' : p < 1 := hp_lt_one
  have hslice_cube :
      |avg (fun S : Slice n r => ψ (f S)) -
          cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        C * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
    simpa [hp] using
      (slice_to_cube_lipschitz_close (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one')
        (ψ := ψ) (C := C) (hψ_bdd := hψ_bdd)
        (hVar := hVar) (hMean := hMean) (hd_pos := hd_pos) (hC_ge_one := hC_ge_one))
  have hcube_gauss :
      |(cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        ∑ k : Fin n,
          LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB
                        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p))
            k := by
    -- The cube-to-Gaussian Lindeberg replacement inequality.
    simpa using
      (cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped_of_bounded (n := n)
        (f := f) (p := p) (hp0 := hp_pos) (hp1 := hp_lt_one')
        (hψ := hψ) (M := M) (hM := hM)
        (A0 := 1) (A1 := A1) (A2 := A2)
        (hψ_bdd := hψ_bdd) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd))
  -- Triangle inequality: `|A - C| ≤ |A - B| + |B - C|`.
  have := abs_sub_le (avg (fun S : Slice n r => ψ (f S)))
    (cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)))
    (gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)))
  have htri :
      |avg (fun S : Slice n r => ψ (f S)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        |avg (fun S : Slice n r => ψ (f S)) -
            cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  refine le_trans htri ?_
  nlinarith [hslice_cube, hcube_gauss]

/-- `sliceMean_close_gaussianMeanP_of_rawBounds` with the replacement sum bounded through
per-coordinate bounds `B k` on the third moment `∫ |polySplitB … k|³` at every stage `s ∌ k`:
the Lindeberg term becomes `∑ₖ (M/6) · B k · (1/√(p(1-p)) + 3)`. -/
theorem sliceMean_close_gaussianMeanP_of_polySplitB_bounds
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    -- Slice -> cube hypotheses (those of the coarse bound `slice_to_cube_lipschitz_close`).
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    -- Boundedness of the first two derivatives (used only to auto-discharge integrability).
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (B : Fin n → ℝ)
    (hB :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤ B k)
    (hB_nonneg : ∀ k : Fin n, 0 ≤ B k) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n, (M / 6) * B k * ((1 / Real.sqrt (p * (1 - p))) + 3)) := by
  classical
  -- Normalize `DecidableEq (Fin n)` so `degreeProj`/`harmonicExtensionDegree` arguments match.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hp_lt_one' : p < 1 := hp_lt_one
  have hslice_cube :
      |avg (fun S : Slice n r => ψ (f S)) -
          cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        C * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
    simpa [hp] using
      (slice_to_cube_lipschitz_close (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one')
        (ψ := ψ) (C := C) (hψ_bdd := hψ_bdd)
        (hVar := hVar) (hMean := hMean) (hd_pos := hd_pos) (hC_ge_one := hC_ge_one))
  have hraw :
      |(cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        ∑ k : Fin n,
          LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB
                        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p))
            k := by
    simpa using
      (cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped_of_bounded (n := n)
        (f := f) (p := p) (hp0 := hp_pos) (hp1 := hp_lt_one')
        (hψ := hψ) (M := M) (hM := hM)
        (A0 := 1) (A1 := A1) (A2 := A2)
        (hψ_bdd := hψ_bdd) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd))
  have hcube_gauss :
      |(cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        ∑ k : Fin n, (M / 6) * B k * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
    simpa using
      (cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_rawStepSup_and_polySplitB_bound
        (n := n) (r := r) (f := f) (p := p) (hp0 := hp_pos) (hp1 := hp_lt_one')
        (ψ := ψ) (M := M) (hM_nonneg := hM_nonneg)
        (hraw := hraw) (B := B) (hB := hB) (hB_nonneg := hB_nonneg))
  -- Triangle inequality: `|A - C| ≤ |A - B| + |B - C|`.
  have := abs_sub_le (avg (fun S : Slice n r => ψ (f S)))
    (cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)))
    (gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)))
  have htri :
      |avg (fun S : Slice n r => ψ (f S)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        |avg (fun S : Slice n r => ψ (f S)) -
            cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  refine le_trans htri ?_
  nlinarith [hslice_cube, hcube_gauss]

/-- `sliceMean_close_gaussianMeanP_of_polySplitB_bounds` with
`B k = polySplitBThirdMomentSup f p k`, the maximum of the third moment over stages. -/
theorem sliceMean_close_gaussianMeanP_of_polySplitB_sup
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n,
          (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
            ((1 / Real.sqrt (p * (1 - p))) + 3)) := by
  classical
  exact
    sliceMean_close_gaussianMeanP_of_polySplitB_bounds
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (B := polySplitBThirdMomentSup (n := n) (r := r) f p)
      (hB := by
        intro s k hk
        exact le_polySplitBThirdMomentSup (n := n) (r := r) (f := f) (p := p) s k hk)
      (hB_nonneg := by
        intro k
        exact polySplitBThirdMomentSup_nonneg (n := n) (r := r) (f := f) (p := p) k)

/-- Version of `sliceMean_close_gaussianMeanP_of_polySplitB_sup` with the `polySplitB`
tail further bounded using a uniform cube-influence assumption. -/
theorem sliceMean_close_gaussianMeanP_of_polySplitB_sup_uniformInfluence
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (τ : ℝ)
    (h_stage_dom : StageDomination (n := n) (r := r) f p)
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
  have hsup :=
    sliceMean_close_gaussianMeanP_of_polySplitB_sup
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
  have htail :=
    CubeGaussian.lindeberg_tail_sum_le_of_stage_domination_and_cubeInfluence_le
      (n := n) (r := r) (f := f) (p := p) (τ := τ) (M := M)
      (hp0 := hp_pos) (hp1 := hp_lt_one) (hM_nonneg := hM_nonneg)
      h_stage_dom h_infl_le
  have hsup' : |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n,
          (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
            ((1 / Real.sqrt (p * (1 - p))) + 3)) := by
    simpa [add_assoc, add_comm, add_left_comm] using hsup
  have htail' : (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n,
          (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
            ((1 / Real.sqrt (p * (1 - p))) + 3))
      ≤ (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
          ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
            ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
    simpa [add_assoc, add_comm, add_left_comm] using
      (add_le_add_left htail (C * Real.sqrt d * (1 / p + 1 / (1 - p))))
  exact le_trans hsup' htail'

/-- Variant of `sliceMean_close_gaussianMeanP_of_polySplitB_sup_uniformInfluence` that assumes the
per-coordinate `polySplitBThirdMomentSup` bound directly, instead of deriving it from stage
domination plus influence bounds. -/
theorem sliceMean_close_gaussianMeanP_of_polySplitB_sup_direct
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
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
        polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3)) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hsup :=
    sliceMean_close_gaussianMeanP_of_polySplitB_sup
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
  have htail :
      (∑ k : Fin n,
        (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
          ((1 / Real.sqrt (p * (1 - p))) + 3))
      ≤
      (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3)) := by
    exact lindeberg_tail_sum_le_of_polySplitBThirdMomentSup_uniform
      (n := n) (r := r) (f := f) (p := p) (M := M)
      (B := Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))
      (hM_nonneg := hM_nonneg) (h_polySplitB_sup := h_polySplitB_sup)
  have hsup' : |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n,
          (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
            ((1 / Real.sqrt (p * (1 - p))) + 3)) := by
    simpa [add_assoc, add_comm, add_left_comm] using hsup
  have htail' : (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n,
          (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
            ((1 / Real.sqrt (p * (1 - p))) + 3))
      ≤ (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
          ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
            ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) := by
    simpa [add_assoc, add_comm, add_left_comm] using
      (add_le_add_left htail (C * Real.sqrt d * (1 / p + 1 / (1 - p))))
  exact le_trans hsup' htail'

/-- Variant of `sliceMean_close_gaussianMeanP_of_polySplitB_sup_direct` with an arbitrary
uniform bound `B` on `polySplitBThirdMomentSup`, such as the
low-degree analytic bound `B = sqrt(((replaceOnK p)^2)^d * τ^3)`. -/
theorem sliceMean_close_gaussianMeanP_of_polySplitB_sup_direct_bound
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (B : ℝ)
    (h_polySplitB_sup :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f p k ≤ B) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * ((n : ℝ) * B)) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hsup :=
    sliceMean_close_gaussianMeanP_of_polySplitB_sup
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
  have htail :
      (∑ k : Fin n,
        (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
          ((1 / Real.sqrt (p * (1 - p))) + 3))
      ≤
      (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * ((n : ℝ) * B) := by
    exact lindeberg_tail_sum_le_of_polySplitBThirdMomentSup_uniform
      (n := n) (r := r) (f := f) (p := p) (M := M) (B := B)
      (hM_nonneg := hM_nonneg) (h_polySplitB_sup := h_polySplitB_sup)
  have hsup' : |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (∑ k : Fin n,
          (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
            ((1 / Real.sqrt (p * (1 - p))) + 3)) := by
    simpa [add_assoc, add_comm, add_left_comm] using hsup
  have htail' :
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
          (∑ k : Fin n,
            (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
              ((1 / Real.sqrt (p * (1 - p))) + 3))
        ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
          ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * ((n : ℝ) * B)) := by
    simpa [add_assoc, add_comm, add_left_comm] using
      (add_le_add_left htail (C * Real.sqrt d * (1 / p + 1 / (1 - p))))
  exact le_trans hsup' htail'

end CubeGaussian

end

end Invariance.FKMW
