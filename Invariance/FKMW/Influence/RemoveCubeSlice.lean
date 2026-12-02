import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.Influence.CoarseTransfer

/-!
# Affine slice-to-cube influence transfer

For the harmonic extension of a degree-`d` slice function `f` with variance and squared mean at
most `1`, every cube influence is bounded by an affine function of the corresponding slice
influence:
`Inf_i^{μ_p}[harmonicExtensionBool f] ≤ Kₙ α · Inf^s_i[f] + K_d · 2α`
with `α = 1 + 4d²/(p(1-p)n)`, `Kₙ = 2n/(p(1-p)(n-d))` and `K_d = 2d/(p(1-p)(n-d))`
(`cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree`).
-/

open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-- The affine influence transfer for low-degree slice functions: under the hypotheses of
`cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`, for every `i`,
`Inf_i^{μ_p}[harmonicExtensionBool f] ≤ Kₙ α · Inf^s_i[f] + K_d · 2α` with
`α = 1 + 4d²/(p(1-p)n)`, `Kₙ = 2n/(p(1-p)(n-d))` and `K_d = 2d/(p(1-p)(n-d))`.

It is `cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_cubeSliceTransfer` with
`β = 0`, the bound `cubeSliceInfluence_i ≤ α · Inf^s_i[f]` being
`cubeSliceInfluenceBool_harmonicExtensionBool_le_mul_sliceInfluence` (similar slices). -/

lemma cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    ∀ i : Fin n,
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
        ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) *
          sliceInfluence (n := n) (r := r) f i +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  intro i
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
  have h_cubeSlice_from_slice :
      ∀ i : Fin n,
        MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool f) i ≤
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
            sliceInfluence (n := n) (r := r) f i := by
    intro i
    exact cubeSliceInfluenceBool_harmonicExtensionBool_le_mul_sliceInfluence
      (n := n) (r := r) (hrn := hrn) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large) i
  have hmain :=
    cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_cubeSliceTransfer
      (n := n) (r := r) (hn_pos := hn_pos)
      (f := f) (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
      (hn_large := hn_large) (hVar := hVar) (hMean := hMean)
      (α := (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) (β := 0)
      (h_cubeSlice_from_slice := fun i => by
        simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
          (h_cubeSlice_from_slice i))
      i
  simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hmain



end Invariance.FKMW
