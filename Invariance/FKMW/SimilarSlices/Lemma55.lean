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

/-!
# Similar slices (Lemma 5.5)

The similar-slices lemma (Lemma 5.5 of Filmus–Kindler–Mossel–Wimmer) at the slice `r` itself:
for a harmonic `f` on the `r`-slice of degree at most `d` with `Var f ≤ 1` and `(E f)² ≤ 1`,
`p = r/n ≤ 1/2` and `r` p-like, the averages of `ψ ∘ P` over the `r`-slice and the
`(r+1)`-slice differ by at most `C` times an explicit quantity of order `√(d/n)`, for a
`C`-Lipschitz `ψ` and the harmonic extension `P` of `f`. It is the case `ℓ = r` of
`similar_slices_expectation_close`. The file also contains a small counting identity,
`sum_ite_not_mem_eq_card_compl_mul`.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}


/-! ### A counting lemma -/

/-- `∑_{j ∉ S} a = (n - |S|) · a` for `S ⊆ Fin n`. -/
lemma sum_ite_not_mem_eq_card_compl_mul {n : ℕ} (S : Finset (Fin n)) (a : ℝ) :
    (∑ j : Fin n, (if j ∈ S then 0 else a)) = ((n - S.card : ℕ) : ℝ) * a := by
  classical
  -- Rewrite as a sum over the filtered finset.
  have hsum :
      (Finset.univ.sum (fun j : Fin n => if j ∈ S then 0 else a)) =
        (Finset.univ.filter (fun j : Fin n => j ∉ S)).sum (fun _ => a) := by
    simpa using
      (Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
        (p := fun j : Fin n => j ∉ S) (f := fun _ : Fin n => a)).symm.trans (by simp)
  -- Identify `filter` with `univ \ S` and count it.
  have hfilter :
      (Finset.univ.filter (fun j : Fin n => j ∉ S)) = (Finset.univ \ S) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hcard : (Finset.univ \ S).card = n - S.card := by
    simpa using
      (Finset.card_sdiff_of_subset (s := S) (t := (Finset.univ : Finset (Fin n)))
        (Finset.subset_univ S))
  rw [hsum]
  simp only [hfilter, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]


/-- **Similar slices** (Lemma 5.5 of Filmus–Kindler–Mossel–Wimmer), for the adjacent slices
`r` and `r + 1`. Let `0 < r < n`, `p = r/n ∈ (0, 1/2]` with `r` p-like, and let `f` on the
`r`-slice have degree at most `d` (with `d ≤ min(r, n-r)`), `n ≥ d²/(p(1-p))`, `Var[f] ≤ 1` and
`(E f)² ≤ 1`. For a `C`-Lipschitz `ψ` with `C > 0` and the harmonic extension `P` of `f`,
  `|E_{ν_r}[ψ(P)] - E_{ν_{r+1}}[ψ(P)]|
    ≤ C · √(plikeScalarFactor n p d · d/((n-r) p(1-p)) · (1 + 4d²/(p(1-p)n)) · 2)`,
which is `C · O_p(√(d/n))`. This is `similar_slices_expectation_close` with `ℓ = r`. -/
lemma similar_slices {n r : ℕ} [DecidableEq (Fin n)]
    (hn : 0 < n) (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hr_plike : isPLikeSlice n r p)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    |avg (fun S : Slice n r => ψ (harmonicExtension f (sliceIndicator S))) -
      avg (fun S : Slice n (r + 1) => ψ (harmonicExtension f (sliceIndicator S)))| ≤
      C * Real.sqrt ((plikeScalarFactor n p d * d / ((n - r) * (p * (1 - p)))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  exact similar_slices_expectation_close (n := n) (r := r) (ℓ := r)
    (hrn := Nat.le_of_lt hrn) (hℓn := hrn) (hℓ_pos := hr) (hn_pos := hn)
    (f := f) (d := d) hd hdeg (p := p) hp hp_pos hp_le_half
    hn_large hr_plike (ψ := ψ) (C := C) hC_pos hψ hVar hMean


end Invariance.FKMW
