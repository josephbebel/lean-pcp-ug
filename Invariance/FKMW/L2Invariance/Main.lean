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
# L² invariance between the slice and the cube

This file states the `p`-like parameter range (Definition 5.1 of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice*), the slice-versus-cube case of their `L²` invariance lemma
(Lemma 5.2), and the cube-side bound of Lemma 5.4 on cube influences of the harmonic extension.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-! ### L² Invariance Across Distributions -/

/-- **p-like parameter** (Definition 5.1 of Filmus–Kindler–Mossel–Wimmer).

A parameter `q` is `p`-like if `|p - q| ≤ √(p(1-p)/n)`; on this range `L²` quantities under `μ_p`
and `μ_q` are comparable. The definition itself does not require `q ∈ (0,1)`. -/
def isPLike (n : ℕ) (p q : ℝ) : Prop :=
  |p - q| ≤ Real.sqrt (p * (1 - p) / n)

/-- **L² invariance, slice versus cube** (Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer).

Let `f` be a function on the slice `Slice n r` whose degree projections vanish above `d`, where
`d ≤ harmonicExtensionDegree f = min r (n-r)`, with `p = r/n`, `0 < p ≤ 1/2` and
`n ≥ d²/(p(1-p))`. Then the squared `L²` norm of `f` on the slice and that of its harmonic
extension under `μ_p` differ by at most `4d²/(p(1-p)n)` times the slice norm:
  `|‖f‖²_{ν} - ‖f̃‖²_{μ_p}| ≤ 4d²/(p(1-p)n) · ‖f‖²_{ν}`. -/
lemma l2_invariance_plike {n r : ℕ} [DecidableEq (Fin n)] (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_half : p ≤ 1/2)
    (hn_large : n ≥ d^2 / (p * (1 - p))) :
    let sliceL2sq := avg (fun S : Slice n r => f S ^ 2)
    let cubeL2sq := cubeL2Sq n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0))
    |sliceL2sq - cubeL2sq| ≤ (4 * (d^2 / (p * (1 - p) * n))) * sliceL2sq := by
  intro sliceL2sq cubeL2sq
  classical
  -- Normalize the `DecidableEq` instance to match the one used by core lemmas.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_lt_half (by norm_num)
  simpa [sliceL2sq, cubeL2sq] using
    (harmonicExtension_norm_cube_comparable (n := n) (r := r) f d hd hdeg p hp
      (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large)

/-- **Cube influence bounded by cube slice influence** (Lemma 5.4 of
Filmus–Kindler–Mossel–Wimmer, cube side).

Let `f` be a function on `Slice n r` whose degree projections vanish above `d`, where
`d ≤ harmonicExtensionDegree f = min r (n-r)` and `2d ≤ n`, with
`p = r/n` and `0 < p ≤ 1/2`, and let `g` be the restriction of its harmonic extension to the
Boolean cube. Then under `μ_p`
`Inf_i(g) ≤ 2d/(p(1-p)(n-d)) · Var(g) + 2n/(p(1-p)(n-d)) · cubeSliceInf_i(g)`.
The proof is the paper's Fourier argument (`MultilinearPoly.cubeInfluenceBool_le_of_degree_le`). -/
lemma cube_influence_le_slice_influence {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_half : p ≤ 1/2)
    (i : Fin n) :
    MultilinearPoly.cubeInfluenceBool n p
        (fun x : Fin n → Bool =>
          harmonicExtension f (fun k : Fin n => if x k then 1 else 0)) i ≤
      (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          MultilinearPoly.cubeVarBool n p
            (fun x : Fin n → Bool =>
              harmonicExtension f (fun k : Fin n => if x k then 1 else 0)) +
        (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          MultilinearPoly.cubeSliceInfluenceBool n p
            (fun x : Fin n → Bool =>
              harmonicExtension f (fun k : Fin n => if x k then 1 else 0)) i := by
  classical
  -- Normalize the `DecidableEq` instance to match the one used by core lemmas.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_lt_half (by norm_num)
  have hn_pos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact Fin.elim0 i
  have hd_lt_n : d < n := by
    have hd_smallR : (2 * (d : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hd_small
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hd_lt_nR : (d : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hd_lt_nR

  let g : (Fin n → Bool) → ℝ :=
    fun x => harmonicExtension f (fun k : Fin n => if x k then 1 else 0)
  let q : MultilinearPoly n := toMultilinearPoly (harmonicExtension f)
  have hf_multi : IsMultilinearFn (harmonicExtension f) :=
    fun k x t => (harmonicExtension_spec f).multilinear k x t
  have hgq : (fun x : Fin n → Bool => q.eval (fun k : Fin n => if x k then 1 else 0)) = g := by
    funext x
    simpa [g, q] using
      (toMultilinearPoly_eval_eq_of_multilinear (n := n) (F := harmonicExtension f) hf_multi
        (fun k : Fin n => if x k then (1 : ℝ) else 0))

  have hq_deg : q.hasDegreeAtMost d := by
    refine hasDegreeAtMost_of_coeff_zero q ?_
    intro S hS
    simpa [q] using
      harmonicExtension_coeff_zero_of_high_degree (n := n) (r := r) f d hd hdeg S hS

  have hdeg_cube :
      ∀ S : Finset (Fin n), d < S.card → MultilinearPoly.cubeFourierCoeff n p g S = 0 := by
    intro S hS
    have hd_le : d ≤ S.card := Nat.le_of_lt hS
    have hqS : q.hasDegreeAtMost S.card :=
      MultilinearPoly.hasDegreeAtMost_mono (n := n) (p := q) hd_le hq_deg
    have hcoeff : q.coeff S = 0 := hq_deg S hS
    have hform :=
      MultilinearPoly.cubeFourierCoeff_eval_eq_sqrt_pow_mul_coeff_of_hasDegreeAtMost (n := n) (p := p)
        hp_pos hp_lt_one q S hqS
    have hform' :
        MultilinearPoly.cubeFourierCoeff n p g S =
          (Real.sqrt (p * (1 - p))) ^ S.card * q.coeff S := by
      simpa [hgq] using hform
    simp only [hform', hcoeff, mul_zero]

  have hmain :=
    MultilinearPoly.cubeInfluenceBool_le_of_degree_le (n := n) (p := p) hp_pos hp_lt_one g d hd_lt_n hdeg_cube i
  simpa [g] using hmain



end Invariance.FKMW
