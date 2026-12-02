import Slice.Harmonic.Derivative
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.L2Invariance.Main
open Function
open Finset

/-!
# L² invariance for discrete derivatives of harmonic extensions

For a degree-`d` function `f` on the slice, the squared `L²` norm of the discrete derivative
`D_i` of its harmonic extension is nearly the same on the slice and on the `μ_p` cube, `p = r/n`
(`derivative_l2_slice_cube_comparable`). The derivative definitions are in
`Slice.Harmonic.Derivative`.
-/

namespace Invariance.FKMW
open Slice Probability Boolean

open scoped BigOperators

variable {n : ℕ}


/-- `L²` comparison for discrete derivatives: for `0 < r < n`, `f` of degree at most `d`,
`p = r/n ≤ 1/2` and `n ≥ d²/(p(1-p))`, let `D_i F = discreteDerivativeFn (harmonicExtension f) i`.
Then the squared norms of `D_i F` on the slice and on the `μ_p` cube satisfy
`|‖D_i F‖²_slice - ‖D_i F‖²_{μ_p}| ≤ (4d²/(p(1-p)n)) · ‖D_i F‖²_slice`.

`D_i F` is the harmonic extension of its restriction `derivativeSliceRestriction f i`
(`harmonicExtension_derivativeSliceRestriction`), which has degree at most `d`, so the statement
is `l2_invariance_plike` applied to that restriction. -/
theorem derivative_l2_slice_cube_comparable {r : ℕ} (hrn : r < n) (hr : 0 < r)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_half : p ≤ 1/2)
    (hn_large : n ≥ d^2 / (p * (1 - p)))
    (i : Fin n) :
    let sliceL2sq := avg (fun S : Slice n r => (derivativeSliceRestriction f i S)^2)
    let cubeL2sq := cubeL2Sq n p (fun x : Fin n → Bool =>
        discreteDerivativeFn (harmonicExtension f) i (fun k => if x k then 1 else 0))
    |sliceL2sq - cubeL2sq| ≤ (4 * (d^2 / (p * (1 - p) * n))) * sliceL2sq := by
  intro sliceL2sq cubeL2sq
  -- The cube function is the harmonic extension of `derivativeSliceRestriction f i`.
  have heq := harmonicExtension_derivativeSliceRestriction (Nat.le_of_lt hrn) f i
  have hcube_eq : cubeL2sq =
      cubeL2Sq n p (fun x : Fin n → Bool =>
        harmonicExtension (derivativeSliceRestriction f i) (fun k => if x k then 1 else 0)) := by
    simp only [cubeL2sq, heq]


  -- `harmonicExtensionDegree` depends only on `n` and `r`.
  have hd_deriv : d ≤ harmonicExtensionDegree (derivativeSliceRestriction f i) := by
    simp only [harmonicExtensionDegree] at hd ⊢
    exact hd

  -- `derivativeSliceRestriction f i` is the slice restriction of the degree-`d` polynomial
  -- `discreteDerivativePoly q i`, so its components of degree above `d` vanish.
  have hdeg_deriv : ∀ s : ℕ, d < s → degreeProj s (derivativeSliceRestriction f i) = 0 := by
    intro s hs
    have hpoly_deg := harmonicExtension_hasDegreeAtMost (n := n) (r := r) f d hd hdeg
    let q := toMultilinearPoly (harmonicExtension f)
    have hq_deg : q.hasDegreeAtMost d := hpoly_deg
    let qderiv := discreteDerivativePoly q i
    have hqderiv_deg : qderiv.hasDegreeAtMost d := discreteDerivativePoly_hasDegreeAtMost q d hq_deg i
    have hf_multi : IsMultilinearFn (harmonicExtension f) :=
      (harmonicExtension_spec f).multilinear
    -- q.eval = harmonicExtension f on all inputs
    have hq_eval : ∀ x, q.eval x = harmonicExtension f x :=
      fun x => toMultilinearPoly_eval_eq_of_multilinear hf_multi x
    -- derivativeSliceRestriction f i = restrictSlice qderiv
    have h_restrict_eq : derivativeSliceRestriction f i = restrictSlice qderiv := by
      funext S
      simp only [derivativeSliceRestriction, discreteDerivativeFn, restrictSlice, qderiv,
                 LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [discreteDerivativePoly_eval]
      simp only [hq_eval]
      congr 1
    -- restrictSlice qderiv ∈ polyFilt d
    have hmem := restrictSlice_mem_polyFilt_of_hasDegreeAtMost (n := n) (r := r) qderiv d hqderiv_deg
    -- Elements of `polyFilt d` have no component of degree `s > d`.
    rw [h_restrict_eq]
    exact degreeProj_eq_zero_of_mem_polyFilt_of_gt (n := n) (r := r) hr hrn (restrictSlice qderiv) hmem hs

  -- Apply `l2_invariance_plike` to `derivativeSliceRestriction f i`.
  have hfun_eq : (fun x : Fin n → Bool =>
        discreteDerivativeFn (harmonicExtension f) i (fun k => if x k then 1 else 0)) =
      (fun x : Fin n → Bool =>
        harmonicExtension (derivativeSliceRestriction f i) (fun k => if x k then 1 else 0)) := by
    funext x
    simp only [heq]
  show |sliceL2sq - cubeL2Sq n p (fun x : Fin n → Bool =>
        discreteDerivativeFn (harmonicExtension f) i (fun k => if x k then 1 else 0))|
      ≤ 4 * (d^2 / (p * (1 - p) * n)) * sliceL2sq
  rw [hfun_eq]
  exact l2_invariance_plike (n := n) (r := r) (derivativeSliceRestriction f i)
    d hd_deriv hdeg_deriv p hp hp_pos hp_lt_half hn_large

end Invariance.FKMW
