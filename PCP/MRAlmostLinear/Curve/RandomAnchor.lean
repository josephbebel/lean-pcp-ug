import PCP.MRLowDegree.Sampling.AffineTranslate
import PCP.DHK.HadLR.Uniformity
import PCP.MRAlmostLinear.Curve.Interpolation

/-!
# Random-anchor uniformity for Moshkovitz–Raz curves

Proposition 4.1 of Moshkovitz–Raz, *Sub-constant error probabilistically checkable proof of
almost-linear size*, uses the fact that, after fixing the interpolation points at all nodes but
one, the value of the interpolating curve at any parameter that is not one of the fixed nodes is
uniform when the point at the remaining (anchor) node is uniform. The proof is a finite
affine-bijection argument: the anchor point enters the curve value with the nonzero coefficient
`L_anchor(t)` of its Lagrange basis polynomial.

## Main results

* `randomAnchorCurve_eventProb_eq`: the statement with nodes given as a `Finset K`.
* `randomAnchorCurve_eventProb_eq_indexed`: the statement with nodes indexed by `ι` and an
  injective scalar coordinate, the form used by the readers.
-/

namespace PCP.MRAlmostLinear
section
open PCP.MRLowDegree
open DHK


noncomputable section

open scoped BigOperators
open Probability

namespace PpcptoRandomCurve

variable {K σ : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] in
/--
Evaluating a Lagrange basis polynomial away from all interpolation nodes gives
a nonzero scalar.
-/
theorem eval_lagrange_basis_ne_zero_of_notMem
    (nodes : Finset K) {anchor t : K}
    (ht : t ∉ nodes) :
    Polynomial.eval t (Lagrange.basis nodes id anchor) ≠ 0 := by
  classical
  rw [Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [Finset.mem_erase] at hj
  have hanchor_ne : anchor - j ≠ 0 := sub_ne_zero.mpr hj.1.symm
  have htj : t - j ≠ 0 := by
    apply sub_ne_zero.mpr
    intro ht_eq
    exact ht (by simpa [ht_eq] using hj.2)
  unfold Lagrange.basisDivisor
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, hanchor_ne, htj]

omit [Fintype K] in
/-- The value of an interpolant is the weighted sum of node values. -/
theorem eval_lagrange_interpolate_eq_sum
    (nodes : Finset K) (values : K → K) (t : K) :
    Polynomial.eval t (Lagrange.interpolate nodes id values) =
      ∑ u ∈ nodes, values u * Polynomial.eval t (Lagrange.basis nodes id u) := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro u hu
  simp [Polynomial.eval_mul]

omit [Fintype K] [DecidableEq K] in
/-- Indexed version of `eval_lagrange_interpolate_eq_sum`. -/
theorem eval_lagrange_interpolate_eq_sum_indexed
    {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (values : ι → K) (t : K) :
    Polynomial.eval t (Lagrange.interpolate nodes coord values) =
      ∑ u ∈ nodes, values u * Polynomial.eval t (Lagrange.basis nodes coord u) := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro u hu
  simp [Polynomial.eval_mul]

omit [Fintype K] [DecidableEq K] in
/--
The anchor Lagrange basis has nonzero value away from all non-anchor nodes.
This includes the case `t = coord anchor`, where the basis value is `1`.
-/
theorem eval_lagrange_basis_ne_zero_of_notMem_erase
    {ι : Type*} [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (hcoord : Set.InjOn coord nodes) {anchor : ι} (hanchor : anchor ∈ nodes)
    {t : K}
    (ht : ∀ i : ι, i ∈ nodes → i ≠ anchor → t ≠ coord i) :
    Polynomial.eval t (Lagrange.basis nodes coord anchor) ≠ 0 := by
  classical
  rw [Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [Finset.mem_erase] at hj
  have hanchor_ne : coord anchor - coord j ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact hj.1 ((hcoord hanchor hj.2 h).symm)
  have htj : t - coord j ≠ 0 := by
    exact sub_ne_zero.mpr (ht j hj.2 hj.1)
  unfold Lagrange.basisDivisor
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, hanchor_ne, htj]

omit [Fintype K] in
/--
At a non-node parameter, the random-anchor curve value is an affine image of
the anchor point with nonzero scalar coefficient.
-/
theorem ppcptoAnchorCurve_eq_smul_add
    [Fintype σ]
    (fixedNodes : Finset K) (anchor t : K)
    (hanchor : anchor ∉ fixedNodes)
    (fixedPoint : K → σ → K) (anchorPoint : σ → K) :
    ppcptoInterpolatingCurve (insert anchor fixedNodes) id
        (fun u : K => if u = anchor then anchorPoint else fixedPoint u) t =
      (fun s : σ =>
        Polynomial.eval t (Lagrange.basis (insert anchor fixedNodes) id anchor) *
            anchorPoint s +
          ∑ u ∈ fixedNodes,
            fixedPoint u s *
              Polynomial.eval t (Lagrange.basis (insert anchor fixedNodes) id u)) := by
  classical
  funext s
  rw [ppcptoInterpolatingCurve, ppcptoInterpolatingCoordinatePolynomial,
    MvPolynomial.eval_toMvPolynomial]
  rw [eval_lagrange_interpolate_eq_sum]
  rw [Finset.sum_insert hanchor]
  have hsum :
      (∑ x ∈ fixedNodes,
          (if x = anchor then anchorPoint else fixedPoint x) s *
            Polynomial.eval t (Lagrange.basis (insert anchor fixedNodes) id x)) =
        ∑ u ∈ fixedNodes,
          fixedPoint u s *
            Polynomial.eval t (Lagrange.basis (insert anchor fixedNodes) id u) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hne : u ≠ anchor := by
      intro h
      exact hanchor (h.symm ▸ hu)
    simp [hne]
  rw [hsum]
  simp [mul_comm]

/--
Proposition 4.1 of the paper: with the points at the nodes `fixedNodes` fixed and the point at
the extra node `anchor` uniform on `σ → K`, the curve value at any parameter
`t ∉ insert anchor fixedNodes` is uniform on `σ → K`: every event `E` has the same probability.

The anchor point enters the curve value by an invertible affine map
(`ppcptoAnchorCurve_eq_smul_add`).
-/
theorem randomAnchorCurve_eventProb_eq
    [Fintype σ] [DecidableEq σ]
    (fixedNodes : Finset K) (anchor t : K)
    (hanchor : anchor ∉ fixedNodes)
    (ht : t ∉ insert anchor fixedNodes)
    (fixedPoint : K → σ → K)
    (E : (σ → K) → Prop) [DecidablePred E] :
    eventProb (fun anchorPoint : σ → K =>
      E
        (ppcptoInterpolatingCurve (insert anchor fixedNodes) id
          (fun u : K => if u = anchor then anchorPoint else fixedPoint u) t)) =
      eventProb E := by
  classical
  let c : K := Polynomial.eval t (Lagrange.basis (insert anchor fixedNodes) id anchor)
  let offset : σ → K := fun s =>
    ∑ u ∈ fixedNodes,
      fixedPoint u s *
        Polynomial.eval t (Lagrange.basis (insert anchor fixedNodes) id u)
  have hc : c ≠ 0 := by
    exact eval_lagrange_basis_ne_zero_of_notMem
      (nodes := insert anchor fixedNodes)
      (anchor := anchor) (t := t)
      ht
  have hcurve :
      (fun anchorPoint : σ → K =>
        E
          (ppcptoInterpolatingCurve (insert anchor fixedNodes) id
            (fun u : K => if u = anchor then anchorPoint else fixedPoint u) t)) =
        fun anchorPoint : σ → K => E (c • anchorPoint + offset) := by
    funext anchorPoint
    have hpoint :
        ppcptoInterpolatingCurve (insert anchor fixedNodes) id
            (fun u : K => if u = anchor then anchorPoint else fixedPoint u) t =
          c • anchorPoint + offset := by
      funext s
      rw [ppcptoAnchorCurve_eq_smul_add fixedNodes anchor t hanchor]
      rfl
    rw [hpoint]
  rw [hcurve]
  exact HadLintest.eventProb_smul_add_eq
    (F := K) (V := σ → K) E c hc offset

omit [Fintype K] [DecidableEq K] in
/--
The indexed random-anchor curve value as an affine image of the anchor point. This is the form
used by the readers, whose curve nodes are indexed by `Fin (k+1)` with a separate injective
scalar coordinate.
-/
theorem ppcptoAnchorCurve_eq_smul_add_indexed
    {ι : Type*} [DecidableEq ι] [Fintype σ]
    (nodes : Finset ι) (coord : ι → K) (anchor : ι) (hanchor : anchor ∈ nodes)
    (fixedPoint : ι → σ → K) (anchorPoint : σ → K) (t : K) :
    ppcptoInterpolatingCurve nodes coord
        (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t =
      (fun s : σ =>
        Polynomial.eval t (Lagrange.basis nodes coord anchor) *
            anchorPoint s +
          ∑ u ∈ nodes.erase anchor,
            fixedPoint u s *
              Polynomial.eval t (Lagrange.basis nodes coord u)) := by
  classical
  funext s
  rw [ppcptoInterpolatingCurve, ppcptoInterpolatingCoordinatePolynomial,
    MvPolynomial.eval_toMvPolynomial]
  rw [eval_lagrange_interpolate_eq_sum_indexed]
  rw [← Finset.add_sum_erase nodes
    (fun u => (if u = anchor then anchorPoint else fixedPoint u) s *
      Polynomial.eval t (Lagrange.basis nodes coord u)) hanchor]
  congr 1
  · simp [mul_comm]
  · apply Finset.sum_congr rfl
    intro u hu
    have hne : u ≠ anchor := (Finset.mem_erase.mp hu).1
    simp [hne]

omit [DecidableEq K] in
/--
Proposition 4.1 of the paper in the indexed-node form used by the reader. If the parameter `t`
avoids the scalars of all nodes except possibly the anchor node, then a uniform anchor point
makes the curve point at `t` uniform on `σ → K`.
-/
theorem randomAnchorCurve_eventProb_eq_indexed
    {ι : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → K) (anchor : ι) (hanchor : anchor ∈ nodes)
    (hcoord : Set.InjOn coord nodes) {t : K}
    (ht : ∀ i : ι, i ∈ nodes → i ≠ anchor → t ≠ coord i)
    (fixedPoint : ι → σ → K)
    (E : (σ → K) → Prop) [DecidablePred E] :
    eventProb (fun anchorPoint : σ → K =>
      E
        (ppcptoInterpolatingCurve nodes coord
          (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t)) =
      eventProb E := by
  classical
  let c : K := Polynomial.eval t (Lagrange.basis nodes coord anchor)
  let offset : σ → K := fun s =>
    ∑ u ∈ nodes.erase anchor,
      fixedPoint u s *
        Polynomial.eval t (Lagrange.basis nodes coord u)
  have hc : c ≠ 0 := by
    exact eval_lagrange_basis_ne_zero_of_notMem_erase
      nodes coord hcoord hanchor ht
  have hcurve :
      (fun anchorPoint : σ → K =>
        E
          (ppcptoInterpolatingCurve nodes coord
            (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t)) =
        fun anchorPoint : σ → K => E (c • anchorPoint + offset) := by
    funext anchorPoint
    have hpoint :
        ppcptoInterpolatingCurve nodes coord
            (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t =
          c • anchorPoint + offset := by
      funext s
      rw [ppcptoAnchorCurve_eq_smul_add_indexed nodes coord anchor hanchor]
      rfl
    rw [hpoint]
  rw [hcurve]
  exact HadLintest.eventProb_smul_add_eq
    (F := K) (V := σ → K) E c hc offset

end PpcptoRandomCurve

end

end
end PCP.MRAlmostLinear
