import Grassmann.Affine.PrimeField.UnivariateBridge
import PCP.MRLowDegree.Section7.Interpolation.Basic
import PCP.MRAlmostLinear.PowerSubstitution

/-!
# Curve interpolation for the Moshkovitz–Raz reader

Moshkovitz–Raz, *Sub-constant error probabilistically checkable proof of almost-linear size*,
uses curves through a fixed tuple of query points and one random anchor.  This file supplies
the algebraic core: interpolate each coordinate by a univariate Lagrange polynomial, restrict
an ambient multivariate polynomial to the resulting curve, and bound the degree of that
restriction.
-/

namespace PCP.MRAlmostLinear
section
open PCP.MRLowDegree

noncomputable section

open scoped BigOperators

variable {K ι σ : Type*} [Field K] [DecidableEq ι]

/--
The `s`-th coordinate of the curve interpolating `point i` at the scalar `coord i` for each
`i ∈ nodes`: the Lagrange interpolant of `i ↦ point i s`, viewed as a polynomial in one
variable `MvPolynomial (Fin 1) K` so that total-degree substitution lemmas apply.
-/
def ppcptoInterpolatingCoordinatePolynomial
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (s : σ) : MvPolynomial (Fin 1) K :=
  (Lagrange.interpolate nodes coord (fun i => point i s)).toMvPolynomial 0

/-- The interpolating curve `t ↦ (s ↦ coordinate polynomial s evaluated at t)`, a point of
`σ → K` for each parameter `t`. -/
def ppcptoInterpolatingCurve
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (t : K) : σ → K :=
  fun s =>
    MvPolynomial.eval (fun _ : Fin 1 => t)
      (ppcptoInterpolatingCoordinatePolynomial nodes coord point s)

/--
The curve passes through the requested point at every interpolation node.
-/
theorem ppcptoInterpolatingCoordinatePolynomial_eval_node
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes) {i : ι} (hi : i ∈ nodes) (s : σ) :
    MvPolynomial.eval (fun _ : Fin 1 => coord i)
        (ppcptoInterpolatingCoordinatePolynomial nodes coord point s) =
      point i s := by
  rw [ppcptoInterpolatingCoordinatePolynomial, MvPolynomial.eval_toMvPolynomial]
  exact lagrangeInterpolate_eval_of_mem nodes coord (fun i => point i s) hcoord hi

/--
Pointwise curve form of
`ppcptoInterpolatingCoordinatePolynomial_eval_node`.
-/
theorem ppcptoInterpolatingCurve_eval_node
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes) {i : ι} (hi : i ∈ nodes) :
    ppcptoInterpolatingCurve nodes coord point (coord i) = point i := by
  funext s
  exact ppcptoInterpolatingCoordinatePolynomial_eval_node
    nodes coord point hcoord hi s

/--
Each coordinate polynomial has total degree at most `nodes.card - 1`.
-/
theorem ppcptoInterpolatingCoordinatePolynomial_totalDegree_le_pred_card
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes) (s : σ) :
    (ppcptoInterpolatingCoordinatePolynomial nodes coord point s).totalDegree ≤
      nodes.card - 1 := by
  by_cases hpoly : Lagrange.interpolate nodes coord (fun i => point i s) = 0
  · simp [ppcptoInterpolatingCoordinatePolynomial, hpoly]
  · have hnat :
        (Lagrange.interpolate nodes coord (fun i => point i s)).natDegree ≤
          nodes.card - 1 := by
      have hlt :=
        lagrangeInterpolate_natDegree_lt_card
          nodes coord (fun i => point i s) hcoord hpoly
      omega
    exact
      (Grassmann.Affine.FiniteDifference.totalDegree_toMvPolynomial_le_natDegree
        (0 : Fin 1) (Lagrange.interpolate nodes coord (fun i => point i s))).trans hnat

/--
The restriction of an ambient polynomial `P` to the interpolating curve: `P` with each variable
`s` replaced by the `s`-th coordinate polynomial.
-/
def ppcptoCurveRestriction [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (P : MvPolynomial σ K) : MvPolynomial (Fin 1) K :=
  MvPolynomial.aeval
    (fun s : σ => ppcptoInterpolatingCoordinatePolynomial nodes coord point s) P

/--
Evaluation of the restricted polynomial is evaluation of the original
polynomial on the curve point.
-/
theorem eval_ppcptoCurveRestriction [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (P : MvPolynomial σ K) (t : K) :
    MvPolynomial.eval (fun _ : Fin 1 => t)
        (ppcptoCurveRestriction nodes coord point P) =
      MvPolynomial.eval (ppcptoInterpolatingCurve nodes coord point t) P := by
  rw [ppcptoCurveRestriction, MvPolynomial.aeval_eq_eval₂Hom]
  rw [MvPolynomial.map_eval₂Hom]
  change
    MvPolynomial.eval₂Hom
        ((MvPolynomial.eval (fun _ : Fin 1 => t)).comp
          (MvPolynomial.C : K →+* MvPolynomial (Fin 1) K))
        (fun s : σ =>
          MvPolynomial.eval (fun _ : Fin 1 => t)
            (ppcptoInterpolatingCoordinatePolynomial nodes coord point s)) P =
      MvPolynomial.eval₂Hom (RingHom.id K)
        (ppcptoInterpolatingCurve nodes coord point t) P
  apply MvPolynomial.eval₂Hom_congr
  · ext r
    simp
  · funext s
    rfl
  · rfl

/--
At an interpolation node, curve restriction recovers the original polynomial
evaluated at the corresponding prescribed point.
-/
theorem eval_ppcptoCurveRestriction_node [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes) {i : ι} (hi : i ∈ nodes)
    (P : MvPolynomial σ K) :
    MvPolynomial.eval (fun _ : Fin 1 => coord i)
        (ppcptoCurveRestriction nodes coord point P) =
      MvPolynomial.eval (point i) P := by
  rw [eval_ppcptoCurveRestriction,
    ppcptoInterpolatingCurve_eval_node nodes coord point hcoord hi]

/--
Restricting a degree-`D` polynomial to a curve through `r` interpolation
nodes has degree at most `D * (r - 1)`.
-/
theorem ppcptoCurveRestriction_totalDegree_le [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes) (P : MvPolynomial σ K) :
    (ppcptoCurveRestriction nodes coord point P).totalDegree ≤
      P.totalDegree * (nodes.card - 1) := by
  apply totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
  intro s
  exact ppcptoInterpolatingCoordinatePolynomial_totalDegree_le_pred_card
    nodes coord point hcoord s

end

end
end PCP.MRAlmostLinear
