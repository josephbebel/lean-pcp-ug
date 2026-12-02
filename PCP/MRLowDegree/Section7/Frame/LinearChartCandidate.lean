import PCP.MRLowDegree.Section7.Frame.SharedAligned
import PCP.MRLowDegree.Section7.Carrier.Coverage

/-!
# The linear-chart Lagrange candidate `Q` in the proof of Lemma 7.3

Part of the formalization of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, §7.3. This module builds a variant of the ambient candidate `Q` of
the Lemma 7.3 proof, parallel to `largeCliqueAmbientCandidate`
(`PCP.MRLowDegree.Section7.Carrier.Lagrange`), in which the outer transverse coordinate
is read by a linear functional rather than a coordinate projection. An *install* below is a
represented hyperplane placed in the ambient space as `indexOfFrameBase frame base`.

## Why the outer coordinate is a functional

The aligned-frame lemma `firstFamilyInstall_pairExplains_of_linearChart`
(`PCP.MRLowDegree.Section7.Carrier.Frame`) requires
`hcolOuter : ∀ i, frame.1 i j₀ = 0`: the frame columns must vanish at the outer
ambient coordinate axis `j₀`. The frame columns `F`-span `dFirst.dir`, so `hcolOuter`
forces `dFirst.dir ⊆ {v : v j₀ = 0}`, i.e. (both have codimension 1)
`dFirst.dir = {v j₀ = 0}`, a coordinate hyperplane. This fails for a generic selected
`dFirst` (see `exists_alignedFirstFrame_transverseAxis`), so the outer transverse
coordinate is taken to be a linear functional.

## The linear functional (the paper's shared `K`-basis `y₁,…,y_k`)

The outer coordinate `j₀` is replaced by a linear functional `y_k = φ`
with `ker φ = dFirst.dir` (built by `exists_codim_one_functional`,
`PCP.MRLowDegree.Section7.Carrier.Coverage`). The outer coordinate of an install
point is then

  `φ (point x) = φ base + Σᵢ φ(embeddedᵢ) · xᵢ`,

and since every column `embeddedᵢ` lies in `dFirst.dir = ker φ`, every `φ(embeddedᵢ) = 0`,
so `φ (point x) = φ base` is constant on the carrier. This holds for arbitrary `dFirst`.

The candidate is the pullback of the abstract interpolant through the full chart `L`:

  `largeCliqueAmbientCandidateLinearChart L … :=`
  `  linearEquivPullbackPolynomial L (largeCliqueInterpolatingPolynomial …)`.

By `eval_linearEquivPullbackPolynomial`, `eval (L x) Q = eval x interpolant`.

## Main results

1. `largeCliqueAmbientCandidateLinearChart`: the candidate (a
   `linearEquivPullbackPolynomial`).
2. `largeCliqueAmbientCandidateLinearChart_totalDegree_le`: `Q.totalDegree ≤ 2·d`.
   It combines the fact that a linear substitution does not raise total degree
   (`linearPullbackPolynomial_totalDegree_le`, proved here from `bind₁`/`as_sum`, each
   substituted coordinate having `totalDegree ≤ 1`) with the interpolant's `≤ 2d` bound.
3. `outerFunctional_point_indexOfFrameBase_eq_base`: a linear functional vanishing
   on every frame column is constant, equal to `φ base`, on the install.
4. `largeCliqueAmbientCandidateLinearChart_pairExplains_node`: `Q` agrees with the local
   decoder of an install on its carrier, given the chart identity `hchart` (which follows
   from the outer functional and the inner readout), the analogue of
   `largeCliqueAmbientCandidate_pairExplains_node`.
5. `exists_fullChartLinearEquiv_pairExplains_node_of_indexOfFrameBase`: for an aligned
   first-family frame there is a functional `φ` with `ker φ = dFirst.dir` such that the
   candidate built from `φ` agrees with the install whose base satisfies
   `φ base = firstCoord node`.
-/

namespace PCP.MRLowDegree
open PCP.MRLowDegree.ReedMuller
section

open DHK

noncomputable section

open scoped BigOperators

/-! ## Linear substitutions preserve total degree

A linear substitution does not raise total degree: each variable maps to a
degree-`≤ 1` form (`linearCoordinatePolynomial`), so the `bind₁` substitution of an
`MvPolynomial` `P` has `totalDegree ≤ P.totalDegree`.  We prove this
directly from `as_sum` and `bind₁_monomial`. -/

/--
**`aeval` total-degree bound for degree-`≤ 1` substitutions.**

If every substituted polynomial `f i` has `totalDegree ≤ 1`, then `aeval f P` has
`totalDegree ≤ P.totalDegree`.  Proved by expanding `P` as a sum of monomials,
applying `bind₁_monomial`, and bounding each `∏ (f i)^(s i)` by `Σ (s i)·1 = |s|`.
-/
theorem aeval_totalDegree_le_of_totalDegree_le_one
    {σ τ R : Type*} [CommSemiring R] [Fintype σ] [DecidableEq σ]
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.aeval_eq_bind₁]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro s hs
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hbound :
      ∑ i ∈ s.support, (f i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i := by
    refine Finset.sum_le_sum ?_
    intro i _
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc s i * (f i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hf i)
      _ = s i := by ring
  refine hbound.trans ?_
  show (s.sum fun _ e => e) ≤ P.totalDegree
  exact MvPolynomial.le_totalDegree hs

end

variable {K F Rest : Type*}
variable [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F]

noncomputable section

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- The linear coordinate polynomial of a linear map has total degree `≤ 1`:
it is `∑ᵢ C(Lᵢⱼ) · Xᵢ`, a sum of degree-`≤ 1` terms. -/
theorem linearCoordinatePolynomial_totalDegree_le_one
    {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → F) →ₗ[F] (τ → F)) (j : τ) :
    (linearCoordinatePolynomial (F := F) L j).totalDegree ≤ 1 := by
  classical
  unfold linearCoordinatePolynomial
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro i _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  rw [show (MvPolynomial.X i : MvPolynomial σ F) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 by
    rw [MvPolynomial.monomial_eq]; simp]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  simp

omit [Fintype K] [Fintype F] [DecidableEq F] in
/--
**`linearPullbackPolynomial` does not raise total degree.**

For any `F`-linear map `L`, the linear pullback `aeval (linearCoordinatePolynomial L)`
of a polynomial `P` has `totalDegree ≤ P.totalDegree`, because each coordinate
polynomial has `totalDegree ≤ 1`.
-/
theorem linearPullbackPolynomial_totalDegree_le
    {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (L : (σ → F) →ₗ[F] (τ → F)) (P : MvPolynomial τ F) :
    (linearPullbackPolynomial (F := F) L P).totalDegree ≤ P.totalDegree := by
  unfold linearPullbackPolynomial
  exact aeval_totalDegree_le_of_totalDegree_le_one _
    (linearCoordinatePolynomial_totalDegree_le_one L) P

omit [Fintype K] [Fintype F] [DecidableEq F] in
/--
**`linearEquivPullbackPolynomial` does not raise total degree.**

The full-chart pullback of `P` through a linear equivalence `e` has
`totalDegree ≤ P.totalDegree`.
-/
theorem linearEquivPullbackPolynomial_totalDegree_le
    {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : (σ → F) ≃ₗ[F] (τ → F)) (P : MvPolynomial σ F) :
    (linearEquivPullbackPolynomial (F := F) e P).totalDegree ≤ P.totalDegree := by
  unfold linearEquivPullbackPolynomial
  exact linearPullbackPolynomial_totalDegree_le _ P

end

/-! ## The linear-chart candidate `Q`

The candidate is the abstract Lagrange interpolant
`largeCliqueInterpolatingPolynomial` transported to the ambient `Fin (n+1+1)`
coordinates by the full linear chart `L` (an `F`-linear equivalence, not a
relabelling of coordinates).  The pullback direction is chosen so that

  `eval (point x) Q = eval (L.symm (point x)) interpolant`,

i.e. evaluating `Q` at an ambient point reads the interpolant at the chart
coordinates `L.symm (point x)` of that point (inner readout + outer functional). -/

noncomputable section

variable [DecidableEq K]
variable {n : ℕ}

open PCP.MRLowDegree.ComponentLargeClique PCP.MRLowDegree.ReedMuller

/--
**The linear-chart ambient §7.3 candidate `Q`** (the Lagrange formula in the proof
of Lemma 7.3, with a full linear chart).

The abstract Lagrange interpolant of the first selected family, transported to the
ambient `Fin (n + 1 + 1)` coordinates by the supplied full linear chart
equivalence `L` (the inner readout `innerReadoutEquiv` combined with the outer
transverse functional `y_k`).
-/
def largeCliqueAmbientCandidateLinearChart
    {Node : Type*} [DecidableEq Node]
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F] (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F) :
    MvPolynomial (Fin (n + 1 + 1)) F :=
  linearEquivPullbackPolynomial (F := F) L
    (largeCliqueInterpolatingPolynomial firstNodes
      firstCoord firstSlicePoly)

omit [Fintype K] [Fintype F] [DecidableEq F] [DecidableEq K] in
/--
**Property (i): total degree `≤ 2d`** (proof of Lemma 7.3), via the linear chart.

If the `d + 1` first-family local polynomials have total degree `≤ d`, the
linear-chart candidate has total degree `≤ 2d`.  This is the linear-chart analogue
of `largeCliqueAmbientCandidate_totalDegree_le`: the linear pullback preserves the
degree bound (`linearEquivPullbackPolynomial_totalDegree_le`), and
the abstract interpolant has degree `≤ 2d`.
-/
theorem largeCliqueAmbientCandidateLinearChart_totalDegree_le
    {Node : Type*} [DecidableEq Node]
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F] (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    {d : ℕ}
    (hcoord : Set.InjOn firstCoord firstNodes)
    (hcard : firstNodes.card = d + 1)
    (hdeg : ∀ i ∈ firstNodes, (firstSlicePoly i).totalDegree ≤ d) :
    (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
      L firstNodes firstCoord firstSlicePoly).totalDegree ≤ 2 * d := by
  unfold largeCliqueAmbientCandidateLinearChart
  refine (linearEquivPullbackPolynomial_totalDegree_le L _).trans ?_
  exact largeCliqueInterpolatingPolynomial_totalDegree_le
    firstNodes firstCoord firstSlicePoly
    hcoord hcard hdeg

omit [Fintype K] [Fintype F] [DecidableEq F] [DecidableEq K] in
/--
**Evaluation of the linear-chart candidate at an ambient point.**

Evaluating `Q` at an ambient point `p` equals evaluating the abstract interpolant
at the chart coordinates `L.symm p` of that point.  This is the direct consequence
of `eval_linearEquivPullbackPolynomial` applied to `L.symm p` (using `L (L.symm p) = p`).
-/
theorem eval_largeCliqueAmbientCandidateLinearChart
    {Node : Type*} [DecidableEq Node]
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F] (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (p : Fin (n + 1 + 1) → F) :
    MvPolynomial.eval p
        (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
          L firstNodes firstCoord firstSlicePoly) =
      MvPolynomial.eval (L.symm p)
        (largeCliqueInterpolatingPolynomial firstNodes
          firstCoord firstSlicePoly) := by
  unfold largeCliqueAmbientCandidateLinearChart
  have h := eval_linearEquivPullbackPolynomial (F := F) L
    (largeCliqueInterpolatingPolynomial firstNodes
      firstCoord firstSlicePoly)
    (L.symm p)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

omit [DecidableEq F] [DecidableEq K] in
/--
**Linear-chart `hQline` from a chart-line substitution equality** (proof of Lemma 7.3).

For the linear-chart candidate, the represented `c`-line pullback is the abstract
transverse-line restriction provided the composed chart coordinates

`cc ↦ (L.symm (s'.point (b[c := X]))) cc`

are exactly `largeCliqueLineCoordinatePolynomial base` (hypothesis `hsub`).
-/
theorem coordinateLineRestriction_linearChartPullback_eq_lineRestriction_of_chartSubstitution
    {Node : Type*} [DecidableEq Node]
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F]
      (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (base : LargeCliqueCoord (Fin n) → F)
    (hsub : (fun cc : LargeCliqueCoord (LargeCliqueCoord (Fin n)) =>
        MvPolynomial.aeval
          (fun j : Fin (n + 1 + 1) =>
            MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
              (plowDimRepresentedHyperplanePointCoordinatePolynomial
                (K := K) (F := F) (k := n + 1) s' j))
          (linearCoordinatePolynomial (F := F) L.symm.toLinearMap cc)) =
      largeCliqueLineCoordinatePolynomial base) :
    coordinateLineRestriction (F := F) (k := n + 1) c b
        (plowDimRepresentedHyperplanePullbackPolynomial
          (K := K) (F := F) (k := n + 1) s'
          (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
            L firstNodes firstCoord firstSlicePoly)) =
      largeCliqueLineRestrictionPolynomial base
        (largeCliqueInterpolatingPolynomial firstNodes firstCoord firstSlicePoly) := by
  unfold coordinateLineRestriction plowDimRepresentedHyperplanePullbackPolynomial
    largeCliqueAmbientCandidateLinearChart linearEquivPullbackPolynomial
    linearPullbackPolynomial largeCliqueLineRestrictionPolynomial
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  rw [hsub]

omit [DecidableEq F] [DecidableEq K] in
/--
Pointwise form of the linear-chart line substitution equality.

It is enough to prove that the composed readout sends the outer abstract axis to
`X` and every inner abstract coordinate to a constant base value.
-/
theorem linearChartSubstitution_eq_lineCoordinatePolynomial_of_pointwise
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F]
      (Fin (n + 1 + 1) → F))
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (base : LargeCliqueCoord (Fin n) → F)
    (htransverse :
      MvPolynomial.aeval
          (fun j : Fin (n + 1 + 1) =>
            MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
              (plowDimRepresentedHyperplanePointCoordinatePolynomial
                (K := K) (F := F) (k := n + 1) s' j))
          (linearCoordinatePolynomial (F := F) L.symm.toLinearMap
            (transverseCoord (Base := LargeCliqueCoord (Fin n)))) =
        Polynomial.X)
    (hbase : ∀ r : LargeCliqueCoord (Fin n),
      MvPolynomial.aeval
          (fun j : Fin (n + 1 + 1) =>
            MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
              (plowDimRepresentedHyperplanePointCoordinatePolynomial
                (K := K) (F := F) (k := n + 1) s' j))
          (linearCoordinatePolynomial (F := F) L.symm.toLinearMap (Sum.inl r)) =
        Polynomial.C (base r)) :
    (fun cc : LargeCliqueCoord (LargeCliqueCoord (Fin n)) =>
        MvPolynomial.aeval
          (fun j : Fin (n + 1 + 1) =>
            MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
              (plowDimRepresentedHyperplanePointCoordinatePolynomial
                (K := K) (F := F) (k := n + 1) s' j))
          (linearCoordinatePolynomial (F := F) L.symm.toLinearMap cc)) =
      largeCliqueLineCoordinatePolynomial base := by
  funext cc
  rcases cc with r | u
  · exact hbase r
  · cases u
    rw [show (Sum.inr () : LargeCliqueCoord (LargeCliqueCoord (Fin n))) =
      transverseCoord (Base := LargeCliqueCoord (Fin n)) from rfl, htransverse]
    rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [DecidableEq K] in
/-- Evaluating a linear coordinate polynomial on an affine univariate line gives
the corresponding affine univariate readout. -/
theorem aeval_affineLine_linearCoordinatePolynomial
    {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → F) →ₗ[F] (τ → F)) (p v : σ → F) (j : τ) :
    MvPolynomial.aeval
        (fun i : σ => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X)
        (linearCoordinatePolynomial (F := F) L j) =
      Polynomial.C (L p j) + Polynomial.C (L v j) * Polynomial.X := by
  classical
  unfold linearCoordinatePolynomial
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Polynomial.algebraMap_eq]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  have hconst :
      (∑ i : σ, Polynomial.C (L (Pi.single i (1 : F)) j) * Polynomial.C (p i)) =
        Polynomial.C (L p j) := by
    simp_rw [← map_mul]
    rw [← map_sum]
    have hp := eval_linearCoordinatePolynomial (F := F) L p j
    unfold linearCoordinatePolynomial at hp
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X] at hp
    exact congrArg Polynomial.C hp
  have hslope :
      (∑ i : σ, Polynomial.C (L (Pi.single i (1 : F)) j) *
          (Polynomial.C (v i) * Polynomial.X)) =
        Polynomial.C (L v j) * Polynomial.X := by
    have hcoeff :
        (∑ i : σ, Polynomial.C (L (Pi.single i (1 : F)) j) * Polynomial.C (v i)) =
          Polynomial.C (L v j) := by
      simp_rw [← map_mul]
      rw [← map_sum]
      have hv := eval_linearCoordinatePolynomial (F := F) L v j
      unfold linearCoordinatePolynomial at hv
      simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X] at hv
      exact congrArg Polynomial.C hv
    calc
      (∑ i : σ, Polynomial.C (L (Pi.single i (1 : F)) j) *
          (Polynomial.C (v i) * Polynomial.X)) =
          (∑ i : σ, Polynomial.C (L (Pi.single i (1 : F)) j) *
            Polynomial.C (v i)) * Polynomial.X := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
      _ = Polynomial.C (L v j) * Polynomial.X := by rw [hcoeff]
  rw [hconst, hslope]

omit [DecidableEq F] [DecidableEq K] in
/--
**Linear-chart `hQline` from installed-frame linear readouts.**

For an `indexOfFrameBase frame base` install, the represented chart line
`x = b[c := X]` is a pure abstract transverse line for `L` if the constant chart
point has outer coordinate `0`, the `c`-column has outer coordinate `1`, and all
inner coordinates have zero `c`-slope.  This is the direct linear-chart analogue
of `hQline_indexOfFrameBase_of_linearReadouts`.
-/
theorem hQline_indexOfFrameBase_linearChart_of_linearReadouts
    {Node : Type*} [DecidableEq Node]
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F]
      (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (baseChart : LargeCliqueCoord (Fin n) → F)
    (htransConst :
      L.symm (base +
          frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
            (Function.update b c 0))
          (transverseCoord (Base := LargeCliqueCoord (Fin n))) = 0)
    (htransSlope :
      L.symm
          (frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
            (Pi.single c (1 : F)))
          (transverseCoord (Base := LargeCliqueCoord (Fin n))) = 1)
    (hbaseConst : ∀ r : LargeCliqueCoord (Fin n),
      L.symm (base +
          frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
            (Function.update b c 0)) (Sum.inl r) =
        baseChart r)
    (hbaseSlope : ∀ r : LargeCliqueCoord (Fin n),
      L.symm
          (frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
            (Pi.single c (1 : F))) (Sum.inl r) =
        0) :
    ∃ baseChart : LargeCliqueCoord (Fin n) → F,
      coordinateLineRestriction (F := F) (k := n + 1) c b
          (plowDimRepresentedHyperplanePullbackPolynomial
            (K := K) (F := F) (k := n + 1)
            (indexOfFrameBase (K := K) (F := F) (n := n) frame base)
            (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
              L firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial baseChart
          (largeCliqueInterpolatingPolynomial firstNodes firstCoord firstSlicePoly) := by
  classical
  let p : Fin (n + 1 + 1) → F :=
    base +
      frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
        (Function.update b c 0)
  let v : Fin (n + 1 + 1) → F :=
    frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
      (Pi.single c (1 : F))
  have hpointLine :
      (fun j : Fin (n + 1 + 1) =>
          MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
            (plowDimRepresentedHyperplanePointCoordinatePolynomial
              (K := K) (F := F) (k := n + 1)
              (indexOfFrameBase (K := K) (F := F) (n := n) frame base) j)) =
        (fun j : Fin (n + 1 + 1) => Polynomial.C (p j) + Polynomial.C (v j) * Polynomial.X) := by
    funext j
    rw [pointCoordPoly_indexOfFrameBase_eq_base_add_linearCoordinatePolynomial]
    simp only [map_add, MvPolynomial.aeval_C]
    rw [aeval_coordinateLineSubst_linearCoordinatePolynomial]
    change Polynomial.C (base j) +
        (Polynomial.C
              (frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
                (Function.update b c 0) j) +
            Polynomial.C
              (frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
                (Pi.single c (1 : F)) j) *
              Polynomial.X) =
      Polynomial.C (p j) + Polynomial.C (v j) * Polynomial.X
    rw [← add_assoc, ← map_add]
    rfl
  refine ⟨baseChart,
    coordinateLineRestriction_linearChartPullback_eq_lineRestriction_of_chartSubstitution
      (K := K) (F := F) (n := n) L firstNodes firstCoord firstSlicePoly
      (indexOfFrameBase (K := K) (F := F) (n := n) frame base) c b baseChart ?_⟩
  refine linearChartSubstitution_eq_lineCoordinatePolynomial_of_pointwise
    (K := K) (F := F) (n := n) L
    (indexOfFrameBase (K := K) (F := F) (n := n) frame base) c b baseChart ?_ ?_
  · rw [hpointLine]
    rw [aeval_affineLine_linearCoordinatePolynomial]
    simp [p, v, htransConst, htransSlope]
  · intro r
    rw [hpointLine]
    rw [aeval_affineLine_linearCoordinatePolynomial]
    simp [p, v, hbaseConst r, hbaseSlope r]

omit [DecidableEq F] [DecidableEq K] in
/--
**Property (ii) for the linear-chart candidate's pullback.**

If the represented line is a pure abstract transverse line for the chart `L`,
then the pullback of `Q` to that line has degree `≤ d`, exactly as in the paper's
`alpha_k`-degree bound.
-/
theorem largeCliqueAmbientCandidateLinearChart_pullback_coordinateLineRestriction_natDegree_le
    {Node : Type*} [DecidableEq Node]
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F]
      (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) {d : ℕ}
    (hcoord : Set.InjOn firstCoord firstNodes)
    (hcard : firstNodes.card = d + 1)
    (b : Fin (n + 1) → F)
    (hQline : ∃ base : LargeCliqueCoord (Fin n) → F,
      coordinateLineRestriction (F := F) (k := n + 1) c b
          (plowDimRepresentedHyperplanePullbackPolynomial
            (K := K) (F := F) (k := n + 1) s'
            (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
              L firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial base
          (largeCliqueInterpolatingPolynomial firstNodes firstCoord firstSlicePoly)) :
    (coordinateLineRestriction (F := F) (k := n + 1) c b
        (plowDimRepresentedHyperplanePullbackPolynomial
          (K := K) (F := F) (k := n + 1) s'
          (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
            L firstNodes firstCoord firstSlicePoly))).natDegree ≤ d := by
  obtain ⟨base, hbase⟩ := hQline
  rw [hbase]
  exact largeCliqueInterpolatingPolynomial_transverseLineRestriction_natDegree_le
    firstNodes firstCoord firstSlicePoly hcoord hcard base

omit [DecidableEq F] [DecidableEq K] in
/--
**Property (ii) for the carrier difference, linear-chart version.**

A degree-`≤ d` local decoder minus the linear-chart candidate pullback restricts to
degree `≤ d` on a represented line that is a pure transverse line in the chart. This is
the degree bound used in the cross-family Schwartz–Zippel step along lines.
-/
theorem largeCliqueAmbientCandidateLinearChart_carrierDifference_coordinateLineRestriction_natDegree_le
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F]
      (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) {d : ℕ}
    (hcoord : Set.InjOn firstCoord firstNodes)
    (hcard : firstNodes.card = d + 1)
    (b : Fin (n + 1) → F)
    (hlocal_deg :
      (coordinateLineRestriction (F := F) (k := n + 1) c b
        (localPolynomial s')).natDegree ≤ d)
    (hQline : ∃ base : LargeCliqueCoord (Fin n) → F,
      coordinateLineRestriction (F := F) (k := n + 1) c b
          (plowDimRepresentedHyperplanePullbackPolynomial
            (K := K) (F := F) (k := n + 1) s'
            (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
              L firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial base
          (largeCliqueInterpolatingPolynomial firstNodes firstCoord firstSlicePoly)) :
    (coordinateLineRestriction (F := F) (k := n + 1) c b
        (localPolynomial s' -
          plowDimRepresentedHyperplanePullbackPolynomial
            (K := K) (F := F) (k := n + 1) s'
            (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
              L firstNodes firstCoord firstSlicePoly))).natDegree ≤ d := by
  have hQ_deg :
      (coordinateLineRestriction (F := F) (k := n + 1) c b
          (plowDimRepresentedHyperplanePullbackPolynomial
            (K := K) (F := F) (k := n + 1) s'
            (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
              L firstNodes firstCoord firstSlicePoly))).natDegree ≤ d :=
    largeCliqueAmbientCandidateLinearChart_pullback_coordinateLineRestriction_natDegree_le
      L firstNodes firstCoord firstSlicePoly s' c hcoord hcard b hQline
  rw [coordinateLineRestriction, map_sub]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hlocal_deg hQ_deg)

end

/-! ## The outer functional is constant on an install

Reading the outer coordinate as the ambient coordinate `j₀` would need
`hcolOuter : ∀ i, frame.1 i j₀ = 0`, which fails for a generic `dFirst`. Instead the
outer transverse coordinate is a codim-1 linear functional `φ` with `ker φ = dFirst.dir`.
Since the install's frame columns `F`-span `dFirst.dir = ker φ`, every column lies in
`ker φ`, so `φ` takes the constant value `φ base` on the install, for any aligned frame. -/

noncomputable section

variable [Fintype Fˣ]
variable {n : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
**The outer functional is constant on an install** (the outer coordinate `y_k` in the
proof of Lemma 7.3).

For a linear functional `φ` vanishing on every embedded frame column
(`hcol : ∀ i, φ (embeddedSubfieldVector (frame.1 i)) = 0`), which holds whenever
`ker φ ⊇ frame.directionSubmodule = dFirst.dir`, the install point satisfies
`φ (point x) = φ base` for every chart parameter `x`.
-/
theorem outerFunctional_point_indexOfFrameBase_eq_base
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hcol : ∀ i : Fin (n + 1),
      φ (embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) = 0)
    (x : Fin (n + 1) → F) :
    φ ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x) =
      φ base := by
  classical
  -- The install point is `base + Σᵢ xᵢ • embeddedᵢ` pointwise.
  have hpt :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x =
        base + ∑ i : Fin (n + 1), x i •
          embeddedSubfieldVector (K := K) (F := F) (frame.1 i) := by
    funext j
    rw [point_indexOfFrameBase_apply, Pi.add_apply, Finset.sum_apply]
    refine congrArg (base j + ·) ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, embeddedSubfieldVector, mul_comm]
  rw [hpt, map_add, map_sum]
  have hzero : (∑ i : Fin (n + 1),
      φ (x i • embeddedSubfieldVector (K := K) (F := F) (frame.1 i))) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_smul, hcol i, smul_zero]
  rw [hzero, add_zero]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
**The column-vanishing hypothesis from `ker φ ⊇ dFirst.dir`.**

If the functional's kernel contains the frame's `F`-span (the represented
direction `dFirst.dir`), then it vanishes on every embedded frame column, which is
the hypothesis of `outerFunctional_point_indexOfFrameBase_eq_base`.
-/
theorem outerFunctional_columns_zero_of_directionSubmodule_le_ker
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hker : frame.directionSubmodule (K := K) (F := F) ≤ LinearMap.ker φ)
    (i : Fin (n + 1)) :
    φ (embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) = 0 := by
  have hmem : embeddedSubfieldVector (K := K) (F := F) (frame.1 i) ∈
      frame.directionSubmodule (K := K) (F := F) := by
    rw [PlowDimRepresentedHyperplaneFrame.directionSubmodule]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact (LinearMap.mem_ker).mp (hker hmem)

end

/-! ## The full chart `L`

The full linear chart reads an ambient vector by:

* its values on the inner axes `coordEquiv (Sum.inl r)`;
* the outer functional `φ`, whose kernel is the first-family direction.

On install points the inner block is identified with `innerReadoutEquiv`
(`hchart_fullChartLinearEquiv_of_indexOfFrameBase`).
-/

noncomputable section

variable [Fintype Fˣ]
variable {n : ℕ}

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The full chart readout map: inner coordinate projections plus the outer
codimension-one functional. -/
def largeCliqueFullChartReadoutLinearMap
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F) :
    (Fin (n + 1 + 1) → F) →ₗ[F]
      (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) :=
  LinearMap.pi fun cc =>
    match cc with
    | Sum.inl r => LinearMap.proj (coordEquiv (Sum.inl r))
    | Sum.inr _ => φ

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem largeCliqueFullChartReadoutLinearMap_apply_inl
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (p : Fin (n + 1 + 1) → F) (r : LargeCliqueCoord (Fin n)) :
    largeCliqueFullChartReadoutLinearMap (F := F) (n := n) coordEquiv φ p (Sum.inl r) =
      p (coordEquiv (Sum.inl r)) := by
  simp [largeCliqueFullChartReadoutLinearMap]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem largeCliqueFullChartReadoutLinearMap_apply_inr
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (p : Fin (n + 1 + 1) → F) (u : Unit) :
    largeCliqueFullChartReadoutLinearMap (F := F) (n := n) coordEquiv φ p (Sum.inr u) =
      φ p := by
  simp [largeCliqueFullChartReadoutLinearMap]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The full chart readout is injective when the inner axes enumerate the
complement of `j₀` and the outer functional sends the missed unit vector to `1`. -/
theorem largeCliqueFullChartReadoutLinearMap_injective
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1) :
    Function.Injective (largeCliqueFullChartReadoutLinearMap (F := F) (n := n) coordEquiv φ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker] at hp
  have hinner : ∀ j : Fin (n + 1 + 1), j ≠ j₀ → p j = 0 := by
    intro j hj
    obtain ⟨r, hr⟩ := he j hj
    have hcoord := congrFun hp (Sum.inl r)
    simpa [largeCliqueFullChartReadoutLinearMap, hr] using hcoord
  have houter : φ p = 0 := by
    have hcoord := congrFun hp (transverseCoord (Base := LargeCliqueCoord (Fin n)))
    simpa [largeCliqueFullChartReadoutLinearMap, transverseCoord] using hcoord
  have hp_decomp : p = p j₀ • Pi.single j₀ (1 : F) := by
    funext j
    by_cases hj : j = j₀
    · subst hj
      simp [Pi.smul_apply]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, hinner j hj]
  have hpj₀_zero : p j₀ = 0 := by
    have hφ :
        φ p = p j₀ := by
      have hφeq : φ p = φ (p j₀ • Pi.single j₀ (1 : F)) :=
        congrArg φ hp_decomp
      calc
        φ p = φ (p j₀ • Pi.single j₀ (1 : F)) := hφeq
        _ = p j₀ := by
          rw [map_smul, hφj₀, smul_eq_mul, mul_one]
    rwa [hφ] at houter
  funext j
  by_cases hj : j = j₀
  · subst hj
    exact hpj₀_zero
  · exact hinner j hj

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The full chart readout as a linear equivalence from ambient coordinates to
abstract large-clique chart coordinates. -/
def largeCliqueFullChartReadoutEquiv
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1) :
    (Fin (n + 1 + 1) → F) ≃ₗ[F]
      (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) :=
  LinearMap.linearEquivOfInjective
    (largeCliqueFullChartReadoutLinearMap (F := F) (n := n) coordEquiv φ)
    (largeCliqueFullChartReadoutLinearMap_injective
      (F := F) (n := n) coordEquiv j₀ he φ hφj₀)
    (by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
        card_largeCliqueCoord_largeCliqueCoord_fin (n := n)])

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The ambient chart equivalence `L` used by the linear-chart candidate.  Its
inverse reads inner coordinates by `coordEquiv ∘ Sum.inl` and the outer coordinate
by `φ`. -/
def largeCliqueFullChartLinearEquiv
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1) :
    (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F]
      (Fin (n + 1 + 1) → F) :=
  (largeCliqueFullChartReadoutEquiv (F := F) (n := n)
    coordEquiv j₀ he φ hφj₀).symm

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem largeCliqueFullChartLinearEquiv_symm_apply_inl
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1)
    (p : Fin (n + 1 + 1) → F) (r : LargeCliqueCoord (Fin n)) :
    (largeCliqueFullChartLinearEquiv (F := F) (n := n)
        coordEquiv j₀ he φ hφj₀).symm p (Sum.inl r) =
      p (coordEquiv (Sum.inl r)) := by
  simp [largeCliqueFullChartLinearEquiv, largeCliqueFullChartReadoutEquiv]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem largeCliqueFullChartLinearEquiv_symm_apply_inr
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1)
    (p : Fin (n + 1 + 1) → F) (u : Unit) :
    (largeCliqueFullChartLinearEquiv (F := F) (n := n)
        coordEquiv j₀ he φ hφj₀).symm p (Sum.inr u) =
      φ p := by
  simp [largeCliqueFullChartLinearEquiv, largeCliqueFullChartReadoutEquiv]

/-! ## Property (iii): `Q` explains a construction node via the full linear chart

`largeCliqueAmbientCandidateLinearChart_pairExplains_node` is the linear-chart
analogue of `largeCliqueAmbientCandidate_pairExplains_node`. Its hypotheses are:

* `hchart`: at every chart point `x` of the node `s`, the chart coordinates
  `L.symm (point x)` of the install point are exactly the abstract chart point
  `largeCliquePoint (chartParam x) (firstCoord node)`. The inner coordinates come from
  `innerReadoutEquiv`, and the outer transverse coordinate is the constant
  `firstCoord node` by `outerFunctional_point_indexOfFrameBase_eq_base` (the functional
  `y_k` vanishes on the frame columns); no condition on frame coordinates is needed.
* `hlocal`: at `x`, the local decoder of `s` equals the first-family slice polynomial
  `firstSlicePoly node` at `chartParam x`.

Together with the abstract interpolation identity these give agreement on the carrier,
as in the coordinate-chart version, for an arbitrary `dFirst`. -/

noncomputable section

variable [DecidableEq K]
variable {n : ℕ}

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/--
**Property (iii): `Q` agrees with a construction node via the full linear chart**
(proof of Lemma 7.3, `Q ≡ 𝒜` on `sᵢ`).

For a construction node `s` (a first-family member with node scalar
`firstCoord node`), the linear-chart candidate `Q` explains `s` on its carrier,
given the chart identity `hchart` (`L.symm (point x) = largeCliquePoint
(chartParam x) (algebraMap (firstCoord node))`) and the local identity `hlocal`.
`hchart` follows from the inner readout and
`outerFunctional_point_indexOfFrameBase_eq_base`, with no condition on frame coordinates.
-/
theorem largeCliqueAmbientCandidateLinearChart_pairExplains_node
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F] (Fin (n + 1 + 1) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly :
      Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (hcoord : Set.InjOn firstCoord firstNodes)
    (s : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (node : Node) (hnode : node ∈ firstNodes)
    (chartParam : (Fin (n + 1) → F) → LargeCliqueCoord (Fin n) → F)
    (hchart : ∀ x : Fin (n + 1) → F,
      L.symm
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x) =
        largeCliquePoint (chartParam x) (firstCoord node))
    (hlocal : ∀ x : Fin (n + 1) → F,
      MvPolynomial.eval x (localPolynomial s) =
        MvPolynomial.eval (chartParam x) (firstSlicePoly node)) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
        L firstNodes firstCoord firstSlicePoly) s := by
  classical
  intro x
  -- Evaluate the linear-chart candidate through the chart `L.symm` at the install point.
  rw [eval_largeCliqueAmbientCandidateLinearChart, hchart x]
  -- Abstract interpolation at the construction node `node`.
  rw [eval_largeCliqueInterpolatingPolynomial_at_node
    firstNodes firstCoord firstSlicePoly
    hcoord hnode (chartParam x)]
  -- And the local decoder reads the same first-family slice value.
  exact hlocal x

omit [DecidableEq K] [DecidableEq F] [Fintype Fˣ] in
/--
**`hchart` from componentwise chart identities.**

The hypothesis `hchart` of `largeCliqueAmbientCandidateLinearChart_pairExplains_node`
follows from two component facts on `L.symm (point x)`:

* `hinner`: the inner coordinates (`Sum.inl r`) equal `chartParam x r`
  (supplied by the inner readout `innerReadoutEquiv`);
* `houter`: the outer transverse coordinate (`Sum.inr ()`) equals the constant
  `algebraMap (firstCoord node)` (supplied by
  `outerFunctional_point_indexOfFrameBase_eq_base`).
-/
theorem hchart_linearChart_of_components
    {Node : Type*}
    (L : (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F] (Fin (n + 1 + 1) → F))
    (firstCoord : Node → F) (node : Node)
    (s : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (chartParam : (Fin (n + 1) → F) → LargeCliqueCoord (Fin n) → F)
    (hinner : ∀ (x : Fin (n + 1) → F) (r : LargeCliqueCoord (Fin n)),
      L.symm
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x)
          (Sum.inl r) = chartParam x r)
    (houter : ∀ x : Fin (n + 1) → F,
      L.symm
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x)
          (transverseCoord (Base := LargeCliqueCoord (Fin n))) =
        firstCoord node)
    (x : Fin (n + 1) → F) :
    L.symm
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s).point x) =
      largeCliquePoint (chartParam x) (firstCoord node) := by
  funext cc
  rcases cc with r | u
  · rw [largeCliquePoint]; exact hinner x r
  · cases u
    rw [largeCliquePoint]
    exact houter x

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- Full-chart `hchart` for an aligned first-family install, from the inner
readout and the outer functional readout. -/
theorem hchart_fullChartLinearEquiv_of_indexOfFrameBase
    {Node : Type*}
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (hj₀ : Pi.single j₀ (1 : F) ∉
      Submodule.span F (Set.range (fun i =>
        embeddedSubfieldVector (K := K) (F := F) (frame.1 i))))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (hcard : Fintype.card (LargeCliqueCoord (Fin n)) = n + 1)
    (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
    (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1)
    (firstCoord : Node → F) (node : Node)
    (hφbase : φ base = firstCoord node)
    (hφcols : ∀ i : Fin (n + 1),
      φ (embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) = 0)
    (hbaseInner : ∀ r : LargeCliqueCoord (Fin n), base (coordEquiv (Sum.inl r)) = 0)
    (x : Fin (n + 1) → F) :
    (largeCliqueFullChartLinearEquiv (F := F) (n := n)
        coordEquiv j₀ he φ hφj₀).symm
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x) =
      largeCliquePoint
        (PCP.FiniteLinearAlgebra.innerReadoutEquiv
          (fun i => embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) frame.2
          j₀ hj₀ (fun r => coordEquiv (Sum.inl r)) he hcard x)
        (firstCoord node) := by
  refine hchart_linearChart_of_components
    (K := K) (F := F) (n := n)
    (largeCliqueFullChartLinearEquiv (F := F) (n := n)
      coordEquiv j₀ he φ hφj₀)
    firstCoord node
    (indexOfFrameBase (K := K) (F := F) (n := n) frame base)
    (fun x =>
      PCP.FiniteLinearAlgebra.innerReadoutEquiv
        (fun i => embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) frame.2
        j₀ hj₀ (fun r => coordEquiv (Sum.inl r)) he hcard x) ?_ ?_ x
  · intro y r
    rw [largeCliqueFullChartLinearEquiv_symm_apply_inl]
    exact point_indexOfFrameBase_inner_eq_innerReadoutEquiv
      (K := K) (F := F) (n := n) frame base coordEquiv j₀ hj₀ he hcard hbaseInner y r
  · intro y
    rw [show transverseCoord (Base := LargeCliqueCoord (Fin n)) = Sum.inr () by rfl]
    rw [largeCliqueFullChartLinearEquiv_symm_apply_inr]
    exact (outerFunctional_point_indexOfFrameBase_eq_base
      (K := K) (F := F) (n := n) frame base φ hφcols y).trans hφbase

omit [Fintype Fˣ] [DecidableEq K] in
/-- The inner chart parameter of an installed aligned frame, read by the quotient
chart determined by the missed axis `j₀` and the inner axes of `coordEquiv`. -/
def installedInnerChartParam
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (j₀ : Fin (n + 1 + 1))
    (hj₀ : Pi.single j₀ (1 : F) ∉
      Submodule.span F (Set.range (fun i =>
        embeddedSubfieldVector (K := K) (F := F) (frame.1 i))))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (hcard : Fintype.card (LargeCliqueCoord (Fin n)) = n + 1)
    (x : Fin (n + 1) → F) :
    LargeCliqueCoord (Fin n) → F :=
  PCP.FiniteLinearAlgebra.innerReadoutEquiv
    (fun i => embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) frame.2
    j₀ hj₀ (fun r => coordEquiv (Sum.inl r)) he hcard x

omit [Fintype Fˣ] [DecidableEq K] in
omit [DecidableEq F] in
/--
**A first-family install agrees with the functional-chart candidate.**

For an aligned frame whose direction is `dFirst.dir` and an axis `j₀` with
`e_{j₀} ∉ span(frame)`, there is a functional `φ` with `φ e_{j₀} = 1` and
`ker φ = dFirst.dir` such that: if `φ base = firstCoord node` (and the base vanishes on
the inner axes, the local decoder being read through `installedInnerChartParam`), then
the linear-chart candidate built from `largeCliqueFullChartLinearEquiv coordEquiv j₀ he φ`
explains the install `indexOfFrameBase frame base` on its carrier.
-/
theorem exists_fullChartLinearEquiv_pairExplains_node_of_indexOfFrameBase
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (dFirst : RepresentedHyperplaneDirection K F (n + 1))
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (hframe : frame.directionSubmodule (K := K) (F := F) =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst)
    (base : ManifoldAmbient F (n + 1 + 1))
    (j₀ : Fin (n + 1 + 1))
    (hj₀ : Pi.single j₀ (1 : F) ∉
      Submodule.span F (Set.range (fun i =>
        embeddedSubfieldVector (K := K) (F := F) (frame.1 i))))
    (he : ∀ j : Fin (n + 1 + 1), j ≠ j₀ →
      ∃ r : LargeCliqueCoord (Fin n), coordEquiv (Sum.inl r) = j)
    (hcard : Fintype.card (LargeCliqueCoord (Fin n)) = n + 1)
    (firstNodes : Finset Node)
    (firstCoord : Node → F)
    (firstSlicePoly : Node → MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (hcoord : Set.InjOn firstCoord firstNodes)
    (node : Node) (hnode : node ∈ firstNodes)
    (hbaseInner : ∀ r : LargeCliqueCoord (Fin n), base (coordEquiv (Sum.inl r)) = 0)
    (hlocal : ∀ x : Fin (n + 1) → F,
      MvPolynomial.eval x
          (localPolynomial (indexOfFrameBase (K := K) (F := F) (n := n) frame base)) =
        MvPolynomial.eval
          (installedInnerChartParam (K := K) (F := F) (n := n)
            coordEquiv frame j₀ hj₀ he hcard x)
          (firstSlicePoly node)) :
    ∃ (φ : (Fin (n + 1 + 1) → F) →ₗ[F] F)
      (hφj₀ : φ (Pi.single j₀ (1 : F)) = 1),
      LinearMap.ker φ =
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst ∧
        (φ base = firstCoord node →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := n + 1) localPolynomial
            (largeCliqueAmbientCandidateLinearChart (F := F) (n := n)
              (largeCliqueFullChartLinearEquiv (F := F) (n := n)
                coordEquiv j₀ he φ hφj₀)
              firstNodes firstCoord firstSlicePoly)
            (indexOfFrameBase (K := K) (F := F) (n := n) frame base)) := by
  classical
  have hA : (Pi.single j₀ (1 : F) : ManifoldAmbient F (n + 1 + 1)) ∉
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst := by
    rw [← hframe, PlowDimRepresentedHyperplaneFrame.directionSubmodule]
    exact hj₀
  obtain ⟨φ, hφj₀, hφker⟩ :=
    exists_codim_one_functional
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dFirst)
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) dFirst)
      (Pi.single j₀ (1 : F)) hA
  refine ⟨φ, hφj₀, hφker, ?_⟩
  intro hφbase
  have hφcols : ∀ i : Fin (n + 1),
      φ (embeddedSubfieldVector (K := K) (F := F) (frame.1 i)) = 0 := by
    refine outerFunctional_columns_zero_of_directionSubmodule_le_ker
      (K := K) (F := F) (n := n) frame φ ?_
    rw [hframe, hφker]
  refine largeCliqueAmbientCandidateLinearChart_pairExplains_node
    (K := K) (F := F) (n := n) localPolynomial
    (largeCliqueFullChartLinearEquiv (F := F) (n := n)
      coordEquiv j₀ he φ hφj₀)
    firstNodes firstCoord firstSlicePoly hcoord
    (indexOfFrameBase (K := K) (F := F) (n := n) frame base)
    node hnode
    (installedInnerChartParam (K := K) (F := F) (n := n)
      coordEquiv frame j₀ hj₀ he hcard) ?_ hlocal
  intro x
  exact hchart_fullChartLinearEquiv_of_indexOfFrameBase
    (K := K) (F := F) (n := n) coordEquiv frame base j₀ hj₀ he hcard
    φ hφj₀ firstCoord node hφbase hφcols hbaseInner x

end

end

end
end PCP.MRLowDegree
