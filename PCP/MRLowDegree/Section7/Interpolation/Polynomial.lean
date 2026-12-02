import PCP.MRLowDegree.Section7.Interpolation.Slice
import PCP.MRLowDegree.Degree.TopHomogeneousPart
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The large-clique interpolating polynomial of Lemma 7.3

This file gives the polynomial construction in Lemma 7.3 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*. Given `d + 1` selected parallel
hyperplanes, their local polynomials are interpolated in the transverse coordinate to form
a global polynomial `Q = ∑ᵢ Lᵢ(t) · Pᵢ` (`largeCliqueInterpolatingPolynomial`). The file
proves the paper's two algebraic claims about this construction:

* evaluating `Q` on a selected slice recovers that slice's local polynomial;
* if all selected local polynomials have degree `≤ d`, then `Q` has total
  degree `≤ 2d`;

and the algebraic propagation steps: `Q` agrees with a second selected family of `2d + 1`
slices that meets the first family consistently, and then with every slice of the first
family (`exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies`).

The geometric part of Lemma 7.3 (extracting the two families from a large clique and
extending agreement to the rest of the clique) is in the other `Section7` modules.
-/

namespace PCP.MRLowDegree
section

noncomputable section

open scoped BigOperators

variable {K Base ι : Type*} [Field K]

/-- Add one distinguished transverse coordinate to a base coordinate space. -/
abbrev LargeCliqueCoord (Base : Type*) := Base ⊕ Unit

/-- The distinguished transverse coordinate in `Base ⊕ Unit`. -/
def transverseCoord : LargeCliqueCoord Base := Sum.inr ()

/-- Embed a base-space polynomial into the full coordinate space. -/
def liftBasePolynomial (P : MvPolynomial Base K) :
    MvPolynomial (LargeCliqueCoord Base) K :=
  MvPolynomial.rename Sum.inl P

/-- Embed a univariate polynomial as a polynomial in the transverse coordinate. -/
def liftTransversePolynomial (p : Polynomial K) :
    MvPolynomial (LargeCliqueCoord Base) K :=
  (Polynomial.toMvPolynomial (R := K)
    (σ := LargeCliqueCoord Base) (transverseCoord (Base := Base))) p

/-- A point of the full coordinate space from base coordinates and a transverse value. -/
def largeCliquePoint (base : Base → K) (t : K) :
    LargeCliqueCoord Base → K :=
  Sum.elim base (fun _ => t)

/-- Univariate coordinate substitution for a line parallel to the transverse axis. -/
def largeCliqueLineCoordinatePolynomial (base : Base → K) :
    LargeCliqueCoord Base → Polynomial K
  | Sum.inl b => Polynomial.C (base b)
  | Sum.inr _ => Polynomial.X

/-- Restrict a polynomial on `Base ⊕ Unit` to the line `t ↦ (base,t)`. -/
def largeCliqueLineRestrictionPolynomial
    (base : Base → K) (P : MvPolynomial (LargeCliqueCoord Base) K) :
    Polynomial K :=
  MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base) P

/-- Lagrange basis polynomial for a selected parallel slice. -/
def largeCliqueLagrangeBasis [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (i : ι) : Polynomial K :=
  Lagrange.basis nodes coord i

/--
The polynomial `Q` built in MR Lemma 7.3 from the first selected parallel family:
`Q = ∑_{i ∈ nodes} Lᵢ(t) · Pᵢ`, where `Lᵢ` is the Lagrange basis polynomial of node `i` in
the transverse coordinate `t` and `Pᵢ = slicePoly i` is lifted from the base coordinates.
-/
def largeCliqueInterpolatingPolynomial [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K) :
    MvPolynomial (LargeCliqueCoord Base) K :=
  ∑ i ∈ nodes,
    liftTransversePolynomial (Base := Base)
      (largeCliqueLagrangeBasis nodes coord i) *
      liftBasePolynomial (slicePoly i)

/-- Evaluation of a base polynomial after embedding into the full coordinate space. -/
theorem eval_liftBasePolynomial
    (point : LargeCliqueCoord Base → K) (P : MvPolynomial Base K) :
    MvPolynomial.eval point (liftBasePolynomial (K := K) P) =
      MvPolynomial.eval (fun b : Base => point (Sum.inl b)) P := by
  rw [liftBasePolynomial, MvPolynomial.eval_rename]
  rfl

/-- Evaluation of a univariate transverse polynomial after embedding. -/
theorem eval_liftTransversePolynomial
    (point : LargeCliqueCoord Base → K) (p : Polynomial K) :
    MvPolynomial.eval point (liftTransversePolynomial (Base := Base) p) =
      Polynomial.eval (point (transverseCoord (Base := Base))) p := by
  exact MvPolynomial.eval_toMvPolynomial point (transverseCoord (Base := Base)) p

/-- Pointwise form of the transverse-line restriction. -/
theorem eval_largeCliqueLineRestrictionPolynomial
    (base : Base → K) (P : MvPolynomial (LargeCliqueCoord Base) K) (t : K) :
    Polynomial.eval t (largeCliqueLineRestrictionPolynomial base P) =
      MvPolynomial.eval (largeCliquePoint base t) P := by
  unfold largeCliqueLineRestrictionPolynomial
  change Polynomial.aeval t
      (MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base) P) =
    MvPolynomial.aeval (largeCliquePoint base t) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun φ : LargeCliqueCoord Base → K => MvPolynomial.aeval φ P)
  funext c
  cases c <;> simp [largeCliqueLineCoordinatePolynomial, largeCliquePoint]

/-- Every coordinate on a transverse line is constant or linear. -/
theorem largeCliqueLineCoordinatePolynomial_natDegree_le_one
    (base : Base → K) (c : LargeCliqueCoord Base) :
    (largeCliqueLineCoordinatePolynomial base c).natDegree ≤ 1 := by
  cases c <;> simp [largeCliqueLineCoordinatePolynomial]

/--
Substituting a transverse line into a monomial cannot produce univariate
degree larger than the monomial's total degree.
-/
theorem largeCliqueLineRestriction_monomial_natDegree_le_monomialTotalDegree
    [DecidableEq Base] (base : Base → K)
    (m : LargeCliqueCoord Base →₀ ℕ) (c : K) :
    (MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)
        (MvPolynomial.monomial m c)).natDegree ≤
      monomialTotalDegree m := by
  classical
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap K (Polynomial K) c *
        m.prod fun i k => largeCliqueLineCoordinatePolynomial base i ^ k).natDegree
        ≤ (algebraMap K (Polynomial K) c).natDegree +
            (m.prod fun i k => largeCliqueLineCoordinatePolynomial base i ^ k).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + (m.prod fun i k => largeCliqueLineCoordinatePolynomial base i ^ k).natDegree := by
          simp
    _ = (m.prod fun i k => largeCliqueLineCoordinatePolynomial base i ^ k).natDegree := by
          ring
    _ ≤ (∏ i ∈ m.support, largeCliqueLineCoordinatePolynomial base i ^ m i).natDegree := by
          rfl
    _ ≤ ∑ i ∈ m.support,
          (largeCliqueLineCoordinatePolynomial base i ^ m i).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ m.support, m i * (largeCliqueLineCoordinatePolynomial base i).natDegree := by
          exact Finset.sum_le_sum fun i _hi => Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ m.support, m i * 1 := by
          exact Finset.sum_le_sum fun i _hi =>
            Nat.mul_le_mul_left (m i)
              (largeCliqueLineCoordinatePolynomial_natDegree_le_one base i)
    _ = monomialTotalDegree m := by
          simp [monomialTotalDegree, Finsupp.sum]

/--
Restricting a multivariate polynomial to a line parallel to the transverse
coordinate does not increase degree.
-/
theorem largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree
    [DecidableEq Base] (base : Base → K)
    (P : MvPolynomial (LargeCliqueCoord Base) K) :
    (largeCliqueLineRestrictionPolynomial base P).natDegree ≤ P.totalDegree := by
  classical
  unfold largeCliqueLineRestrictionPolynomial
  calc
    (MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base) P).natDegree =
        (MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)
          (∑ m ∈ P.support,
            MvPolynomial.monomial m ((P).coeff (m)))).natDegree := by
          rw [← MvPolynomial.as_sum P]
    _ =
        (∑ m ∈ P.support,
          MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)
            (MvPolynomial.monomial m ((P).coeff (m)))).natDegree := by
          rw [MvPolynomial.aeval_sum]
    _ ≤ P.totalDegree := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro m hm
          calc
            (MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)
                (MvPolynomial.monomial m ((P).coeff (m)))).natDegree
                ≤ monomialTotalDegree m :=
                  largeCliqueLineRestriction_monomial_natDegree_le_monomialTotalDegree
                    base m ((P).coeff (m))
            _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

/--
General univariate degree bound for substituting affine-linear coordinate
polynomials into a multivariate polynomial.
-/
theorem polynomialAeval_natDegree_le_totalDegree
    {σ : Type*} [DecidableEq σ]
    (φ : σ → Polynomial K) (hφ : ∀ i : σ, (φ i).natDegree ≤ 1)
    (P : MvPolynomial σ K) :
    (MvPolynomial.aeval φ P).natDegree ≤ P.totalDegree := by
  classical
  have hmono :
      ∀ (m : σ →₀ ℕ) (c : K),
        (MvPolynomial.aeval φ (MvPolynomial.monomial m c)).natDegree ≤
          monomialTotalDegree m := by
    intro m c
    rw [MvPolynomial.aeval_monomial]
    calc
      (algebraMap K (Polynomial K) c * m.prod fun i k => φ i ^ k).natDegree
          ≤ (algebraMap K (Polynomial K) c).natDegree +
              (m.prod fun i k => φ i ^ k).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + (m.prod fun i k => φ i ^ k).natDegree := by
            simp
      _ = (m.prod fun i k => φ i ^ k).natDegree := by
            ring
      _ ≤ (∏ i ∈ m.support, φ i ^ m i).natDegree := by
            rfl
      _ ≤ ∑ i ∈ m.support, (φ i ^ m i).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i ∈ m.support, m i * (φ i).natDegree := by
            exact Finset.sum_le_sum fun i _hi => Polynomial.natDegree_pow_le
      _ ≤ ∑ i ∈ m.support, m i * 1 := by
            exact Finset.sum_le_sum fun i _hi =>
              Nat.mul_le_mul_left (m i) (hφ i)
      _ = monomialTotalDegree m := by
            simp [monomialTotalDegree, Finsupp.sum]
  calc
    (MvPolynomial.aeval φ P).natDegree =
        (MvPolynomial.aeval φ
          (∑ m ∈ P.support,
            MvPolynomial.monomial m ((P).coeff (m)))).natDegree := by
          rw [← MvPolynomial.as_sum P]
    _ =
        (∑ m ∈ P.support,
          MvPolynomial.aeval φ
            (MvPolynomial.monomial m ((P).coeff (m)))).natDegree := by
          rw [MvPolynomial.aeval_sum]
    _ ≤ P.totalDegree := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro m hm
          exact (hmono m ((P).coeff (m))).trans
            (MvPolynomial.le_totalDegree hm)

/--
Coordinate substitution for the inner selected-family coordinate while the
outer transverse coordinate is held fixed.
-/
def largeCliqueInnerLineCoordinatePolynomial
    {Rest : Type*} (rest : Rest → K) (outer : K) :
    LargeCliqueCoord (LargeCliqueCoord Rest) → Polynomial K
  | Sum.inl c => largeCliqueLineCoordinatePolynomial rest c
  | Sum.inr _ => Polynomial.C outer

/-- Restrict a two-axis large-clique polynomial to an inner-coordinate line. -/
def largeCliqueInnerLineRestrictionPolynomial
    {Rest : Type*} (rest : Rest → K) (outer : K)
    (P : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) :
    Polynomial K :=
  MvPolynomial.aeval (largeCliqueInnerLineCoordinatePolynomial rest outer) P

/-- Pointwise evaluation of an inner-coordinate line restriction. -/
theorem eval_largeCliqueInnerLineRestrictionPolynomial
    {Rest : Type*} (rest : Rest → K) (outer u : K)
    (P : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) :
    Polynomial.eval u (largeCliqueInnerLineRestrictionPolynomial rest outer P) =
      MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest u) outer) P := by
  unfold largeCliqueInnerLineRestrictionPolynomial
  change Polynomial.aeval u
      (MvPolynomial.aeval (largeCliqueInnerLineCoordinatePolynomial rest outer) P) =
    MvPolynomial.aeval (largeCliquePoint (largeCliquePoint rest u) outer) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg
    (fun φ : LargeCliqueCoord (LargeCliqueCoord Rest) → K =>
      MvPolynomial.aeval φ P)
  funext c
  cases c with
  | inl inner =>
      cases inner <;> simp [largeCliqueInnerLineCoordinatePolynomial,
        largeCliqueLineCoordinatePolynomial, largeCliquePoint]
  | inr u0 =>
      simp [largeCliqueInnerLineCoordinatePolynomial, largeCliquePoint]

/-- Inner-coordinate line restriction does not increase total degree. -/
theorem largeCliqueInnerLineRestrictionPolynomial_natDegree_le_totalDegree
    {Rest : Type*} [DecidableEq Rest] (rest : Rest → K) (outer : K)
    (P : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) :
    (largeCliqueInnerLineRestrictionPolynomial rest outer P).natDegree ≤
      P.totalDegree := by
  unfold largeCliqueInnerLineRestrictionPolynomial
  apply polynomialAeval_natDegree_le_totalDegree
  intro c
  cases c with
  | inl inner =>
      exact largeCliqueLineCoordinatePolynomial_natDegree_le_one rest inner
  | inr u0 =>
      simp [largeCliqueInnerLineCoordinatePolynomial]

/-- The Lagrange basis has the expected value at each selected node. -/
theorem largeCliqueLagrangeBasis_eval_of_mem [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (hcoord : Set.InjOn coord nodes) {i j : ι} (hj : j ∈ nodes) :
    Polynomial.eval (coord j) (largeCliqueLagrangeBasis nodes coord i) =
      if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    exact Lagrange.eval_basis_self hcoord hj
  · rw [ite_eq_right hji]
    exact Lagrange.eval_basis_of_ne (fun hij => hji hij.symm) hj

/--
Evaluation of the interpolating polynomial at `(base, t)`: `∑ᵢ Lᵢ(t) · Pᵢ(base)`.
-/
theorem eval_largeCliqueInterpolatingPolynomial [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K)
    (base : Base → K) (t : K) :
    MvPolynomial.eval (largeCliquePoint base t)
        (largeCliqueInterpolatingPolynomial nodes coord slicePoly) =
      ∑ i ∈ nodes,
        Polynomial.eval t (largeCliqueLagrangeBasis nodes coord i) *
          MvPolynomial.eval base (slicePoly i) := by
  rw [largeCliqueInterpolatingPolynomial, MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [MvPolynomial.eval_mul]
  rw [eval_liftTransversePolynomial, eval_liftBasePolynomial]
  simp [largeCliquePoint, transverseCoord]

/--
On each transverse fiber, the interpolating polynomial restricts to the univariate
Lagrange interpolant of the values of the selected local polynomials. This connects the
explicit `Q` of MR Lemma 7.3 with the one-dimensional propagation lemmas of
`PCP.MRLowDegree.Section7.Interpolation.Basic`.
-/
theorem eval_largeCliqueInterpolatingPolynomial_eq_sliceInterpolantSection [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K)
    (base : Base → K) (t : K) :
    MvPolynomial.eval (largeCliquePoint base t)
        (largeCliqueInterpolatingPolynomial nodes coord slicePoly) =
      Polynomial.eval t
        (sliceInterpolantSection nodes coord
          (fun i base => MvPolynomial.eval base (slicePoly i)) base) := by
  rw [eval_largeCliqueInterpolatingPolynomial, sliceInterpolantSection,
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  simp [largeCliqueLagrangeBasis, mul_comm]

/--
On each selected parallel slice, the MR interpolating polynomial restricts to
the corresponding local polynomial.
-/
theorem eval_largeCliqueInterpolatingPolynomial_at_node [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K)
    (hcoord : Set.InjOn coord nodes) {i : ι} (hi : i ∈ nodes)
    (base : Base → K) :
    MvPolynomial.eval (largeCliquePoint base (coord i))
        (largeCliqueInterpolatingPolynomial nodes coord slicePoly) =
      MvPolynomial.eval base (slicePoly i) := by
  rw [eval_largeCliqueInterpolatingPolynomial]
  rw [Finset.sum_eq_single i]
  · rw [largeCliqueLagrangeBasis_eval_of_mem nodes coord hcoord hi]
    simp
  · intro j hj hji
    rw [largeCliqueLagrangeBasis_eval_of_mem nodes coord hcoord (i := j) (j := i) hi]
    simp [hji.symm]
  · intro hnot
    exact False.elim (hnot hi)

/-- A univariate polynomial embedded in one multivariate coordinate keeps its degree. -/
theorem totalDegree_liftTransversePolynomial_le_natDegree
    (p : Polynomial K) :
    (liftTransversePolynomial (Base := Base) p).totalDegree ≤ p.natDegree := by
  classical
  unfold liftTransversePolynomial
  calc
    ((Polynomial.toMvPolynomial (R := K)
        (σ := LargeCliqueCoord Base) (transverseCoord (Base := Base))) p).totalDegree =
        ((Polynomial.toMvPolynomial (R := K)
          (σ := LargeCliqueCoord Base) (transverseCoord (Base := Base)))
          (∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ n)).totalDegree := by
          rw [← p.as_sum_support_C_mul_X_pow]
    _ =
        (∑ n ∈ p.support,
          (Polynomial.toMvPolynomial (R := K)
            (σ := LargeCliqueCoord Base) (transverseCoord (Base := Base)))
            (Polynomial.C (p.coeff n) * Polynomial.X ^ n)).totalDegree := by
          rw [map_sum]
    _ ≤ p.natDegree := by
          apply MvPolynomial.totalDegree_finsetSum_le
          intro n hn
          calc
            ((Polynomial.toMvPolynomial (R := K)
              (σ := LargeCliqueCoord Base) (transverseCoord (Base := Base)))
              (Polynomial.C (p.coeff n) * Polynomial.X ^ n)).totalDegree
                ≤ n := by
                  rw [map_mul, Polynomial.toMvPolynomial_C, map_pow,
                    Polynomial.toMvPolynomial_X]
                  calc
                    (MvPolynomial.C (p.coeff n) *
                        MvPolynomial.X (transverseCoord (Base := Base)) ^ n :
                          MvPolynomial (LargeCliqueCoord Base) K).totalDegree
                        ≤ (MvPolynomial.C (p.coeff n) :
                            MvPolynomial (LargeCliqueCoord Base) K).totalDegree +
                          (MvPolynomial.X (transverseCoord (Base := Base)) ^ n :
                            MvPolynomial (LargeCliqueCoord Base) K).totalDegree :=
                          MvPolynomial.totalDegree_mul _ _
                    _ ≤ 0 + n := by simp
                    _ = n := by simp
            _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

/-- Renaming base variables into the full coordinate space does not increase total degree. -/
theorem totalDegree_liftBasePolynomial_le
    (P : MvPolynomial Base K) :
    (liftBasePolynomial (K := K) P).totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_rename_le Sum.inl P

/--
MR Lemma 7.3 degree bound for the interpolating polynomial: if `nodes` has `d + 1`
elements with distinct coordinates and every selected slice polynomial has total degree
`≤ d`, then `Q` has total degree `≤ 2d`.
-/
theorem largeCliqueInterpolatingPolynomial_totalDegree_le [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = d + 1)
    (hlocal : ∀ i : ι, i ∈ nodes → (slicePoly i).totalDegree ≤ d) :
    (largeCliqueInterpolatingPolynomial nodes coord slicePoly).totalDegree ≤ 2 * d := by
  unfold largeCliqueInterpolatingPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  calc
    (liftTransversePolynomial (Base := Base)
        (largeCliqueLagrangeBasis nodes coord i) *
        liftBasePolynomial (slicePoly i)).totalDegree
        ≤ (liftTransversePolynomial (Base := Base)
            (largeCliqueLagrangeBasis nodes coord i)).totalDegree +
          (liftBasePolynomial (slicePoly i)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ d + d := by
          exact Nat.add_le_add
            ((totalDegree_liftTransversePolynomial_le_natDegree
              (Base := Base) (largeCliqueLagrangeBasis nodes coord i)).trans
              (by
                rw [largeCliqueLagrangeBasis, Lagrange.natDegree_basis hcoord hi,
                  hcard]
                simp))
            ((totalDegree_liftBasePolynomial_le (K := K) (slicePoly i)).trans
              (hlocal i hi))
    _ = 2 * d := by ring

/--
MR Lemma 7.3 propagation for the explicit polynomial `Q`. If the selected
parallel slices agree with a degree-`≤ d` transverse family, then the
interpolating polynomial agrees with that whole family on every transverse
slice.
-/
theorem largeCliqueInterpolatingPolynomial_agrees_with_transverseSections [DecidableEq ι]
    [Fintype K] [DecidableEq K]
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K)
    (targetSection : (Base → K) → Polynomial K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = d + 1)
    (htarget_deg : ∀ base : Base → K, (targetSection base).natDegree ≤ d)
    (hclique_agreement :
      ∀ (base : Base → K) (i : ι), i ∈ nodes →
        MvPolynomial.eval base (slicePoly i) =
          Polynomial.eval (coord i) (targetSection base)) :
    ∀ (base : Base → K) (t : K),
      MvPolynomial.eval (largeCliquePoint base t)
          (largeCliqueInterpolatingPolynomial nodes coord slicePoly) =
        Polynomial.eval t (targetSection base) := by
  intro base t
  rw [eval_largeCliqueInterpolatingPolynomial_eq_sliceInterpolantSection]
  exact sliceInterpolantSection_eq_target_on_all_of_eq_at_nodes
    nodes coord (fun i base => MvPolynomial.eval base (slicePoly i))
    targetSection hcoord hcard htarget_deg hclique_agreement base t

/--
MR Lemma 7.3 first transverse propagation for the explicit polynomial `Q`.

Here the full coordinate space is `(Rest ⊕ Unit) ⊕ Unit`: the inner
distinguished coordinate is the second selected parallel family, and the
outer distinguished coordinate is the first selected family used to construct
`Q`.  If every selected first-family polynomial agrees on its intersection
with a selected second-family polynomial, then `Q` agrees with that
second-family polynomial on every line parallel to the outer coordinate inside
the selected second-family slice.
-/
theorem largeCliqueInterpolatingPolynomial_agrees_with_secondSelectedFamily
    {Rest κ : Type*} [DecidableEq Rest] [DecidableEq ι]
    [Fintype K] [DecidableEq K]
    (firstNodes : Finset ι) (firstCoord : ι → K)
    (secondNodes : Finset κ) (secondCoord : κ → K)
    (firstSlicePoly : ι → MvPolynomial (LargeCliqueCoord Rest) K)
    (secondSlicePoly : κ → MvPolynomial (LargeCliqueCoord Rest) K)
    {d : ℕ}
    (hfirst_coord : Set.InjOn firstCoord firstNodes)
    (hfirst_card : firstNodes.card = d + 1)
    (hsecond_deg :
      ∀ j : κ, j ∈ secondNodes → (secondSlicePoly j).totalDegree ≤ d)
    (hintersection :
      ∀ (i : ι), i ∈ firstNodes →
        ∀ (j : κ), j ∈ secondNodes →
          ∀ rest : Rest → K,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                (firstSlicePoly i) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                (secondSlicePoly j)) :
    ∀ (j : κ), j ∈ secondNodes →
      ∀ (rest : Rest → K) (t : K),
        MvPolynomial.eval
            (largeCliquePoint (largeCliquePoint rest (secondCoord j)) t)
            (largeCliqueInterpolatingPolynomial firstNodes firstCoord firstSlicePoly) =
          MvPolynomial.eval (largeCliquePoint rest t) (secondSlicePoly j) := by
  intro j hj rest t
  rw [eval_largeCliqueInterpolatingPolynomial_eq_sliceInterpolantSection]
  have hpdeg :
      (sliceInterpolantSection firstNodes firstCoord
        (fun i base => MvPolynomial.eval base (firstSlicePoly i))
        (largeCliquePoint rest (secondCoord j))).natDegree ≤ d := by
    exact sliceInterpolantSection_natDegree_le_of_card_eq_succ
      firstNodes firstCoord
      (fun i base => MvPolynomial.eval base (firstSlicePoly i))
      hfirst_coord hfirst_card (largeCliquePoint rest (secondCoord j))
  have hqdeg :
      (largeCliqueLineRestrictionPolynomial rest (secondSlicePoly j)).natDegree ≤ d := by
    exact (largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree
      (Base := Rest) rest (secondSlicePoly j)).trans (hsecond_deg j hj)
  have heq_nodes :
      ∀ x : K, x ∈ firstNodes.image firstCoord →
        Polynomial.eval x
            (sliceInterpolantSection firstNodes firstCoord
              (fun i base => MvPolynomial.eval base (firstSlicePoly i))
              (largeCliquePoint rest (secondCoord j))) =
          Polynomial.eval x
            (largeCliqueLineRestrictionPolynomial rest (secondSlicePoly j)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [sliceInterpolantSection_eval_of_mem firstNodes firstCoord
      (fun i base => MvPolynomial.eval base (firstSlicePoly i))
      hfirst_coord hi]
    rw [eval_largeCliqueLineRestrictionPolynomial]
    exact hintersection i hi j hj rest
  have hcard_image :
      d < (firstNodes.image firstCoord).card := by
    rw [Finset.card_image_of_injOn hfirst_coord, hfirst_card]
    exact Nat.lt_succ_self d
  have hpoly := polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
      (p := sliceInterpolantSection firstNodes firstCoord
        (fun i base => MvPolynomial.eval base (firstSlicePoly i))
        (largeCliquePoint rest (secondCoord j)))
    (q := largeCliqueLineRestrictionPolynomial rest (secondSlicePoly j))
    (S := firstNodes.image firstCoord) (d := d)
    hpdeg hqdeg hcard_image heq_nodes t
  rw [eval_largeCliqueLineRestrictionPolynomial] at hpoly
  exact hpoly

/--
MR Lemma 7.3 second propagation step. The polynomial `Q` is built from `d + 1`
construction slices of the first family. If every first-family slice agrees on its
intersections with a selected second family of `2d + 1` slices (all of degree `≤ d`), then
`Q` agrees with every selected first-family slice, not only the construction slices. The
proof first propagates `Q` to the second family
(`largeCliqueInterpolatingPolynomial_agrees_with_secondSelectedFamily`) and then back.
-/
theorem largeCliqueInterpolatingPolynomial_agrees_with_selectedFirstFamily
    {Rest κ : Type*} [DecidableEq Rest] [DecidableEq ι]
    [Fintype K] [DecidableEq K]
    (constructNodes allFirstNodes : Finset ι) (firstCoord : ι → K)
    (secondNodes : Finset κ) (secondCoord : κ → K)
    (firstSlicePoly : ι → MvPolynomial (LargeCliqueCoord Rest) K)
    (secondSlicePoly : κ → MvPolynomial (LargeCliqueCoord Rest) K)
    {d : ℕ}
    (hconstruct_subset : constructNodes ⊆ allFirstNodes)
    (hconstruct_coord : Set.InjOn firstCoord constructNodes)
    (hconstruct_card : constructNodes.card = d + 1)
    (hsecond_coord : Set.InjOn secondCoord secondNodes)
    (hsecond_card : secondNodes.card = 2 * d + 1)
    (hconstruct_deg :
      ∀ i : ι, i ∈ constructNodes → (firstSlicePoly i).totalDegree ≤ d)
    (hfirst_deg :
      ∀ i : ι, i ∈ allFirstNodes → (firstSlicePoly i).totalDegree ≤ d)
    (hsecond_deg :
      ∀ j : κ, j ∈ secondNodes → (secondSlicePoly j).totalDegree ≤ d)
    (hintersection :
      ∀ (i : ι), i ∈ allFirstNodes →
        ∀ (j : κ), j ∈ secondNodes →
          ∀ rest : Rest → K,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                (firstSlicePoly i) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                (secondSlicePoly j)) :
    ∀ (i : ι), i ∈ allFirstNodes →
      ∀ (rest : Rest → K) (u : K),
        MvPolynomial.eval
            (largeCliquePoint (largeCliquePoint rest u) (firstCoord i))
            (largeCliqueInterpolatingPolynomial constructNodes firstCoord firstSlicePoly) =
          MvPolynomial.eval (largeCliquePoint rest u) (firstSlicePoly i) := by
  intro i hi rest u
  let Q :=
    largeCliqueInterpolatingPolynomial constructNodes firstCoord firstSlicePoly
  have hQdeg : Q.totalDegree ≤ 2 * d := by
    exact largeCliqueInterpolatingPolynomial_totalDegree_le
      constructNodes firstCoord firstSlicePoly
      hconstruct_coord hconstruct_card hconstruct_deg
  have hsecond_family :
      ∀ (j : κ), j ∈ secondNodes →
        ∀ (rest : Rest → K) (t : K),
          MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest (secondCoord j)) t) Q =
            MvPolynomial.eval (largeCliquePoint rest t) (secondSlicePoly j) := by
    exact largeCliqueInterpolatingPolynomial_agrees_with_secondSelectedFamily
      constructNodes firstCoord secondNodes secondCoord
      firstSlicePoly secondSlicePoly hconstruct_coord hconstruct_card
      hsecond_deg
      (fun i hi j hj rest => hintersection i (hconstruct_subset hi) j hj rest)
  have hpdeg :
      (largeCliqueInnerLineRestrictionPolynomial rest (firstCoord i) Q).natDegree ≤
        2 * d := by
    exact (largeCliqueInnerLineRestrictionPolynomial_natDegree_le_totalDegree
      rest (firstCoord i) Q).trans hQdeg
  have hd_le_two_mul : d ≤ 2 * d := by
    nlinarith
  have hqdeg :
      (largeCliqueLineRestrictionPolynomial rest (firstSlicePoly i)).natDegree ≤
        2 * d := by
    exact (largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree
      (Base := Rest) rest (firstSlicePoly i)).trans
      ((hfirst_deg i hi).trans hd_le_two_mul)
  have heq_nodes :
      ∀ x : K, x ∈ secondNodes.image secondCoord →
        Polynomial.eval x
            (largeCliqueInnerLineRestrictionPolynomial rest (firstCoord i) Q) =
          Polynomial.eval x
            (largeCliqueLineRestrictionPolynomial rest (firstSlicePoly i)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [eval_largeCliqueInnerLineRestrictionPolynomial]
    rw [eval_largeCliqueLineRestrictionPolynomial]
    calc
      MvPolynomial.eval
          (largeCliquePoint (largeCliquePoint rest (secondCoord j))
            (firstCoord i)) Q
          = MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
              (secondSlicePoly j) := hsecond_family j hj rest (firstCoord i)
      _ = MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
              (firstSlicePoly i) := (hintersection i hi j hj rest).symm
  have hcard_image :
      2 * d < (secondNodes.image secondCoord).card := by
    rw [Finset.card_image_of_injOn hsecond_coord, hsecond_card]
    exact Nat.lt_succ_self (2 * d)
  have hpoly := polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
      (p := largeCliqueInnerLineRestrictionPolynomial rest (firstCoord i) Q)
      (q := largeCliqueLineRestrictionPolynomial rest (firstSlicePoly i))
      (S := secondNodes.image secondCoord) (d := 2 * d)
      hpdeg hqdeg hcard_image heq_nodes u
  rw [eval_largeCliqueInnerLineRestrictionPolynomial,
    eval_largeCliqueLineRestrictionPolynomial] at hpoly
  exact hpoly

/--
The algebraic part of MR Lemma 7.3 for two selected families. Given `d + 1` construction
slices inside the first family and a second family of `2d + 1` slices, all with
distinct coordinates and local polynomials of degree `≤ d`, that agree pairwise on their
intersections, there is a polynomial `Q` of total degree `≤ 2d` that agrees with every
selected slice of both families.

The geometric part of Lemma 7.3 is separate: extracting the two selected families from a
large clique, and showing that every other clique hyperplane is transverse to at least one
selected family.
-/
theorem exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies
    {Rest κ : Type*} [DecidableEq Rest] [DecidableEq ι]
    [Fintype K] [DecidableEq K]
    (constructNodes allFirstNodes : Finset ι) (firstCoord : ι → K)
    (secondNodes : Finset κ) (secondCoord : κ → K)
    (firstSlicePoly : ι → MvPolynomial (LargeCliqueCoord Rest) K)
    (secondSlicePoly : κ → MvPolynomial (LargeCliqueCoord Rest) K)
    {d : ℕ}
    (hconstruct_subset : constructNodes ⊆ allFirstNodes)
    (hconstruct_coord : Set.InjOn firstCoord constructNodes)
    (hconstruct_card : constructNodes.card = d + 1)
    (hsecond_coord : Set.InjOn secondCoord secondNodes)
    (hsecond_card : secondNodes.card = 2 * d + 1)
    (hconstruct_deg :
      ∀ i : ι, i ∈ constructNodes → (firstSlicePoly i).totalDegree ≤ d)
    (hfirst_deg :
      ∀ i : ι, i ∈ allFirstNodes → (firstSlicePoly i).totalDegree ≤ d)
    (hsecond_deg :
      ∀ j : κ, j ∈ secondNodes → (secondSlicePoly j).totalDegree ≤ d)
    (hintersection :
      ∀ (i : ι), i ∈ allFirstNodes →
        ∀ (j : κ), j ∈ secondNodes →
          ∀ rest : Rest → K,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                (firstSlicePoly i) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                (secondSlicePoly j)) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        (∀ (i : ι), i ∈ allFirstNodes →
          ∀ (rest : Rest → K) (u : K),
            MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest u) (firstCoord i)) Q =
              MvPolynomial.eval (largeCliquePoint rest u) (firstSlicePoly i)) ∧
        (∀ (j : κ), j ∈ secondNodes →
          ∀ (rest : Rest → K) (t : K),
            MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest (secondCoord j)) t) Q =
              MvPolynomial.eval (largeCliquePoint rest t) (secondSlicePoly j)) := by
  let Q :=
    largeCliqueInterpolatingPolynomial constructNodes firstCoord firstSlicePoly
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact largeCliqueInterpolatingPolynomial_totalDegree_le
      constructNodes firstCoord firstSlicePoly
      hconstruct_coord hconstruct_card hconstruct_deg
  · exact largeCliqueInterpolatingPolynomial_agrees_with_selectedFirstFamily
      constructNodes allFirstNodes firstCoord secondNodes secondCoord
      firstSlicePoly secondSlicePoly hconstruct_subset hconstruct_coord
      hconstruct_card hsecond_coord hsecond_card hconstruct_deg hfirst_deg
      hsecond_deg hintersection
  · exact largeCliqueInterpolatingPolynomial_agrees_with_secondSelectedFamily
      constructNodes firstCoord secondNodes secondCoord
      firstSlicePoly secondSlicePoly hconstruct_coord hconstruct_card
      hsecond_deg
      (fun i hi j hj rest => hintersection i (hconstruct_subset hi) j hj rest)

end

end
end PCP.MRLowDegree
