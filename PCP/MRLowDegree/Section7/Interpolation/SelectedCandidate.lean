import PCP.MRLowDegree.Section7.Propagation.InnerFinal
import PCP.MRLowDegree.Section7.Interpolation.SelectedPolynomial

/-!
# Candidate polynomial from selected clique data

The algebraic core of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, at the level of a single candidate polynomial. Given two selected rich
transverse families of a large clique (`SelectedRichTransverseFamilies`) and the local
clique-consistency equations on their intersections, the interpolating polynomial of degree
`≤ 2d` explains (agrees everywhere with) every target view whose cuts agree with one of the two
selected families.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

/-- The candidate polynomial `Q` explains the target view `v`: `Q` and `targetPoly v` have the
same value at every point. -/
def largeCliquePolynomialExplains
    (targetPoly : Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (v : Direction × Slice) : Prop :=
  ∀ point : LargeCliqueCoord (LargeCliqueCoord Rest) → K,
    MvPolynomial.eval point Q = MvPolynomial.eval point (targetPoly v)

/-- If `Q` has degree `≤ 2d`, `target` has degree `≤ d`, and they agree on the `2d + 1`
parallel slices obtained by fixing the outer coordinate to `coord i` (`i ∈ nodes`, `coord`
injective on `nodes`), then they agree at every point. This is the point-function form of
`eval_eq_on_all_parallel_slices_of_eq_on_two_mul_degree_succ_slices`. -/
theorem eval_eq_on_all_points_of_eq_on_outer_parallel_slices
    [DecidableEq Rest] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (nodes : Finset ι) (coord : ι → K)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = 2 * d + 1)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (heq_on_cuts :
      ∀ (i : ι), i ∈ nodes →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval (largeCliquePoint base (coord i)) Q =
            MvPolynomial.eval (largeCliquePoint base (coord i)) target) :
    ∀ point : LargeCliqueCoord (LargeCliqueCoord Rest) → K,
      MvPolynomial.eval point Q = MvPolynomial.eval point target := by
  intro point
  let base : LargeCliqueCoord Rest → K := fun c => point (Sum.inl c)
  let outer : K := point (Sum.inr ())
  have hpoint : largeCliquePoint base outer = point := by
    funext c
    cases c with
    | inl c =>
        simp [largeCliquePoint, base]
    | inr u =>
        simp [largeCliquePoint, outer]
  rw [← hpoint]
  exact eval_eq_on_all_parallel_slices_of_eq_on_two_mul_degree_succ_slices
    nodes coord Q target hcoord hcard hQdeg htarget_deg heq_on_cuts
    base outer

namespace SelectedRichTransverseFamilies

/--
Selected-family candidate theorem for MR Lemma 7.3.

The hypotheses are the algebraic data extracted from the clique geometry:

* the selected first/second coordinates are injective;
* selected first/second local polynomials have degree `≤ d`;
* selected first and second families agree on their pairwise intersections;
* each target vertex in `U` has degree `≤ d` and its cuts agree with either
  the first or the second selected family.

Then there is one polynomial of degree `≤ 2d` that explains every target vertex in `U`.
-/
theorem exists_largeCliqueCandidate_of_selectedFamilies_coordinateAgreement
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (firstCoord secondCoord : Slice → K)
    (firstSlicePoly secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) K)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hfirst_coord : Set.InjOn firstCoord F.firstSlices)
    (hsecond_coord : Set.InjOn secondCoord F.secondSlices)
    (hfirst_deg :
      ∀ i : Slice, i ∈ F.firstSlices → (firstSlicePoly i).totalDegree ≤ d)
    (hsecond_deg :
      ∀ j : Slice, j ∈ F.secondSlices → (secondSlicePoly j).totalDegree ≤ d)
    (htarget_deg :
      ∀ v : Direction × Slice, v ∈ U → (targetPoly v).totalDegree ≤ d)
    (hselected_intersection :
      ∀ (i : Slice), i ∈ F.firstSlices →
        ∀ (j : Slice), j ∈ F.secondSlices →
          ∀ rest : Rest → K,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                (firstSlicePoly i) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                (secondSlicePoly j))
    (htarget_cuts :
      ∀ v : Direction × Slice, v ∈ U →
        (∀ (i : Slice), i ∈ F.firstSlices →
          ∀ (rest : Rest → K) (inner : K),
            MvPolynomial.eval (largeCliquePoint rest inner) (firstSlicePoly i) =
              MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest inner) (firstCoord i))
                (targetPoly v)) ∨
        (∀ (j : Slice), j ∈ F.secondSlices →
          ∀ (rest : Rest → K) (outer : K),
            MvPolynomial.eval (largeCliquePoint rest outer) (secondSlicePoly j) =
              MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest (secondCoord j)) outer)
                (targetPoly v))) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  classical
  rcases F.exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies
      firstCoord secondCoord firstSlicePoly secondSlicePoly
      hfirst_coord hsecond_coord hfirst_deg hsecond_deg hselected_intersection with
    ⟨Q, hQdeg, hQ_first, hQ_second⟩
  refine ⟨Q, hQdeg, ?_⟩
  intro v hv
  rcases htarget_cuts v hv with hfirst | hsecond
  · intro point
    exact eval_eq_on_all_points_of_eq_on_outer_parallel_slices
      (nodes := F.firstSlices) (coord := firstCoord)
      (Q := Q) (target := targetPoly v)
      hfirst_coord F.firstSlices_card hQdeg (htarget_deg v hv)
      (by
        intro i hi base
        let rest : Rest → K := fun r => base (Sum.inl r)
        let inner : K := base (Sum.inr ())
        have hbase : largeCliquePoint rest inner = base := by
          funext c
          cases c with
          | inl r =>
              simp [largeCliquePoint, rest]
          | inr u =>
              simp [largeCliquePoint, inner]
        rw [← hbase]
        calc
          MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest inner) (firstCoord i)) Q
              = MvPolynomial.eval (largeCliquePoint rest inner) (firstSlicePoly i) :=
                hQ_first i hi rest inner
          _ = MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest inner) (firstCoord i))
              (targetPoly v) := hfirst i hi rest inner)
      point
  · intro point
    exact eval_eq_on_all_points_of_eq_on_inner_parallel_slices
      (nodes := F.secondSlices) (coord := secondCoord)
      (Q := Q) (target := targetPoly v)
      hsecond_coord F.secondSlices_card hQdeg (htarget_deg v hv)
      (by
        intro j hj rest outer
        calc
          MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest (secondCoord j)) outer) Q
              = MvPolynomial.eval (largeCliquePoint rest outer) (secondSlicePoly j) :=
                hQ_second j hj rest outer
          _ = MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest (secondCoord j)) outer)
              (targetPoly v) := hsecond j hj rest outer)
      point

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
