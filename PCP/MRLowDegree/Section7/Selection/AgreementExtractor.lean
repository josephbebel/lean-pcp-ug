import PCP.MRLowDegree.Section7.Selection.CliqueCandidate

/-!
# Coordinate agreement data from clique consistency

Part of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear
size*. The large-clique interpolation theorem `CoordinateAgreementData.exists_candidate` takes
explicit coordinate and cut-agreement equations for two selected rich transverse families,
while a clique of the consistency graph only says that a relation `Consistent` holds between
every two distinct hyperplane vertices of a component.

This file derives the first from the second. A `PairwiseCutAgreementModel` records the
coordinates, local polynomials and degree bounds of a selected family, together with the facts
that consistency of two vertices implies the corresponding cut equation;
`toCliqueCoordinateAgreementModel` turns it into a `CliqueCoordinateAgreementModel`, and
`toCoordinateAgreementData` applies that model to a clique to obtain `CoordinateAgreementData`.
The last two theorems give, for a large component that is a clique, one polynomial explaining
every vertex.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace SelectedRichTransverseFamilies

/--
Pairwise cut-agreement model for one selected rich transverse family `F`.

The fields give coordinates `firstCoord`, `secondCoord` of the selected slices (injective on
them), local polynomials of total degree at most `d` on the slices and on the targets, and three
implications from consistency: consistency of a first-family vertex with a second-family vertex
gives agreement of their polynomials on the intersection, and consistency of a selected vertex
with a different vertex `v ∈ U` gives agreement of its slice polynomial with `targetPoly v` on the
corresponding cut. `toCliqueCoordinateAgreementModel` derives from these the target-cut
disjunction of `CliqueCoordinateAgreementModel`, using that the two selected directions are
distinct.
-/
structure PairwiseCutAgreementModel
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop) where
  firstCoord : Slice → K
  secondCoord : Slice → K
  firstSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) K
  secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) K
  first_coord_inj : Set.InjOn firstCoord F.firstSlices
  second_coord_inj : Set.InjOn secondCoord F.secondSlices
  first_degree :
    ∀ i : Slice, i ∈ F.firstSlices → (firstSlicePoly i).totalDegree ≤ d
  second_degree :
    ∀ j : Slice, j ∈ F.secondSlices → (secondSlicePoly j).totalDegree ≤ d
  target_degree :
    ∀ v : Direction × Slice, v ∈ U → (targetPoly v).totalDegree ≤ d
  selected_intersection_of_consistent :
    ∀ (i : Slice), i ∈ F.firstSlices →
      ∀ (j : Slice), j ∈ F.secondSlices →
        Consistent (F.first, i) (F.second, j) →
          ∀ rest : Rest → K,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                (firstSlicePoly i) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                (secondSlicePoly j)
  target_first_cut_of_consistent :
    ∀ v : Direction × Slice, v ∈ U →
      ∀ (i : Slice), i ∈ F.firstSlices →
        (F.first, i) ≠ v →
          Consistent (F.first, i) v →
            ∀ (rest : Rest → K) (inner : K),
              MvPolynomial.eval (largeCliquePoint rest inner) (firstSlicePoly i) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest inner) (firstCoord i))
                  (targetPoly v)
  target_second_cut_of_consistent :
    ∀ v : Direction × Slice, v ∈ U →
      ∀ (j : Slice), j ∈ F.secondSlices →
        (F.second, j) ≠ v →
          Consistent (F.second, j) v →
            ∀ (rest : Rest → K) (outer : K),
              MvPolynomial.eval (largeCliquePoint rest outer) (secondSlicePoly j) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest (secondCoord j)) outer)
                  (targetPoly v)

/--
Coordinate model for one selected rich transverse family `F`.

The first fields are the coordinates and local polynomials used by the
large-clique construction. The last two fields are the geometric
content: consistency of a first-family vertex with a second-family vertex gives the equation on
their intersection, and consistency of every other vertex of `U` with a target
vertex `v` gives one of the two target-cut alternatives.

The target-cut field asks for agreement on a whole selected slice, which the geometry does not
provide for a generic target hyperplane; `CliqueLemma73QuotientModel` states the quotient
version in a chosen chart that the paper's proof of Lemma 7.3 uses.
-/
structure CliqueCoordinateAgreementModel
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop) where
  firstCoord : Slice → K
  secondCoord : Slice → K
  firstSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) K
  secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) K
  first_coord_inj : Set.InjOn firstCoord F.firstSlices
  second_coord_inj : Set.InjOn secondCoord F.secondSlices
  first_degree :
    ∀ i : Slice, i ∈ F.firstSlices → (firstSlicePoly i).totalDegree ≤ d
  second_degree :
    ∀ j : Slice, j ∈ F.secondSlices → (secondSlicePoly j).totalDegree ≤ d
  target_degree :
    ∀ v : Direction × Slice, v ∈ U → (targetPoly v).totalDegree ≤ d
  selected_intersection_of_consistent :
    ∀ (i : Slice), i ∈ F.firstSlices →
      ∀ (j : Slice), j ∈ F.secondSlices →
        Consistent (F.first, i) (F.second, j) →
          ∀ rest : Rest → K,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                (firstSlicePoly i) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                (secondSlicePoly j)
  target_cuts_of_component_consistency :
    ∀ v : Direction × Slice, v ∈ U →
      (∀ u : Direction × Slice, u ∈ U → u ≠ v → Consistent u v) →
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
                (targetPoly v))

namespace CliqueCoordinateAgreementModel

/--
Selected first-family and second-family vertices are distinct, because the two selected
directions are. `toCoordinateAgreementData` needs this, since a clique gives consistency only
for distinct vertices.
-/
theorem first_vertex_ne_second_vertex
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (i j : Slice) :
    (F.first, i) ≠ (F.second, j) := by
  intro h
  have hdir : F.first = F.second := by
    simpa using congrArg Prod.fst h
  exact F.directions_distinct hdir

/--
The coordinate-agreement data of `F`, built from a `CliqueCoordinateAgreementModel` and
consistency of every pair of distinct vertices of `U`.
-/
def toCoordinateAgreementData
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (M : CliqueCoordinateAgreementModel
      (K := K) (V := V) (Rest := Rest) F targetPoly Consistent)
    (hraw :
      ∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v) :
    CoordinateAgreementData (K := K) (V := V) (Rest := Rest) F targetPoly where
  firstCoord := M.firstCoord
  secondCoord := M.secondCoord
  firstSlicePoly := M.firstSlicePoly
  secondSlicePoly := M.secondSlicePoly
  first_coord_inj := M.first_coord_inj
  second_coord_inj := M.second_coord_inj
  first_degree := M.first_degree
  second_degree := M.second_degree
  target_degree := M.target_degree
  selected_intersection := by
    intro i hi j hj rest
    exact M.selected_intersection_of_consistent i hi j hj
      (hraw (F.first, i) (F.second, j)
        (F.firstSlices_mem i hi) (F.secondSlices_mem j hj)
        (first_vertex_ne_second_vertex (K := K) (V := V) F i j))
      rest
  target_cuts := by
    intro v hv
    exact M.target_cuts_of_component_consistency v hv
      (fun u hu hne => hraw u v hu hv hne)

/--
`toCoordinateAgreementData` for every selected rich family at once: given a model for each `F`,
consistency of all distinct pairs in `U` yields coordinate-agreement data for each `F`.
-/
def coordinateAgreementDataProvider_of_models
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (models :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
        CliqueCoordinateAgreementModel
          (K := K) (V := V) (Rest := Rest) F targetPoly Consistent) :
    ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
      (∀ u v : Direction × Slice,
        u ∈ U → v ∈ U → u ≠ v → Consistent u v) →
        CoordinateAgreementData (K := K) (V := V) (Rest := Rest) F targetPoly := by
  intro F hraw
  exact (models F).toCoordinateAgreementData hraw

end CliqueCoordinateAgreementModel

namespace PairwiseCutAgreementModel

/--
If a target vertex does not have the first selected direction, then all first
selected vertices are distinct from it.
-/
theorem first_vertex_ne_of_target_direction_ne
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {v : Direction × Slice} (hv : v.1 ≠ F.first) (i : Slice) :
    (F.first, i) ≠ v := by
  intro h
  exact hv (by simpa using congrArg Prod.fst h.symm)

/--
If a target vertex has the first selected direction, then all second selected
vertices are distinct from it, since the two selected directions are distinct.
-/
theorem second_vertex_ne_of_target_direction_eq_first
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {v : Direction × Slice} (hv : v.1 = F.first) (j : Slice) :
    (F.second, j) ≠ v := by
  intro h
  have hsecond : F.second = v.1 := by
    simpa using congrArg Prod.fst h
  exact F.directions_distinct (hv.symm.trans hsecond.symm)

/--
Convert the primitive pairwise cut-agreement model into the coordinate model
used by `CoordinateAgreementData`.  The nontrivial step is the target-cut
disjunction: if the target is not in the first selected direction, use all
first cuts; otherwise use all second cuts.
-/
def toCliqueCoordinateAgreementModel
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (M : PairwiseCutAgreementModel
      (K := K) (V := V) (Rest := Rest) F targetPoly Consistent) :
    CliqueCoordinateAgreementModel
      (K := K) (V := V) (Rest := Rest) F targetPoly Consistent where
  firstCoord := M.firstCoord
  secondCoord := M.secondCoord
  firstSlicePoly := M.firstSlicePoly
  secondSlicePoly := M.secondSlicePoly
  first_coord_inj := M.first_coord_inj
  second_coord_inj := M.second_coord_inj
  first_degree := M.first_degree
  second_degree := M.second_degree
  target_degree := M.target_degree
  selected_intersection_of_consistent := M.selected_intersection_of_consistent
  target_cuts_of_component_consistency := by
    intro v hv hraw
    by_cases hvfirst : v.1 = F.first
    · right
      intro j hj rest outer
      have hne : (F.second, j) ≠ v :=
        second_vertex_ne_of_target_direction_eq_first
          (K := K) (V := V) F hvfirst j
      exact M.target_second_cut_of_consistent v hv j hj hne
        (hraw (F.second, j) (F.secondSlices_mem j hj) hne)
        rest outer
    · left
      intro i hi rest inner
      have hne : (F.first, i) ≠ v :=
        first_vertex_ne_of_target_direction_ne
          (K := K) (V := V) F hvfirst i
      exact M.target_first_cut_of_consistent v hv i hi hne
        (hraw (F.first, i) (F.firstSlices_mem i hi) hne)
        rest inner

/--
`toCliqueCoordinateAgreementModel` applied to a pairwise model for each selected rich family.
-/
def cliqueCoordinateAgreementModelProvider_of_pairwiseModels
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (models :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
        PairwiseCutAgreementModel
          (K := K) (V := V) (Rest := Rest) F targetPoly Consistent) :
    ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
      CliqueCoordinateAgreementModel
        (K := K) (V := V) (Rest := Rest) F targetPoly Consistent := by
  intro F
  exact (models F).toCliqueCoordinateAgreementModel

end PairwiseCutAgreementModel

end SelectedRichTransverseFamilies

namespace ComponentLargeClique

/--
Lemma 7.3 candidate for one component, from coordinate models.

Let the component label `i` of the final graph have mass at least `δ / 4`, where
`2d / |Slice| + 1 / |Direction| < δ / 4`, let `Consistent` be symmetric, and let the component
be a clique of the off-diagonal consistency graph. If every selected rich family of `i` has a
`CliqueCoordinateAgreementModel`, then one polynomial `Q` agrees with `targetPoly v` at every
point, for every vertex `v` of the component.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_from_coordinateModels
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ d : Direction, Module.finrank K (V ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {d : ℕ} {δ : ℝ}
    (hthreshold :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δ / 4)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4))
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (models :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
          (K := K) (V := V) (Rest := Rest) F targetPoly Consistent)
    (hclique :
      ∀ u v : Direction × Slice, graphComponentPart Efinal u = i →
        graphComponentPart Efinal v = i → v ≠ u →
          graphAdj (offDiagonalRelation Consistent) u v) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  exact exists_largeCliquePolynomialCandidate_for_component_from_offDiagonalClique
    (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
    dir hthreshold hi targetPoly Consistent hsymmConsistent
    (fun hraw =>
      let hdata :=
        SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel.coordinateAgreementDataProvider_of_models
          (K := K) (V := V) (Rest := Rest) (dir := dir)
          (U := i) (d := d) (targetPoly := targetPoly)
          (Consistent := Consistent) models
      match exists_selectedRichTransverseFamilies_of_component_delta_largePart
          (K := K) (V := V) (Direction := Direction) (Slice := Slice)
          dir hdir_codim hdir_inj hthreshold hi with
      | ⟨Fsel⟩ => ⟨{
          Fsel := Fsel
          data := hdata Fsel hraw
        }⟩)
    hclique

/--
The same conclusion as
`exists_largeCliquePolynomialCandidate_for_component_from_coordinateModels`, assuming a
`PairwiseCutAgreementModel` for every selected rich family of the component.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_from_pairwiseCutModels
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ d : Direction, Module.finrank K (V ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {d : ℕ} {δ : ℝ}
    (hthreshold :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δ / 4)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4))
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (models :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.PairwiseCutAgreementModel
          (K := K) (V := V) (Rest := Rest) F targetPoly Consistent)
    (hclique :
      ∀ u v : Direction × Slice, graphComponentPart Efinal u = i →
        graphComponentPart Efinal v = i → v ≠ u →
          graphAdj (offDiagonalRelation Consistent) u v) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  exact exists_largeCliquePolynomialCandidate_for_component_from_coordinateModels
    (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
    dir hdir_codim hdir_inj hthreshold hi targetPoly Consistent hsymmConsistent
    (SelectedRichTransverseFamilies.PairwiseCutAgreementModel.cliqueCoordinateAgreementModelProvider_of_pairwiseModels
        (K := K) (V := V) (Rest := Rest) (dir := dir)
        (U := i) (d := d) (targetPoly := targetPoly)
        (Consistent := Consistent) models)
    hclique

end ComponentLargeClique

end

end
end PCP.MRLowDegree
