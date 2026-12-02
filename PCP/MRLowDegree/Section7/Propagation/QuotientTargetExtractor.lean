import PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation
import PCP.MRLowDegree.Section7.Selection.AgreementExtractor

/-!
# Extracting chosen quotient-target candidate data from clique consistency

This file gives the extractor for Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low
degree test of almost-linear size*, in the form the paper's proof uses,
as an alternative to the `CliqueCoordinateAgreementModel` extractor.

The field `CliqueCoordinateAgreementModel.target_cuts_of_component_consistency`
asks for the codim-0 target cut: the selected local polynomial agrees with the
target polynomial for *every* `rest, inner`, i.e. on the whole swept selected
slice.  Geometrically that says the entire selected slice lies inside an
arbitrary third target hyperplane, which fails for a generic cut.

`CliqueLemma73QuotientModel` keeps the interpolation data
(`firstCoord`/`firstSlicePoly`/`selected_intersection_of_consistent`) unchanged,
and replaces the codim-0 cut by the codim-1 chosen-chart field
`target_chosen_propagation_of_consistent`: given a candidate `Q` agreeing with the
selected families along their own selected coordinates, each target vertex is
explained through *one* quotient chart, either the first selected family's
chart or the second's (the `chosen_target_cuts` disjunction of
`Lemma73QuotientPropagationData`).  This is the geometry of the Schwartz–Zippel propagation
step in the paper's proof of Lemma 7.3, and it quantifies over a single chosen chart, not over
*all* quotient charts as the universal `TargetPropagationData` shape would demand.

`toLemma73QuotientCandidateData` converts the model into
`Lemma73QuotientCandidateData` (`PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation`),
whose `exists_candidate` gives the candidate polynomial.  The geometric content is
therefore isolated in the single field `target_chosen_propagation_of_consistent`.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace SelectedRichTransverseFamilies

/--
Coordinate model for one selected rich transverse family, as in the paper's proof
of Lemma 7.3: target-local chosen-chart quotient propagation instead of the codim-0
target cut.

The interpolation fields are identical to `CliqueCoordinateAgreementModel`.  The
final field `target_chosen_propagation_of_consistent` is the geometric
content: from raw component consistency and a candidate `Q` agreeing with the
two selected families along their own coordinates, each target vertex is
explained through *one* quotient chart of the first or second selected family
(a `Lemma73QuotientPropagationData`, whose `chosen_target_cuts` is a
disjunction).
-/
structure CliqueLemma73QuotientModel
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (rep : Direction → Slice → V)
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
  target_chosen_propagation_of_consistent :
    ∀ v : Direction × Slice, v ∈ U →
      (∀ u : Direction × Slice, u ∈ U → u ≠ v → Consistent u v) →
        ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
          Q.totalDegree ≤ 2 * d →
            (∀ (i : Slice), i ∈ F.firstSlices →
              ∀ (rest : Rest → K) (u : K),
                MvPolynomial.eval
                    (largeCliquePoint (largeCliquePoint rest u) (firstCoord i)) Q =
                  MvPolynomial.eval (largeCliquePoint rest u) (firstSlicePoly i)) →
            (∀ (j : Slice), j ∈ F.secondSlices →
              ∀ (rest : Rest → K) (t : K),
                MvPolynomial.eval
                    (largeCliquePoint (largeCliquePoint rest (secondCoord j)) t) Q =
                  MvPolynomial.eval (largeCliquePoint rest t) (secondSlicePoly j)) →
              Lemma73QuotientPropagationData
                (K := K) (V := V) (Rest := Rest) F rep (dir v.1) (rep v.1 v.2)
                Q (targetPoly v)

namespace CliqueLemma73QuotientModel

/--
Convert a `CliqueLemma73QuotientModel` (plus raw clique consistency on all
distinct vertices in `U`) into the `Lemma73QuotientCandidateData` taken by
`Lemma73QuotientCandidateData.exists_candidate`.  The interpolation
fields are copied, the selected-intersection is discharged exactly as in
`toCoordinateAgreementData`, and the target-chosen propagation is reordered.
-/
def toLemma73QuotientCandidateData
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {rep : Direction → Slice → V}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (M : CliqueLemma73QuotientModel
      (K := K) (V := V) (Rest := Rest) F rep targetPoly Consistent)
    (hraw :
      ∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v) :
    Lemma73QuotientCandidateData (K := K) (V := V) (Rest := Rest) F rep targetPoly where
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
        (CliqueCoordinateAgreementModel.first_vertex_ne_second_vertex
          (K := K) (V := V) F i j))
      rest
  target_chosen_propagation := by
    intro Q hQdeg hQfirst hQsecond v hv
    exact M.target_chosen_propagation_of_consistent v hv
      (fun u hu hne => hraw u v hu hv hne) Q hQdeg hQfirst hQsecond

/--
Family-indexed form of `toLemma73QuotientCandidateData`: given a chosen-chart
quotient-target model for every selected rich family, raw clique
consistency gives the `Lemma73QuotientCandidateData` for each family.
-/
def lemma73QuotientCandidateDataProvider_of_models
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {rep : Direction → Slice → V}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (models :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
        CliqueLemma73QuotientModel
          (K := K) (V := V) (Rest := Rest) F rep targetPoly Consistent) :
    ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
      (∀ u v : Direction × Slice,
        u ∈ U → v ∈ U → u ≠ v → Consistent u v) →
        Lemma73QuotientCandidateData (K := K) (V := V) (Rest := Rest) F rep targetPoly := by
  intro F hraw
  exact (models F).toLemma73QuotientCandidateData hraw

end CliqueLemma73QuotientModel

end SelectedRichTransverseFamilies

namespace ComponentLargeClique

/--
Component-level MR Lemma 7.3 candidate theorem from chosen-chart
quotient-target coordinate models and off-diagonal clique consistency.

This is the chosen-chart analogue of
`exists_largeCliquePolynomialCandidate_for_component_from_coordinateModels`: the
hypothesis `models` gives the `CliqueLemma73QuotientModel` fields for the concrete
hyperplane geometry (in particular the codim-1 chosen-chart field
`target_chosen_propagation_of_consistent`), and the component clique supplies the
raw pairwise consistency.  The candidate is built through
`Lemma73QuotientCandidateData.exists_candidate`, which uses neither the codim-0
target cut nor the stronger universal `TargetPropagationData`.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_from_lemma73QuotientModels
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
    (rep : Direction → Slice → V)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (models :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.CliqueLemma73QuotientModel
          (K := K) (V := V) (Rest := Rest) F rep targetPoly Consistent)
    (hclique :
      ∀ u v : Direction × Slice, graphComponentPart Efinal u = i →
        graphComponentPart Efinal v = i → v ≠ u →
          graphAdj (offDiagonalRelation Consistent) u v) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  have hδ4_pos : 0 < δ / 4 :=
    delta_div_four_pos_of_largeClique_threshold
      (Direction := Direction) (Slice := Slice) (d := d) hthreshold
  have hraw :
      ∀ u v : Direction × Slice, u ∈ i → v ∈ i → u ≠ v → Consistent u v :=
    rawConsistency_of_offDiagonal_component_clique
      (Efinal := Efinal) (i := i) (θ := δ / 4)
      (Consistent := Consistent) hδ4_pos hi hsymmConsistent hclique
  exact exists_largeCliquePolynomialCandidate_for_component_lemma73QuotientTargetData
    (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
    dir hdir_codim hdir_inj hthreshold hi rep targetPoly
    (fun F => (models F).toLemma73QuotientCandidateData hraw)

/--
Degree-retaining chosen-chart form of
`exists_largeCliquePolynomialCandidate_for_component_from_lemma73QuotientModels`.

Identical hypotheses, but the conclusion also records `Q.totalDegree ≤ 2*d`,
the form used by the represented-hyperplane candidate theorem
`exists_representedHyperplane_largeCliqueCandidate_of_largePart_with_degree`.
The candidate is built through `Lemma73QuotientCandidateData.exists_candidate`.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_from_lemma73QuotientModels_with_degree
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
    (rep : Direction → Slice → V)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (models :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.CliqueLemma73QuotientModel
          (K := K) (V := V) (Rest := Rest) F rep targetPoly Consistent)
    (hclique :
      ∀ u v : Direction × Slice, graphComponentPart Efinal u = i →
        graphComponentPart Efinal v = i → v ≠ u →
          graphAdj (offDiagonalRelation Consistent) u v) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  have hδ4_pos : 0 < δ / 4 :=
    delta_div_four_pos_of_largeClique_threshold
      (Direction := Direction) (Slice := Slice) (d := d) hthreshold
  have hraw :
      ∀ u v : Direction × Slice, u ∈ i → v ∈ i → u ≠ v → Consistent u v :=
    rawConsistency_of_offDiagonal_component_clique
      (Efinal := Efinal) (i := i) (θ := δ / 4)
      (Consistent := Consistent) hδ4_pos hi hsymmConsistent hclique
  exact exists_largeCliqueCandidate_of_component_lemma73QuotientTargetData
    (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
    dir hdir_codim hdir_inj hthreshold hi rep targetPoly
    (fun F => (models F).toLemma73QuotientCandidateData hraw)

end ComponentLargeClique

end

end
end PCP.MRLowDegree
