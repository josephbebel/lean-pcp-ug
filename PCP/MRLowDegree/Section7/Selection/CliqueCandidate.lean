import PCP.MRLowDegree.Section7.Selection.ComponentCandidate
import PCP.MRLowDegree.Section8.GoingUp.ConsistencyGraph

/-!
# Candidate polynomial for a component that is a clique

Part of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear
size*, which follows the large-clique argument of Raz–Safra. The selected-family theorem of
`PCP.MRLowDegree.Section7.Selection.ComponentCandidate` needs consistency between all distinct
vertices of a component, while the graph partition supplies the component as a clique in the
loopless off-diagonal consistency graph. This file shows that the second gives the first, for a
component label of positive mass, and concludes that such a component has one polynomial
explaining all its vertices.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace ComponentLargeClique

section ComponentMembership

variable {X : Type*} [Fintype X]
variable {Efinal : X → X → Prop} {i : Finset X}

/--
If a component label `i` has positive mass, then every member `v` of the finset `i` has
component label `graphComponentPart Efinal v = i`.

Selected rich families give vertices as members of the finset `i`, while the clique hypothesis
of the graph partition is stated using `graphComponentPart Efinal v = i`.
-/
theorem graphComponentPart_eq_of_mem_of_partMass_pos
    (hpos : 0 < partMass (graphComponentPart Efinal) i)
    {v : X} (hv : v ∈ i) :
    graphComponentPart Efinal v = i := by
  rcases exists_vertex_of_graphComponentPart_partMass_pos
      (E := Efinal) (i := i) hpos with
    ⟨u, hu⟩
  have hv_component : v ∈ graphComponentFinset Efinal u := by
    change v ∈ graphComponentPart Efinal u
    rw [hu]
    exact hv
  have huv : graphReach Efinal u v :=
    (mem_graphComponentFinset_iff (E := Efinal) (v := u) (w := v)).1 hv_component
  have hcomp : graphComponentPart Efinal u = graphComponentPart Efinal v :=
    graphComponentFinset_eq_of_reachable (E := Efinal) huv
  exact hcomp.symm.trans hu

/--
Large component labels at a positive threshold are positive-mass labels, so
membership in the label determines the component label.
-/
theorem graphComponentPart_eq_of_mem_largePartFinset
    {θ : ℝ} (hθ_pos : 0 < θ)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) θ)
    {v : X} (hv : v ∈ i) :
    graphComponentPart Efinal v = i := by
  have hmass : θ ≤ partMass (graphComponentPart Efinal) i :=
    (Finset.mem_filter.mp hi).2
  exact graphComponentPart_eq_of_mem_of_partMass_pos
    (Efinal := Efinal) (i := i) (hθ_pos.trans_le hmass) hv

end ComponentMembership

section OffDiagonalClique

variable {X : Type*} [Fintype X]
variable {Efinal : X → X → Prop} {i : Finset X} {θ : ℝ}
variable {Consistent : X → X → Prop}

/--
A clique in the off-diagonal consistency graph gives raw consistency for every
ordered pair of distinct members of the selected component label.

The graph edge is undirected (`graphAdj`), so a symmetry hypothesis for the raw
consistency relation orients the conclusion.
-/
theorem rawConsistency_of_offDiagonal_component_clique
    (hθ_pos : 0 < θ)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) θ)
    (hsymm : ∀ u v : X, Consistent u v → Consistent v u)
    (hclique :
      ∀ u v : X, graphComponentPart Efinal u = i →
        graphComponentPart Efinal v = i → v ≠ u →
          graphAdj (offDiagonalRelation Consistent) u v) :
    ∀ u v : X, u ∈ i → v ∈ i → u ≠ v → Consistent u v := by
  intro u v hu hv hne
  have hu_part : graphComponentPart Efinal u = i :=
    graphComponentPart_eq_of_mem_largePartFinset
      (Efinal := Efinal) (i := i) hθ_pos hi hu
  have hv_part : graphComponentPart Efinal v = i :=
    graphComponentPart_eq_of_mem_largePartFinset
      (Efinal := Efinal) (i := i) hθ_pos hi hv
  rcases hclique u v hu_part hv_part hne.symm with huv | hvu
  · exact huv.2
  · exact hsymm v u hvu.2

end OffDiagonalClique

/-- The MR density threshold `2d / |Slice| + 1 / |Direction| < δ / 4` implies `0 < δ / 4`. -/
theorem delta_div_four_pos_of_largeClique_threshold
    [Fintype Direction] [Nonempty Direction]
    [Fintype Slice] [Nonempty Slice]
    {d : ℕ} {δ : ℝ}
    (hthreshold :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δ / 4) :
    0 < δ / 4 := by
  have hleft_pos :
      0 <
        ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) := by
    positivity
  exact hleft_pos.trans hthreshold

/--
Candidate polynomial for a component that is a clique.

Let the component label `i` have mass at least `δ / 4`, with
`2d / |Slice| + 1 / |Direction| < δ / 4`, let `Consistent` be symmetric, and let the component
be a clique of the off-diagonal consistency graph. If consistency of all distinct pairs in `i`
yields a `CoordinateAgreementSource` (`hdata`, the geometric input), then one polynomial `Q`
agrees with `targetPoly v` at every point, for every vertex `v` of the component.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_from_offDiagonalClique
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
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
    (hdata :
      (∀ u v : Direction × Slice, u ∈ i → v ∈ i → u ≠ v → Consistent u v) →
        Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
          (K := K) (V := V) (Rest := Rest) dir i d targetPoly))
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
  exact exists_largeCliquePolynomialCandidate_for_component
    (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
    dir targetPoly (hdata hraw)

end ComponentLargeClique

end

end
end PCP.MRLowDegree
