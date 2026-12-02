import PCP.MRLowDegree.Section7.Selection.FromComponents
import PCP.MRLowDegree.Section7.Interpolation.SelectedCandidate

/-!
# Candidate polynomial for a large component

Part of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear
size*. Given selected rich transverse families of a component of the consistency graph together
with coordinate and cut-agreement data for them (`CoordinateAgreementData`), the selected-family
interpolation theorem returns one polynomial of total degree at most `2d` explaining every
vertex of the component.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace ComponentLargeClique

/-- A vertex belongs to its own connected-component label. -/
theorem mem_graphComponentPart_self
    [Fintype X] {Efinal : X → X → Prop} (v : X) :
    v ∈ graphComponentPart Efinal v := by
  unfold graphComponentPart
  exact (mem_graphComponentFinset_iff (E := Efinal) (v := v) (w := v)).2
    (graphReach_refl Efinal v)

/-- If a vertex has component label `i`, then it is a member of the finset `i`. -/
theorem mem_of_graphComponentPart_eq
    [Fintype X] {Efinal : X → X → Prop} {i : Finset X} {v : X}
    (hv : graphComponentPart Efinal v = i) :
    v ∈ i := by
  simpa [hv] using mem_graphComponentPart_self (Efinal := Efinal) v

end ComponentLargeClique

namespace SelectedRichTransverseFamilies

/--
Coordinate and cut-agreement data for selected rich families `F`, from which the
interpolation theorem builds a candidate polynomial.

The fields are: injective coordinates `firstCoord`, `secondCoord` on the selected slices;
slice polynomials and target polynomials of total degree at most `d`; agreement of the first and
second slice polynomials on every intersection of selected slices; and, for each target vertex
`v ∈ U`, agreement of `targetPoly v` either with every first slice polynomial or with every
second slice polynomial on the corresponding cut.
-/
structure CoordinateAgreementData
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) where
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
  selected_intersection :
    ∀ (i : Slice), i ∈ F.firstSlices →
      ∀ (j : Slice), j ∈ F.secondSlices →
        ∀ rest : Rest → K,
          MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
              (firstSlicePoly i) =
            MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
              (secondSlicePoly j)
  target_cuts :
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
              (targetPoly v))

/--
A selected rich transverse family `Fsel` of `U` together with coordinate-agreement data for it.

The paper chooses the selected families and the coordinate-agreement data together from the
large clique, so this structure holds one such family, not a model for every selected family.
-/
structure CoordinateAgreementSource
    (dir : Direction → Submodule K V) (U : Finset (Direction × Slice)) (d : ℕ)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) where
  Fsel : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)
  data : CoordinateAgreementData (K := K) (V := V) (Rest := Rest) Fsel targetPoly

namespace CoordinateAgreementData

/--
Coordinate-agreement data give a polynomial `Q` of total degree at most `2d` that agrees with
`targetPoly v` at every point, for every `v ∈ U`.
-/
theorem exists_candidate
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    (D : CoordinateAgreementData (K := K) (V := V) (Rest := Rest) F targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  exact F.exists_largeCliqueCandidate_of_selectedFamilies_coordinateAgreement
    D.firstCoord D.secondCoord D.firstSlicePoly D.secondSlicePoly targetPoly
    D.first_coord_inj D.second_coord_inj D.first_degree D.second_degree
    D.target_degree D.selected_intersection D.target_cuts

end CoordinateAgreementData

end SelectedRichTransverseFamilies

namespace ComponentLargeClique

/--
Lemma 7.3 candidate for one component.

Given one selected rich transverse family of the component label `i` with coordinate-agreement
data (`hdata`), there is a polynomial `Q` of total degree at most `2d` that agrees with
`targetPoly v` at every point, for every vertex `v` with component label `i`.
-/
theorem exists_largeCliqueCandidate_of_component_coordinateAgreement
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {d : ℕ}
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hdata :
      Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
        (K := K) (V := V) (Rest := Rest) dir i d targetPoly)) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases hdata with ⟨source⟩
  rcases source.data.exists_candidate with ⟨Q, hQdeg, hQexplains⟩
  refine ⟨Q, hQdeg, ?_⟩
  intro v hv
  exact hQexplains v (mem_of_graphComponentPart_eq (Efinal := Efinal) hv)

/--
The conclusion of `exists_largeCliqueCandidate_of_component_coordinateAgreement` without the
degree bound: one polynomial explaining every vertex of the component.
-/
theorem exists_largeCliquePolynomialCandidate_for_component
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {d : ℕ}
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hdata :
      Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
        (K := K) (V := V) (Rest := Rest) dir i d targetPoly)) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases exists_largeCliqueCandidate_of_component_coordinateAgreement
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      dir targetPoly hdata with
    ⟨Q, _hQdeg, hQ⟩
  exact ⟨Q, hQ⟩

end ComponentLargeClique

end

end
end PCP.MRLowDegree
