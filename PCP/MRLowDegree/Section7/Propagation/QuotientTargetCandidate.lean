import PCP.MRLowDegree.Section7.Propagation.ComponentTarget

/-!
# Large-clique candidates from target-local quotient propagation

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
constructs a polynomial from two selected rich transverse families, then explains each target
hyperplane using the quotient coordinate chart induced by that target. The target coordinate
is local to the target view, not a single global selected coordinate.

In this module the selected-family interpolation uses fixed selected coordinates to build `Q`,
and the target-local geometry is supplied afterwards, for the constructed `Q`, as
`TargetPropagationData` (cut equalities for every quotient chart of the target direction) or as
`ChosenQuotientTargetPropagationData` (one chosen chart on one of the two families). The
conclusions are `largeCliquePolynomialExplains`, agreement with each target polynomial at every
point. Under the hypotheses of these theorems, the data can therefore exist only when all
target polynomials of `U` define the same function. `Lemma73Carrier.largeClique_to_polynomial` proves Lemma 7.3 with agreement on
carriers instead.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace SelectedRichTransverseFamilies

/--
Target-local quotient propagation data with a chosen family and quotient chart.

For a fixed target direction `S` and base representative `q`: representatives of distinct
selected slices differ modulo the family's direction, and (`chosen_target_cuts`) there is a
quotient chart for the first family or for the second family on which the selected cuts
identify the candidate `Q` with `target`. This asks less than `TargetPropagationData`, which
requires the cut equalities for every quotient chart.
-/
structure ChosenQuotientTargetPropagationData
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (rep : Direction → Slice → V)
    (S : Submodule K V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) where
  first_distinct :
    ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
      rep F.first s - rep F.first t ∉ dir F.first
  second_distinct :
    ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
      rep F.second s - rep F.second t ∉ dir F.second
  chosen_target_cuts :
    (∃ (C : TransverseQuotientChart (K := K) (dir F.first) S)
        (hsup : dir F.first ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.firstSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target) ∨
    (∃ (C : TransverseQuotientChart (K := K) (dir F.second) S)
        (hsup : dir F.second ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.secondSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target)

namespace ChosenQuotientTargetPropagationData

/--
If `Q` has degree `≤ 2d` and `target` has degree `≤ d`, chosen quotient propagation data makes
them agree at every point.
-/
theorem eval_eq_on_all_points
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {rep : Direction → Slice → V} {S : Submodule K V} {q : V}
    {Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    (D : ChosenQuotientTargetPropagationData
      (K := K) (V := V) (Rest := Rest) F rep S q Q target)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d) :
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
  rcases D.chosen_target_cuts with hfirst | hsecond
  · rcases hfirst with ⟨C, hsup, heq⟩
    exact F.first_eval_eq_on_all_parallel_slices_of_eq_on_selected_family
      (C := C) (hsup := hsup) rep q Q target
      D.first_distinct hQdeg htarget_deg heq base outer
  · rcases hsecond with ⟨C, hsup, heq⟩
    exact F.second_eval_eq_on_all_parallel_slices_of_eq_on_selected_family
      (C := C) (hsup := hsup) rep q Q target
      D.second_distinct hQdeg htarget_deg heq base outer

end ChosenQuotientTargetPropagationData

/--
Selected-family data for MR Lemma 7.3 with target-local propagation.

The first fields are the selected-family interpolation data that produce the
candidate polynomial `Q`. The last field (`target_local_propagation`) states that every
candidate `Q` of degree `≤ 2d` with the selected-family agreements has `TargetPropagationData`
for each target vertex `v ∈ U`, through the quotient chart of its direction `dir v.1` and base
representative `rep v.1 v.2`.
-/
structure QuotientTargetCandidateData
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (rep : Direction → Slice → V)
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
  target_local_propagation :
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
          ∀ v : Direction × Slice, v ∈ U →
            TargetPropagationData
              (K := K) (V := V) (Rest := Rest) F (dir v.1) rep (rep v.1 v.2)
              Q (targetPoly v)

namespace QuotientTargetCandidateData

/--
MR Lemma 7.3 in target-local quotient-coordinate form for fixed selected rich transverse
families: if all directions have codimension one, there is a polynomial of degree `≤ 2d` that
agrees at every point with `targetPoly v` for every `v ∈ U`.

The proof builds the interpolating polynomial from the selected families, then applies the
target-local propagation for each target vertex.
-/
theorem exists_candidate
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {rep : Direction → Slice → V}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    (D : QuotientTargetCandidateData
      (K := K) (V := V) (Rest := Rest) F rep targetPoly)
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  classical
  rcases F.exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies
      D.firstCoord D.secondCoord D.firstSlicePoly D.secondSlicePoly
      D.first_coord_inj D.second_coord_inj D.first_degree D.second_degree
      D.selected_intersection with
    ⟨Q, hQdeg, hQfirst, hQsecond⟩
  refine ⟨Q, hQdeg, ?_⟩
  intro v hv
  exact
    (D.target_local_propagation Q hQdeg hQfirst hQsecond v hv).largeCliquePolynomialExplains
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      hdir_codim (hdir_codim v.1) hQdeg (D.target_degree v hv)

end QuotientTargetCandidateData

/--
Selected-family data for MR Lemma 7.3 with chosen target-local quotient charts.

The same as `QuotientTargetCandidateData`, except that the last field
(`target_chosen_propagation`) provides `ChosenQuotientTargetPropagationData` instead of
`TargetPropagationData`: for each target, one family and one quotient chart are chosen.
-/
structure ChosenQuotientTargetCandidateData
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (rep : Direction → Slice → V)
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
  target_chosen_propagation :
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
          ∀ v : Direction × Slice, v ∈ U →
            ChosenQuotientTargetPropagationData
              (K := K) (V := V) (Rest := Rest) F rep (dir v.1) (rep v.1 v.2)
              Q (targetPoly v)

namespace ChosenQuotientTargetCandidateData

/-- From chosen-chart candidate data, there is a polynomial of degree `≤ 2d` that agrees at every
point with `targetPoly v` for every `v ∈ U`. -/
theorem exists_candidate
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {rep : Direction → Slice → V}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    (D : ChosenQuotientTargetCandidateData
      (K := K) (V := V) (Rest := Rest) F rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  classical
  rcases F.exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies
      D.firstCoord D.secondCoord D.firstSlicePoly D.secondSlicePoly
      D.first_coord_inj D.second_coord_inj D.first_degree D.second_degree
      D.selected_intersection with
    ⟨Q, hQdeg, hQfirst, hQsecond⟩
  refine ⟨Q, hQdeg, ?_⟩
  intro v hv point
  exact
    (D.target_chosen_propagation Q hQdeg hQfirst hQsecond v hv).eval_eq_on_all_points
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      hQdeg (D.target_degree v hv) point

end ChosenQuotientTargetCandidateData

end SelectedRichTransverseFamilies

namespace ComponentLargeClique

/--
Component-level form of `QuotientTargetCandidateData.exists_candidate`.

Let `i` be a large part at scale `δ/4` with `2d/|Slice| + 1/|Direction| < δ/4`. If every
selection of rich transverse families inside `i` carries `QuotientTargetCandidateData`, then one
polynomial of degree `≤ 2d` agrees at every point with `targetPoly v` for every vertex `v` of the
component.
-/
theorem exists_largeCliqueCandidate_of_component_quotientTargetData
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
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
    (hdata :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.QuotientTargetCandidateData
          (K := K) (V := V) (Rest := Rest) F rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases exists_selectedRichTransverseFamilies_of_component_delta_largePart
      (K := K) (V := V) (Direction := Direction) (Slice := Slice)
      dir hdir_codim hdir_inj hthreshold hi with
    ⟨F⟩
  rcases (hdata F).exists_candidate hdir_codim with ⟨Q, hQdeg, hQexplains⟩
  refine ⟨Q, hQdeg, ?_⟩
  intro v hv
  exact hQexplains v (mem_of_graphComponentPart_eq (Efinal := Efinal) hv)

/--
`exists_largeCliqueCandidate_of_component_quotientTargetData` without the degree bound, in the
form of the `hcliqueCandidate` hypothesis.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_quotientTargetData
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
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
    (hdata :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.QuotientTargetCandidateData
          (K := K) (V := V) (Rest := Rest) F rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases exists_largeCliqueCandidate_of_component_quotientTargetData
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      dir hdir_codim hdir_inj hthreshold hi rep targetPoly hdata with
    ⟨Q, _hQdeg, hQ⟩
  exact ⟨Q, hQ⟩

/--
Component-level form of `ChosenQuotientTargetCandidateData.exists_candidate`: under the same
threshold and large-part hypotheses as
`exists_largeCliqueCandidate_of_component_quotientTargetData`, chosen-chart candidate data for
every selection gives one polynomial of degree `≤ 2d` agreeing at every point with every target
of the component.
-/
theorem exists_largeCliqueCandidate_of_component_chosenQuotientTargetData
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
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
    (hdata :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.ChosenQuotientTargetCandidateData
          (K := K) (V := V) (Rest := Rest) F rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases exists_selectedRichTransverseFamilies_of_component_delta_largePart
      (K := K) (V := V) (Direction := Direction) (Slice := Slice)
      dir hdir_codim hdir_inj hthreshold hi with
    ⟨F⟩
  rcases (hdata F).exists_candidate with ⟨Q, hQdeg, hQexplains⟩
  refine ⟨Q, hQdeg, ?_⟩
  intro v hv
  exact hQexplains v (mem_of_graphComponentPart_eq (Efinal := Efinal) hv)

/--
`exists_largeCliqueCandidate_of_component_chosenQuotientTargetData` without the degree bound, in
the form of the `hcliqueCandidate` hypothesis.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_chosenQuotientTargetData
    [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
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
    (hdata :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.ChosenQuotientTargetCandidateData
          (K := K) (V := V) (Rest := Rest) F rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases exists_largeCliqueCandidate_of_component_chosenQuotientTargetData
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      dir hdir_codim hdir_inj hthreshold hi rep targetPoly hdata with
    ⟨Q, _hQdeg, hQ⟩
  exact ⟨Q, hQ⟩

end ComponentLargeClique

end

end
end PCP.MRLowDegree
