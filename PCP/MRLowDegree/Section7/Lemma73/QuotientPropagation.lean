import PCP.MRLowDegree.Section7.Propagation.QuotientTargetCandidate
import PCP.MRLowDegree.Section7.Propagation.InnerFinal

/-!
# Lemma 7.3 candidates from quotient-chart propagation data

The polynomial of Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, is written in two distinguished coordinates: the first selected rich family
fixes the outer coordinate of `LargeCliqueCoord (LargeCliqueCoord Rest)` and the second fixes
the inner coordinate. This file packages the data needed to propagate agreement from the selected
cuts to a target polynomial in these coordinates (`Lemma73QuotientPropagationData`,
`Lemma73QuotientCandidateData`), and derives a single candidate polynomial that agrees with every
target polynomial at every point, for a clique and for a large graph component.

The conclusion `largeCliquePolynomialExplains` is agreement on the whole ambient space, so the
candidate data can exist only when all target polynomials of the clique define the same function.
`Lemma73Carrier.largeClique_to_polynomial` proves Lemma 7.3 with agreement on carriers instead.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace SelectedRichTransverseFamilies

/--
Data propagating agreement from the selected cuts to `target`, in the Lemma 7.3 large-clique
coordinates: representatives of distinct slices of each selected family differ modulo the
family's direction, and (`chosen_target_cuts`) for some transverse quotient chart, `Q` and
`target` agree on every first-family cut (outer coordinate fixed) or on every second-family cut
(inner coordinate fixed).
-/
structure Lemma73QuotientPropagationData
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
          ∀ (rest : Rest → K) (outer : K),
            MvPolynomial.eval
                (largeCliquePoint
                  (largeCliquePoint rest
                    (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) Q =
              MvPolynomial.eval
                (largeCliquePoint
                  (largeCliquePoint rest
                    (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) target)

namespace Lemma73QuotientPropagationData

/--
If `Q` has total degree `≤ 2d` and `target` has total degree `≤ d`, propagation data makes them
agree at every point.
-/
theorem eval_eq_on_all_points
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {rep : Direction → Slice → V} {S : Submodule K V} {q : V}
    {Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    (D : Lemma73QuotientPropagationData
      (K := K) (V := V) (Rest := Rest) F rep S q Q target)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d) :
    ∀ point : LargeCliqueCoord (LargeCliqueCoord Rest) → K,
      MvPolynomial.eval point Q = MvPolynomial.eval point target := by
  intro point
  rcases D.chosen_target_cuts with hfirst | hsecond
  · let base : LargeCliqueCoord Rest → K := fun c => point (Sum.inl c)
    let outer : K := point (Sum.inr ())
    have hpoint : largeCliquePoint base outer = point := by
      funext c
      cases c with
      | inl c =>
          simp [largeCliquePoint, base]
      | inr u =>
          simp [largeCliquePoint, outer]
    rw [← hpoint]
    rcases hfirst with ⟨C, hsup, heq⟩
    exact F.first_eval_eq_on_all_parallel_slices_of_eq_on_selected_family
      (C := C) (hsup := hsup) rep q Q target
      D.first_distinct hQdeg htarget_deg heq base outer
  · rcases hsecond with ⟨C, hsup, heq⟩
    exact eval_eq_on_all_points_of_eq_on_inner_parallel_slices
      (nodes := F.secondSlices)
      (coord := C.selectedFamilyCoordinate hsup (rep F.second) q)
      (Q := Q) (target := target)
      (F.second_selectedFamilyCoordinate_injOn C rep q D.second_distinct)
      F.secondSlices_card hQdeg htarget_deg heq point

end Lemma73QuotientPropagationData

/--
Selected-family data for MR Lemma 7.3 in the two large-clique coordinates: injective
coordinates and slice polynomials of degree `≤ d` on both selected families, target polynomials
of degree `≤ d` on `U`, consistency of the two families on their intersections, and
(`target_chosen_propagation`) for every polynomial `Q` of degree `≤ 2d` that interpolates both
families, propagation data from `Q` to every target `targetPoly v`, `v ∈ U`.
-/
structure Lemma73QuotientCandidateData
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
            Lemma73QuotientPropagationData
              (K := K) (V := V) (Rest := Rest) F rep (dir v.1) (rep v.1 v.2)
              Q (targetPoly v)

namespace Lemma73QuotientCandidateData

/--
MR Lemma 7.3 from candidate data: there is a polynomial `Q` of total degree `≤ 2d` that agrees
with `targetPoly v` at every point, for every `v ∈ U`. `Q` is the selected-family interpolant
(`exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies`).
-/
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
    (D : Lemma73QuotientCandidateData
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

end Lemma73QuotientCandidateData

end SelectedRichTransverseFamilies

namespace ComponentLargeClique

/--
Component-level form. Let `i` be a large part at scale `δ/4` of the component partition, with
`2d/|Slice| + 1/|Direction| < δ/4`. If every selection `F` of rich transverse families inside `i`
carries `Lemma73QuotientCandidateData`, then some polynomial of total degree `≤ 2d` agrees at every
point with `targetPoly v` for every vertex `v` of the component.
-/
theorem exists_largeCliqueCandidate_of_component_lemma73QuotientTargetData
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
        SelectedRichTransverseFamilies.Lemma73QuotientCandidateData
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
`exists_largeCliqueCandidate_of_component_lemma73QuotientTargetData` without the degree bound, in
the form of the `hcliqueCandidate` hypothesis of
`PCP.MRLowDegree.Section7.ListDecoding.LargePartChoice`.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_lemma73QuotientTargetData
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
        SelectedRichTransverseFamilies.Lemma73QuotientCandidateData
          (K := K) (V := V) (Rest := Rest) F rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases exists_largeCliqueCandidate_of_component_lemma73QuotientTargetData
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      dir hdir_codim hdir_inj hthreshold hi rep targetPoly hdata with
    ⟨Q, _hQdeg, hQ⟩
  exact ⟨Q, hQ⟩

end ComponentLargeClique

end

end
end PCP.MRLowDegree
