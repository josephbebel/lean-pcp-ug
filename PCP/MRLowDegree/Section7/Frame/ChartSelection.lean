import PCP.MRLowDegree.Section7.Frame.AffineChart
import PCP.MRLowDegree.Section7.Propagation.Final

/-!
# Selected affine cosets as chart coordinates

The last propagation step in the proof of Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*, needs an injective list of slice coordinates.
`PCP.MRLowDegree.Section7.Frame.AffineChart` proves that a single selected parallel coset
cuts a transverse target hyperplane in one coordinate fiber.  This file proves the version
for a finite selected family (pairwise distinct parallel cosets induce pairwise distinct
chart coordinates, `selectedFamilyCoordinate_injOn`) and deduces the propagation statement
`eval_eq_on_all_parallel_slices_of_eq_on_selected_affine_cosets`.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W S : Submodule K V}

namespace TransverseQuotientChart

variable (C : TransverseQuotientChart (K := K) W S)

/--
The coordinate function of a family of affine `W`-cosets `rep i + W`: the chart coordinate of
the intersection of `rep i + W` with the target hyperplane `q + S`.
-/
def selectedFamilyCoordinate (hsup : W ⊔ S = ⊤) (rep : ι → V) (q : V) :
    ι → K :=
  fun i => C.selectedCosetCoordinate hsup (rep i) q

/--
If the selected representatives are pairwise distinct modulo `W`, then their
chart coordinates are injective on the selected finite set.

This is the `hcoord` hypothesis of
`eval_eq_on_all_parallel_slices_of_eq_on_two_mul_degree_succ_slices`.
-/
theorem selectedFamilyCoordinate_injOn
    {hsup : W ⊔ S = ⊤} {nodes : Finset ι} {rep : ι → V} {q : V}
    (hdistinct :
      ∀ ⦃i j : ι⦄, i ∈ nodes → j ∈ nodes → i ≠ j →
        rep i - rep j ∉ W) :
    Set.InjOn (C.selectedFamilyCoordinate hsup rep q) nodes := by
  intro i hi j hj heq
  by_contra hne
  have hnot : rep i - rep j ∉ W := hdistinct hi hj hne
  exact (C.selectedCosetCoordinate_ne_of_sub_not_mem_left
    (hsup := hsup) (p₁ := rep i) (p₂ := rep j) (q := q) hnot) heq

/--
Membership in a selected affine coset implies that the target-hyperplane
point has the corresponding selected-family coordinate.
-/
theorem coordinate_eq_selectedFamilyCoordinate_of_mem
    {hsup : W ⊔ S = ⊤} {rep : ι → V} {q : V} {i : ι} {x : S}
    (hx : q + (x : V) - rep i ∈ W) :
    C.coordinate x = C.selectedFamilyCoordinate hsup rep q i := by
  exact C.coordinate_eq_selectedCosetCoordinate_of_mem_left_coset hx

/--
Conversely, once one point of the target hyperplane lies in a selected coset,
every target point with the same selected-family coordinate lies in that
coset.
-/
theorem mem_selected_coset_of_coordinate_eq_selectedFamilyCoordinate
    {hsup : W ⊔ S = ⊤} {rep : ι → V} {q : V} {i : ι} {x y : S}
    (hx : q + (x : V) - rep i ∈ W)
    (hycoord : C.coordinate y = C.selectedFamilyCoordinate hsup rep q i) :
    q + (y : V) - rep i ∈ W := by
  have hxcoord : C.coordinate x = C.selectedFamilyCoordinate hsup rep q i :=
    C.coordinate_eq_selectedFamilyCoordinate_of_mem hx
  exact C.mem_left_coset_of_coordinate_eq_of_mem_left_coset
    (by rw [hycoord, hxcoord]) hx

/--
For a selected node, the canonical point chosen in the target/coset
intersection has the corresponding selected-family coordinate.
-/
theorem coordinate_chosen_intersection_eq_selectedFamilyCoordinate
    {hsup : W ⊔ S = ⊤} {rep : ι → V} {q : V} (i : ι) :
    C.coordinate
        (Classical.choose
          (exists_point_in_target_and_left_coset_of_sup_eq_top
            W S hsup (rep i) q)) =
      C.selectedFamilyCoordinate hsup rep q i := by
  exact C.coordinate_eq_selectedFamilyCoordinate_of_mem
    (Classical.choose_spec
      (exists_point_in_target_and_left_coset_of_sup_eq_top
        W S hsup (rep i) q))

/--
Propagation in selected-coset coordinates (proof of Lemma 7.3).

Let `rep i` (`i ∈ nodes`, `2d + 1` nodes) represent parallel affine `W`-cosets that are
pairwise distinct modulo `W`, let `Q` have total degree `≤ 2d` and `target` total degree
`≤ d`.  If `Q` and `target` agree on every slice at the selected-family coordinates, then they
agree at every point `largeCliquePoint base t`.  The distinct cosets give distinct
coordinates (`selectedFamilyCoordinate_injOn`), so this is
`eval_eq_on_all_parallel_slices_of_eq_on_two_mul_degree_succ_slices`.
-/
theorem eval_eq_on_all_parallel_slices_of_eq_on_selected_affine_cosets
    {Base : Type*} [DecidableEq Base] [DecidableEq ι] [Fintype K] [DecidableEq K]
    {hsup : W ⊔ S = ⊤} (nodes : Finset ι) (rep : ι → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord Base) K) {d : ℕ}
    (hcard : nodes.card = 2 * d + 1)
    (hdistinct :
      ∀ ⦃i j : ι⦄, i ∈ nodes → j ∈ nodes → i ≠ j →
        rep i - rep j ∉ W)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (heq_on_selected_cuts :
      ∀ (i : ι), i ∈ nodes →
        ∀ base : Base → K,
          MvPolynomial.eval
              (largeCliquePoint base (C.selectedFamilyCoordinate hsup rep q i)) Q =
            MvPolynomial.eval
              (largeCliquePoint base (C.selectedFamilyCoordinate hsup rep q i)) target) :
    ∀ (base : Base → K) (t : K),
      MvPolynomial.eval (largeCliquePoint base t) Q =
        MvPolynomial.eval (largeCliquePoint base t) target := by
  exact eval_eq_on_all_parallel_slices_of_eq_on_two_mul_degree_succ_slices
    (nodes := nodes) (coord := C.selectedFamilyCoordinate hsup rep q)
    (Q := Q) (target := target)
    (C.selectedFamilyCoordinate_injOn hdistinct) hcard hQdeg htarget_deg
    heq_on_selected_cuts

end TransverseQuotientChart

end

end
end PCP.MRLowDegree
