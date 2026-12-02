import PCP.MRLowDegree.Section7.Frame.ChartSelection
import PCP.MRLowDegree.Section7.Selection.RichFamilies

/-!
# Propagation from the selected rich families

`TransverseQuotientChart.eval_eq_on_all_parallel_slices_of_eq_on_selected_affine_cosets`
(`PCP.MRLowDegree.Section7.Frame.ChartSelection`) proves the final propagation theorem
for an arbitrary selected list of parallel affine cosets. This file applies it to the
selected rich families obtained by the large-clique averaging step of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*.
-/

namespace PCP.MRLowDegree
section


noncomputable section

variable {K V Direction Slice Base : Type*}
variable [Field K] [AddCommGroup V] [Module K V]
variable {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}

namespace SelectedRichTransverseFamilies

/--
The first rich selected family gives injective chart coordinates on any target
hyperplane transverse to its direction, provided the slice representatives are
pairwise distinct modulo that direction.
-/
theorem first_selectedFamilyCoordinate_injOn
    [DecidableEq Direction] [DecidableEq Slice]
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.first) S)
    {hsup : dir F.first ⊔ S = ⊤} (rep : Direction → Slice → V) (q : V)
    (hdistinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first) :
    Set.InjOn (C.selectedFamilyCoordinate hsup (rep F.first) q) F.firstSlices := by
  exact C.selectedFamilyCoordinate_injOn hdistinct

/--
The second rich selected family gives injective chart coordinates on any target
hyperplane transverse to its direction, provided the slice representatives are
pairwise distinct modulo that direction.
-/
theorem second_selectedFamilyCoordinate_injOn
    [DecidableEq Direction] [DecidableEq Slice]
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.second) S)
    {hsup : dir F.second ⊔ S = ⊤} (rep : Direction → Slice → V) (q : V)
    (hdistinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second) :
    Set.InjOn (C.selectedFamilyCoordinate hsup (rep F.second) q) F.secondSlices := by
  exact C.selectedFamilyCoordinate_injOn hdistinct

/--
Final propagation from the first selected rich family: if `Q` has degree `≤ 2d`, `target` has
degree `≤ d`, the representatives are distinct modulo the first direction, and `Q` and `target`
agree on the `2d + 1` selected cuts in the quotient chart `C`, then they agree on every
parallel slice.

This is applied to an arbitrary target hyperplane transverse to the first selected direction.
-/
theorem first_eval_eq_on_all_parallel_slices_of_eq_on_selected_family
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Base] [Fintype K] [DecidableEq K]
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.first) S)
    {hsup : dir F.first ⊔ S = ⊤} (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord Base) K)
    (hdistinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (heq_on_selected_cuts :
      ∀ (s : Slice), s ∈ F.firstSlices →
        ∀ base : Base → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target) :
    ∀ (base : Base → K) (t : K),
      MvPolynomial.eval (largeCliquePoint base t) Q =
        MvPolynomial.eval (largeCliquePoint base t) target := by
  exact C.eval_eq_on_all_parallel_slices_of_eq_on_selected_affine_cosets
    (nodes := F.firstSlices) (rep := rep F.first) (q := q)
    (Q := Q) (target := target) F.firstSlices_card hdistinct
    hQdeg htarget_deg heq_on_selected_cuts

/--
Final propagation from the second selected rich family; the analogue of
`first_eval_eq_on_all_parallel_slices_of_eq_on_selected_family`.
-/
theorem second_eval_eq_on_all_parallel_slices_of_eq_on_selected_family
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Base] [Fintype K] [DecidableEq K]
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.second) S)
    {hsup : dir F.second ⊔ S = ⊤} (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord Base) K)
    (hdistinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (heq_on_selected_cuts :
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ base : Base → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target) :
    ∀ (base : Base → K) (t : K),
      MvPolynomial.eval (largeCliquePoint base t) Q =
        MvPolynomial.eval (largeCliquePoint base t) target := by
  exact C.eval_eq_on_all_parallel_slices_of_eq_on_selected_affine_cosets
    (nodes := F.secondSlices) (rep := rep F.second) (q := q)
    (Q := Q) (target := target) F.secondSlices_card hdistinct
    hQdeg htarget_deg heq_on_selected_cuts

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
