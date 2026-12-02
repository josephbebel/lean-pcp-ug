import PCP.MRLowDegree.Section7.Propagation.SelectedTarget
import PCP.MRLowDegree.Section7.Selection.ComponentCandidate

/-!
# Component-level target propagation for large cliques

In the proof of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, agreement of the candidate `Q` with a target polynomial on the selected cuts
propagates to every scalar slice of a fixed codimension-one target
(`eval_eq_on_all_parallel_slices_of_eq_on_selected_families_at_codim_target`). This file
restates that result as `largeCliquePolynomialExplains` (agreement at every point), and then for a
large component, using the selection of rich transverse families inside it.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace SelectedRichTransverseFamilies

/--
Geometric data needed to propagate equality from the two selected transverse
families to a fixed codimension-one target polynomial.

The cut-equality fields quantify over all quotient charts induced by the
target direction.  These are exactly the hypotheses of
`eval_eq_on_all_parallel_slices_of_eq_on_selected_families_at_codim_target`.
-/
structure TargetPropagationData
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (S : Submodule K V) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) where
  first_distinct :
    ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
      rep F.first s - rep F.first t ∉ dir F.first
  second_distinct :
    ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
      rep F.second s - rep F.second t ∉ dir F.second
  first_eq_on_selected_cuts :
    ∀ (C : TransverseQuotientChart (K := K) (dir F.first) S)
      (hsup : dir F.first ⊔ S = ⊤),
      ∀ (s : Slice), s ∈ F.firstSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target
  second_eq_on_selected_cuts :
    ∀ (C : TransverseQuotientChart (K := K) (dir F.second) S)
      (hsup : dir F.second ⊔ S = ⊤),
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target

namespace TargetPropagationData

/--
Selected-target propagation in pointwise form: if `Q` has degree `≤ 2d`, the target has degree
`≤ d`, all directions and `S` have codimension one, and `D` provides agreement on the selected
cuts, then `Q` and the target agree at every point.
-/
theorem largeCliquePolynomialExplains
    [FiniteDimensional K V]
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {S : Submodule K V} {rep : Direction → Slice → V} {q : V}
    {Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    (D : TargetPropagationData
      (K := K) (V := V) (Rest := Rest) F S rep q Q target)
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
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
  exact F.eval_eq_on_all_parallel_slices_of_eq_on_selected_families_at_codim_target
    hdir_codim hS rep q Q target
    D.first_distinct D.second_distinct hQdeg htarget_deg
    D.first_eq_on_selected_cuts D.second_eq_on_selected_cuts base outer

end TargetPropagationData

end SelectedRichTransverseFamilies

namespace ComponentLargeClique

/--
Large-component target propagation in `largeCliquePolynomialExplains` form.

A large final component (mass `≥ δ/4`, with `2d/|Slice| + 1/|Direction| < δ/4`) contains
selected rich transverse families. If every such selection carries the selected-cut
propagation data for `Q` and `targetPoly v`, then `Q` agrees with `targetPoly v` at every point.
-/
theorem largeCliquePolynomialExplains_of_component_targetPropagationData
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
    {S : Submodule K V} (hS : Module.finrank K (V ⧸ S) = 1)
    (rep : Direction → Slice → V) (q : V)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (v : Direction × Slice)
    (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : (targetPoly v).totalDegree ≤ d)
    (hdata :
      ∀ F : SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d),
        SelectedRichTransverseFamilies.TargetPropagationData
          (K := K) (V := V) (Rest := Rest) F S rep q Q (targetPoly v)) :
    largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  rcases exists_selectedRichTransverseFamilies_of_component_delta_largePart
      (K := K) (V := V) (Direction := Direction) (Slice := Slice)
      dir hdir_codim hdir_inj hthreshold hi with
    ⟨F⟩
  exact (hdata F).largeCliquePolynomialExplains
    (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
    hdir_codim hS hQdeg htarget_deg

end ComponentLargeClique

end

end
end PCP.MRLowDegree
