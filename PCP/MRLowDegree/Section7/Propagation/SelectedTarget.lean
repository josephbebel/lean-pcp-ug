import PCP.MRLowDegree.Section7.Propagation.SelectedFamily

/-!
# Target propagation from the selected rich families

The selected-family propagation theorems of `PCP.MRLowDegree.Section7.Propagation.SelectedFamily`
prove the final interpolation step once a transverse selected family and a quotient chart are
fixed. This file adds the target-hyperplane statement used in Lemma 7.3 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*: for an arbitrary codimension-one
target direction, one of the two selected rich families is transverse to the target; a quotient
chart is built for it, and equality propagates from the selected cuts to every parallel slice of
the target.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K V Direction Slice Base : Type*}
variable [Field K] [AddCommGroup V] [Module K V]
variable {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}

namespace SelectedRichTransverseFamilies

/--
MR selected-target propagation, choice of family.

For a codimension-one target direction `S`, one of the two selected directions is transverse to
`S` (`transverse_to_target`). The conclusion is a disjunction: for the first or for the second
family there is a quotient chart `C` such that agreement of `Q` and `target` on the selected cuts
in `C` implies agreement on every parallel slice.

The usual phrasing assumes `S ≠ H₀, H₁`; here `S` is an arbitrary codimension-one direction, and
if `S` equals one selected direction the other one is used.
-/
theorem exists_selected_family_propagation_at_codim_target
    [FiniteDimensional K V]
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Base] [Fintype K] [DecidableEq K]
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
    {S : Submodule K V} (hS : Module.finrank K (V ⧸ S) = 1)
    (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord Base) K)
    (hfirst_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first)
    (hsecond_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d) :
    (∃ (C : TransverseQuotientChart (K := K) (dir F.first) S)
        (hsup : dir F.first ⊔ S = ⊤),
        (∀ (s : Slice), s ∈ F.firstSlices →
          ∀ base : Base → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target) →
          ∀ (base : Base → K) (t : K),
            MvPolynomial.eval (largeCliquePoint base t) Q =
              MvPolynomial.eval (largeCliquePoint base t) target) ∨
      (∃ (C : TransverseQuotientChart (K := K) (dir F.second) S)
        (hsup : dir F.second ⊔ S = ⊤),
        (∀ (s : Slice), s ∈ F.secondSlices →
          ∀ base : Base → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target) →
          ∀ (base : Base → K) (t : K),
            MvPolynomial.eval (largeCliquePoint base t) Q =
              MvPolynomial.eval (largeCliquePoint base t) target) := by
  rcases F.transverse_to_target S hS with hfirst | hsecond
  · rcases hfirst with ⟨hnot_le, _hquot⟩
    have hne : dir F.first ≠ S := by
      intro heq
      have hle : dir F.first ≤ S := by
        rw [heq]
      exact hnot_le hle
    have hsup : dir F.first ⊔ S = ⊤ :=
      codim_one_sup_eq_top_of_ne (dir F.first) S (hdir_codim F.first) hS hne
    rcases TransverseQuotientChart.exists_transverseQuotientChart_of_codim_one_ne
        (dir F.first) S (hdir_codim F.first) hS hne with ⟨C⟩
    exact Or.inl ⟨C, hsup, fun heq_on_selected_cuts =>
      F.first_eval_eq_on_all_parallel_slices_of_eq_on_selected_family
        (C := C) (hsup := hsup) rep q Q target
        hfirst_distinct hQdeg htarget_deg heq_on_selected_cuts⟩
  · rcases hsecond with ⟨hnot_le, _hquot⟩
    have hne : dir F.second ≠ S := by
      intro heq
      have hle : dir F.second ≤ S := by
        rw [heq]
      exact hnot_le hle
    have hsup : dir F.second ⊔ S = ⊤ :=
      codim_one_sup_eq_top_of_ne (dir F.second) S (hdir_codim F.second) hS hne
    rcases TransverseQuotientChart.exists_transverseQuotientChart_of_codim_one_ne
        (dir F.second) S (hdir_codim F.second) hS hne with ⟨C⟩
    exact Or.inr ⟨C, hsup, fun heq_on_selected_cuts =>
      F.second_eval_eq_on_all_parallel_slices_of_eq_on_selected_family
        (C := C) (hsup := hsup) rep q Q target
        hsecond_distinct hQdeg htarget_deg heq_on_selected_cuts⟩

/--
MR selected-target propagation, direct agreement form.

If the selected cut equality holds for both selected rich families in every quotient chart
induced by a codimension-one target direction, then equality propagates to every scalar slice of
that target direction.
-/
theorem eval_eq_on_all_parallel_slices_of_eq_on_selected_families_at_codim_target
    [FiniteDimensional K V]
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Base] [Fintype K] [DecidableEq K]
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
    {S : Submodule K V} (hS : Module.finrank K (V ⧸ S) = 1)
    (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord Base) K)
    (hfirst_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first)
    (hsecond_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (hfirst_eq_on_selected_cuts :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.first) S)
        (hsup : dir F.first ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.firstSlices →
          ∀ base : Base → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target)
    (hsecond_eq_on_selected_cuts :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.second) S)
        (hsup : dir F.second ⊔ S = ⊤),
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
  rcases F.exists_selected_family_propagation_at_codim_target
      hdir_codim hS rep q Q target
      hfirst_distinct hsecond_distinct hQdeg htarget_deg with
    ⟨C, hsup, hpropagate⟩ | ⟨C, hsup, hpropagate⟩
  · exact hpropagate (hfirst_eq_on_selected_cuts C hsup)
  · exact hpropagate (hsecond_eq_on_selected_cuts C hsup)

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
