import PCP.MRLowDegree.Section7.Selection.Averaging
import PCP.MRLowDegree.Section7.Propagation.Transversality

/-!
# Selected rich transverse families for large cliques

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
first extracts two rich parallel hyperplane families from a large clique, then uses the fact
that two distinct codimension-one directions are jointly transverse to every other
codimension-one direction.

This file proves that geometric selection step (`SelectedRichTransverseFamilies` and the two
existence theorems, in density and in cardinality form). The polynomial construction and
propagation are in `PCP.MRLowDegree.Section7.Interpolation` and
`PCP.MRLowDegree.Section7.Propagation`.
-/

namespace PCP.MRLowDegree
section


noncomputable section

variable {K V Direction Slice : Type*}
variable [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/--
The finite geometric data extracted at the start of MR Lemma 7.3.

`first` and `second` are the two selected direction parameters, while
`firstSlices` and `secondSlices` are the rich selected offsets in the two
parallel families.  The last field is the transversality statement needed for
the final propagation to an arbitrary clique hyperplane.
-/
structure SelectedRichTransverseFamilies
    (dir : Direction → Submodule K V) (U : Finset (Direction × Slice)) (n : ℕ) where
  first : Direction
  second : Direction
  firstSlices : Finset Slice
  secondSlices : Finset Slice
  directions_distinct : first ≠ second
  firstSlices_mem : ∀ s : Slice, s ∈ firstSlices → (first, s) ∈ U
  firstSlices_card : firstSlices.card = n + 1
  secondSlices_mem : ∀ s : Slice, s ∈ secondSlices → (second, s) ∈ U
  secondSlices_card : secondSlices.card = n + 1
  transverse_to_target :
    ∀ S : Submodule K V, Module.finrank K (V ⧸ S) = 1 →
      (¬ dir first ≤ S ∧
          Module.finrank K (S ⧸ (dir first).comap S.subtype) = 1) ∨
        (¬ dir second ≤ S ∧
          Module.finrank K (S ⧸ (dir second).comap S.subtype) = 1)

/--
MR Lemma 7.3 geometric selection step.

If a clique subset of the direction/offset parameter space has density larger
than `n / |Slice| + 1 / |Direction|`, and direction parameters inject into
codimension-one submodules, then there are two rich selected fibers whose
directions are jointly transverse to every codimension-one target direction.

Taking `n = 2 * d` gives the `2d + 1` selected hyperplanes used by the
large-clique interpolation argument.
-/
theorem exists_selectedRichTransverseFamilies_of_finset_density_gt
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ d : Direction, Module.finrank K (V ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    (U : Finset (Direction × Slice)) {n : ℕ}
    (havg :
      (n : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ)) :
    Nonempty (SelectedRichTransverseFamilies (K := K) (V := V) dir U n) := by
  rcases exists_two_directions_with_selected_fibers_of_finset_density_gt
      (Direction := Direction) (Slice := Slice) U havg with
    ⟨d₁, d₂, T₁, T₂, hd_ne, hT₁_subset, hT₁_card, hT₂_subset, hT₂_card⟩
  refine ⟨{
    first := d₁
    second := d₂
    firstSlices := T₁
    secondSlices := T₂
    directions_distinct := hd_ne
    firstSlices_mem := ?_
    firstSlices_card := hT₁_card
    secondSlices_mem := ?_
    secondSlices_card := hT₂_card
    transverse_to_target := ?_
  }⟩
  · intro s hs
    simpa [eventFinset] using hT₁_subset hs
  · intro s hs
    simpa [eventFinset] using hT₂_subset hs
  intro S hS
  have hdir_ne : dir d₁ ≠ dir d₂ := by
    intro h
    exact hd_ne (hdir_inj h)
  exact codim_one_transverse_to_one_of_two_selected
    (dir d₁) (dir d₂) S (hdir_codim d₁) (hdir_codim d₂) hS hdir_ne

/--
Cardinality form of the MR Lemma 7.3 geometric selection step, as in the paper.

The paper states the large-clique threshold as a cardinal inequality
`|U| > (n/|Slice| + 1/|Direction|) · |Direction × Slice|`.  This theorem converts
that displayed form to the density premise of
`exists_selectedRichTransverseFamilies_of_finset_density_gt`, then returns the
same selected rich transverse families.

Taking `n = 2 * d` gives the paper's extraction of two directions, each
with `2d + 1` selected hyperplanes, used by the Lagrange interpolation and final
Schwartz--Zippel propagation in §7.3.
-/
theorem exists_selectedRichTransverseFamilies_of_finset_card_gt
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ d : Direction, Module.finrank K (V ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    (U : Finset (Direction × Slice)) {n : ℕ}
    (hcard :
      (((n : ℝ) / (Fintype.card Slice : ℝ) +
            1 / (Fintype.card Direction : ℝ)) *
          (Fintype.card (Direction × Slice) : ℝ)) <
        (U.card : ℝ)) :
    Nonempty (SelectedRichTransverseFamilies (K := K) (V := V) dir U n) := by
  have htotal_pos :
      0 < (Fintype.card (Direction × Slice) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Direction × Slice))
  have hdensity :
      (n : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ) := by
    exact (lt_div_iff₀ htotal_pos).2 hcard
  exact
    exists_selectedRichTransverseFamilies_of_finset_density_gt
      (K := K) (V := V) dir hdir_codim hdir_inj U hdensity

omit [FiniteDimensional K V] in
/--
The selected first family contains the smaller `d + 1` construction subfamily
used in MR's Lagrange interpolation, when the rich family has size `2d + 1`.
-/
theorem SelectedRichTransverseFamilies.exists_first_construction_subfamily
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)) :
    ∃ T : Finset Slice, T ⊆ F.firstSlices ∧ T.card = d + 1 := by
  have hle : d + 1 ≤ F.firstSlices.card := by
    rw [F.firstSlices_card]
    omega
  exact Finset.exists_subset_card_eq hle

end

end
end PCP.MRLowDegree
