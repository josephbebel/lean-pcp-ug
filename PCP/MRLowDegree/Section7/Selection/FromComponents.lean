import PCP.LDT.Graph.ComponentPartition
import PCP.MRLowDegree.Section7.Selection.RichFamilies

/-!
# Selected rich families from large graph components

Part of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear
size*. `exists_selectedRichTransverseFamilies_of_finset_density_gt` extracts two rich
transverse parallel families from a dense subset of `Direction × Slice`. In the Raz–Safra graph
partition the dense subsets are the large connected components of the final graph; this file
verifies the density hypothesis of the selection theorem for those components.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {K V Direction Slice : Type*}
variable [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

namespace ComponentLargeClique

/--
The density of a positive-mass connected-component label is its finset
cardinality divided by the ambient vertex count.
-/
theorem componentPart_density_eq_card_div_of_partMass_pos
    [Fintype Direction] [Fintype Slice]
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)}
    (hpos : 0 < partMass (graphComponentPart Efinal) i) :
    ((i.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ)) =
      partMass (graphComponentPart Efinal) i := by
  rcases exists_vertex_of_graphComponentPart_partMass_pos
      (E := Efinal) (i := i) hpos with
    ⟨v, hv⟩
  rw [← hv]
  simpa [graphComponentPart] using
    (partMass_graphComponentPart_eq_component_card_div (E := Efinal) v).symm

/--
If `0 ≤ threshold < θ`, then a component label of mass at least `θ` has product density
`|i| / |Direction × Slice|` strictly larger than `threshold`.
-/
theorem componentPart_density_gt_of_mem_largePartFinset
    [Fintype Direction] [Nonempty Direction]
    [Fintype Slice] [Nonempty Slice]
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {threshold θ : ℝ}
    (hthreshold_nonneg : 0 ≤ threshold)
    (hthreshold : threshold < θ)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) θ) :
    threshold < (i.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ) := by
  have hmass : θ ≤ partMass (graphComponentPart Efinal) i :=
    (Finset.mem_filter.mp hi).2
  have hpos : 0 < partMass (graphComponentPart Efinal) i :=
    (hthreshold_nonneg.trans_lt hthreshold).trans_le hmass
  rw [componentPart_density_eq_card_div_of_partMass_pos
    (Direction := Direction) (Slice := Slice)
    (Efinal := Efinal) (i := i) hpos]
  exact hthreshold.trans_le hmass

/--
Component selection for Lemma 7.3.

If `n / |Slice| + 1 / |Direction| < θ` and a component label `i` of the final graph has mass at
least `θ`, then `i` contains selected rich transverse families with `n + 1` slices in each of two
distinct directions.
-/
theorem exists_selectedRichTransverseFamilies_of_component_largePart
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ d : Direction, Module.finrank K (V ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {n : ℕ} {θ : ℝ}
    (hthreshold :
      (n : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < θ)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) θ) :
    Nonempty (SelectedRichTransverseFamilies (K := K) (V := V) dir i n) := by
  exact exists_selectedRichTransverseFamilies_of_finset_density_gt
    (K := K) (V := V) dir hdir_codim hdir_inj i
    (componentPart_density_gt_of_mem_largePartFinset
      (Direction := Direction) (Slice := Slice)
      (Efinal := Efinal) (i := i)
      (threshold :=
        (n : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ))
      (θ := θ) (by positivity) hthreshold hi)

/--
The case of `exists_selectedRichTransverseFamilies_of_component_largePart` used by the
hyperplane-pair list decoder: components count as large at threshold `δ / 4`, and Lemma 7.3 is
applied with `n = 2d`.
-/
theorem exists_selectedRichTransverseFamilies_of_component_delta_largePart
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ d : Direction, Module.finrank K (V ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {d : ℕ} {δ : ℝ}
    (hthreshold :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δ / 4)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4)) :
    Nonempty
      (SelectedRichTransverseFamilies (K := K) (V := V) dir i (2 * d)) :=
  exists_selectedRichTransverseFamilies_of_component_largePart
    (K := K) (V := V) (Direction := Direction) (Slice := Slice)
    dir hdir_codim hdir_inj
    (Efinal := Efinal) (i := i) (n := 2 * d) (θ := δ / 4)
    hthreshold hi

end ComponentLargeClique

end

end
end PCP.MRLowDegree
