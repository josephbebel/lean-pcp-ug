import Grassmann.BilinearForms.Fano.MarkedCut.ThreeComponentAssembly

/-!
# Representatives of the Fano column components

A maximal family of pairwise non-`FanoColumnConnected` column-side planes has at most three members
and meets every component of the column side. The marked-cut argument therefore splits into the
cases of zero, one, two and three component representatives.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- There is a set `s` of column-side planes, pairwise not `FanoColumnConnected`, with at most three
elements, such that every column-side plane is connected to a member of `s`. -/
theorem exists_fanoColumnComponent_representatives
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q) :
    ∃ s : Finset (NonzeroVector 3),
      (∀ n ∈ s, n ∉ fanoOffsetTypePlanes localCross) ∧
      (∀ n ∈ s, ∀ m ∈ s, n ≠ m →
        ¬FanoColumnConnected localCross n m) ∧
      s.card ≤ 3 ∧
      ∀ n, n ∉ fanoOffsetTypePlanes localCross →
        ∃ m ∈ s, FanoColumnConnected localCross n m := by
  let candidates : Finset (Finset (NonzeroVector 3)) :=
    Finset.univ.filter (fun s ↦
      (∀ n ∈ s, n ∉ fanoOffsetTypePlanes localCross) ∧
        ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
          ¬FanoColumnConnected localCross n m)
  have hempty : (∅ : Finset (NonzeroVector 3)) ∈ candidates := by
    simp [candidates]
  obtain ⟨s, hsMaximal⟩ := candidates.exists_maximal ⟨∅, hempty⟩
  have hsData :
      (∀ n ∈ s, n ∉ fanoOffsetTypePlanes localCross) ∧
        ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
          ¬FanoColumnConnected localCross n m := by
    exact (Finset.mem_filter.mp hsMaximal.1).2
  refine ⟨s, hsData.1, hsData.2,
    card_le_three_of_pairwise_not_FanoColumnConnected
      localCross s hsData.1 hsData.2, ?_⟩
  intro n hnOutside
  by_contra hnone
  push Not at hnone
  have hinsert : insert n s ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact hnOutside
      · exact hsData.1 u hu
    · intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu
      · rcases hv with rfl | hv
        · exact False.elim (huv rfl)
        · exact hnone v hv
      · rcases hv with rfl | hv
        · intro hconnected
          exact hnone u hu hconnected.symm
        · exact hsData.2 u hu v hv huv
  have hinsertSubset : insert n s ⊆ s :=
    hsMaximal.2 hinsert (Finset.subset_insert n s)
  have hnMem : n ∈ s := hinsertSubset (Finset.mem_insert_self n s)
  exact hnone n hnMem Relation.ReflTransGen.refl

end Cross

end
end Grassmann.BilinearForms
