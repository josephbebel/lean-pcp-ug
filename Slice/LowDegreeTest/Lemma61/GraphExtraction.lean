import Slice.LowDegreeTest.AssGraphExtraction

/-!
# TR26-152 Lemma 6.1: a star or a matching among the good edges

The good edges in Lemma 6.1 are pairs `(i, j)` with `i < j`, so forgetting the orientation is
injective and the undirected good-edge graph has as many edges as there are good pairs. The
usual argument (a vertex of large degree, or a large greedy matching) then applies at the
undirected threshold `2(L-1)² < |D|`.
-/

namespace Slice.LowDegreeTest

noncomputable section

/-- On a set of ordered pairs `(i, j)` with `i < j`, the map to the unordered pair `{i, j}` is
injective. -/
lemma assUndirectedEdge_injOn_of_ordered
    {N : ℕ} (D : Finset (Fin N × Fin N))
    (horder : ∀ e ∈ D, e.1 < e.2) :
    Set.InjOn assUndirectedEdge (D : Set (Fin N × Fin N)) := by
  intro e heD f hfD hef
  have he1 : e.1 = f.1 ∨ e.1 = f.2 := by
    have hm : e.1 ∈ assUndirectedEdge f := by
      rw [← hef]
      simp [assUndirectedEdge]
    simpa [assUndirectedEdge] using hm
  have he2 : e.2 = f.1 ∨ e.2 = f.2 := by
    have hm : e.2 ∈ assUndirectedEdge f := by
      rw [← hef]
      simp [assUndirectedEdge]
    simpa [assUndirectedEdge] using hm
  have he := horder e heD
  have hf := horder f hfD
  rcases e with ⟨e1, e2⟩
  rcases f with ⟨f1, f2⟩
  change e1 < e2 at he
  change f1 < f2 at hf
  change e1 = f1 ∨ e1 = f2 at he1
  change e2 = f1 ∨ e2 = f2 at he2
  change (e1, e2) = (f1, f2)
  rcases he1 with h11 | h12 <;> rcases he2 with h21 | h22
  · omega
  · exact Prod.ext h11 h22
  · omega
  · omega

/-- The star-or-matching selection in the proof of TR26-152 Lemma 6.1. If `D` consists of pairs
`(i, j)` with `i < j` and `2(L-1)² < |D|`, then either there are `L` pairwise disjoint pairs
`(a_i, b_i) ∈ D` with `a_i < b_i`, or there is a center and `L` leaves (not containing the
center) each joined to the center by an edge of the undirected image of `D`. -/
theorem ass_exists_indexed_matching_or_star_of_ordered
    {N : ℕ} (D : Finset (Fin N × Fin N)) (L : ℕ)
    (horder : ∀ e ∈ D, e.1 < e.2)
    (hlarge : 2 * (L - 1) * (L - 1) < D.card) :
    (∃ a b : Fin L → Fin N,
      (∀ i, a i < b i) ∧
      (∀ i, (a i, b i) ∈ D) ∧
      ∀ i j, i ≠ j →
        Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j})) ∨
      ∃ center : Fin N, ∃ leaves : Finset (Fin N),
        center ∉ leaves ∧ leaves.card = L ∧
          ∀ leaf ∈ leaves,
            ({center, leaf} : Finset (Fin N)) ∈ assUndirectedEdges D := by
  classical
  have hcard : (assUndirectedEdges D).card = D.card := by
    exact Finset.card_image_of_injOn
      (assUndirectedEdge_injOn_of_ordered D horder)
  have hundirectedLarge :
      2 * (L - 1) * (L - 1) < (assUndirectedEdges D).card := by
    rw [hcard]
    exact hlarge
  have hloop : ∀ e ∈ D, e.1 ≠ e.2 := by
    intro e he
    exact ne_of_lt (horder e he)
  rcases ass_exists_matching_or_star
      (assUndirectedEdges D) L
      (fun s hs => assUndirectedEdges_edge_card D hloop hs)
      hundirectedLarge with hmatching | hstar
  · rcases hmatching with ⟨M, hME, hMmatching, hMcard⟩
    obtain ⟨a₀, b₀, hedge₀, hgood₀, hdisjoint₀⟩ :=
      assEdgeMatching_select_exact
        (assUndirectedEdges D) M L hME hMmatching hMcard
        (fun s hs => assUndirectedEdges_edge_card D hloop hs)
    have hedgeData : ∀ i, ∃ e ∈ D,
        assUndirectedEdge e = ({a₀ i, b₀ i} : Finset (Fin N)) := by
      intro i
      rcases Finset.mem_image.mp (hgood₀ i) with ⟨e, heD, he⟩
      exact ⟨e, heD, he⟩
    let edge : Fin L → Fin N × Fin N := fun i =>
      Classical.choose (hedgeData i)
    have hedgeD : ∀ i, edge i ∈ D := by
      intro i
      exact (Classical.choose_spec (hedgeData i)).1
    have hedgeSet : ∀ i,
        assUndirectedEdge (edge i) =
          ({a₀ i, b₀ i} : Finset (Fin N)) := by
      intro i
      exact (Classical.choose_spec (hedgeData i)).2
    let a : Fin L → Fin N := fun i => (edge i).1
    let b : Fin L → Fin N := fun i => (edge i).2
    refine Or.inl ⟨a, b, ?_, ?_, ?_⟩
    · intro i
      exact horder (edge i) (hedgeD i)
    · intro i
      exact hedgeD i
    · intro i j hij
      have hi : ({a i, b i} : Finset (Fin N)) = {a₀ i, b₀ i} := by
        change assUndirectedEdge (edge i) = {a₀ i, b₀ i}
        exact hedgeSet i
      have hj : ({a j, b j} : Finset (Fin N)) = {a₀ j, b₀ j} := by
        change assUndirectedEdge (edge j) = {a₀ j, b₀ j}
        exact hedgeSet j
      rw [hi, hj]
      exact hdisjoint₀ i j hij
  · rcases hstar with ⟨center, hcenter⟩
    obtain ⟨leaves, hcenterLeaves, hleavesCard, hleaves⟩ :=
      assEdgeStar_select_exact
        (assUndirectedEdges D) center L hcenter
        (fun s hs => assUndirectedEdges_edge_card D hloop hs)
    exact Or.inr ⟨center, leaves, hcenterLeaves, hleavesCard, hleaves⟩

end

end Slice.LowDegreeTest
