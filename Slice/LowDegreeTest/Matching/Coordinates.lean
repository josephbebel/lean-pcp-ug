import Slice.LowDegreeTest.Matching.Crossing

/-!
# Indexing the common edges of two matchings

The edges shared by two matchings, their count `n - 2` for adjacent matchings, and the index
of a common edge in each matching.
-/

namespace Slice.LowDegreeTest

/-- The edges shared by the perfect matchings `M₁` and `M₂`. -/
noncomputable def matchingCommonEdges {n : ℕ}
    (M₁ M₂ : PerfectMatching n) : Finset (Finset (Fin (2 * n))) :=
  matchingEdges M₁ ∩ matchingEdges M₂

lemma matchingCommonEdges_card_of_adjacent {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂) :
    (matchingCommonEdges M₁ M₂).card = n - 2 := by
  have hcard := Finset.card_inter_add_card_sdiff
    (matchingEdges M₁) (matchingEdges M₂)
  have hdiff : (matchingEdges M₁ \ matchingEdges M₂).card = 2 := h.1
  rw [matchingEdges_card M₁, hdiff] at hcard
  change (matchingEdges M₁ ∩ matchingEdges M₂).card = n - 2
  omega

lemma matchingEdge_exists_of_mem_matchingEdges {n : ℕ} (M : PerfectMatching n)
    {e : Finset (Fin (2 * n))} (he : e ∈ matchingEdges M) :
    ∃ k : Fin n, matchingEdge M k = e := by
  simpa [matchingEdges] using he

/-- An index `k` with `matchingEdge M k = e`, for an edge `e` of `M` (chosen; it is unique by
`matchingEdge_injective`). -/
noncomputable def matchingEdgeIndex {n : ℕ} (M : PerfectMatching n)
    (e : Finset (Fin (2 * n))) (he : e ∈ matchingEdges M) : Fin n :=
  Classical.choose (matchingEdge_exists_of_mem_matchingEdges M he)

lemma matchingEdgeIndex_spec {n : ℕ} (M : PerfectMatching n)
    (e : Finset (Fin (2 * n))) (he : e ∈ matchingEdges M) :
    matchingEdge M (matchingEdgeIndex M e he) = e := by
  exact Classical.choose_spec (matchingEdge_exists_of_mem_matchingEdges M he)

/-- The `k`-th common edge of `M₁` and `M₂`, in a fixed enumeration of the `n - 2` common edges. -/
noncomputable def matchingCommonEdgeAt {n : ℕ}
    (M₁ M₂ : PerfectMatching n)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (k : Fin (n - 2)) :
    Finset (Fin (2 * n)) :=
  ((matchingCommonEdges M₁ M₂).equivFin.symm (Fin.cast hcard.symm k)).1

lemma matchingCommonEdgeAt_mem {n : ℕ} (M₁ M₂ : PerfectMatching n)
    (k : Fin (n - 2))
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    matchingCommonEdgeAt M₁ M₂ hcard k ∈ matchingCommonEdges M₁ M₂ := by
  exact ((matchingCommonEdges M₁ M₂).equivFin.symm (Fin.cast hcard.symm k)).2

lemma matchingCommonEdgeAt_mem_left {n : ℕ} (M₁ M₂ : PerfectMatching n)
    (k : Fin (n - 2))
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    matchingCommonEdgeAt M₁ M₂ hcard k ∈ matchingEdges M₁ := by
  exact (Finset.mem_inter.mp (matchingCommonEdgeAt_mem M₁ M₂ k hcard)).1

lemma matchingCommonEdgeAt_mem_right {n : ℕ} (M₁ M₂ : PerfectMatching n)
    (k : Fin (n - 2))
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    matchingCommonEdgeAt M₁ M₂ hcard k ∈ matchingEdges M₂ := by
  exact (Finset.mem_inter.mp (matchingCommonEdgeAt_mem M₁ M₂ k hcard)).2

end Slice.LowDegreeTest
