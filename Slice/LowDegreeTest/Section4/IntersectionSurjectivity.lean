import Slice.LowDegreeTest.Section4.ErrorCardinality

/-!
# Surjectivity of the crossing coordinate maps

The coordinate maps from the matching cubes of two crossing matchings to their common cube are
surjective, and the selected vertices on the changed edges agree at a common completion.
-/

namespace Slice.LowDegreeTest

lemma matchingCrossingCoordinateMap₁_surjective {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    Function.Surjective
      (matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard) := by
  intro j
  rcases freeCommonIndex_or_freeSwitch hn j with ⟨k, hkj⟩ | hj
  · refine ⟨matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
      (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard), ?_⟩
    exact (matchingCrossingCoordinateMap₁_common_at hn h hcard k).trans hkj
  · refine ⟨matchingCrossingEdgeIndex₁ h, ?_⟩
    exact (matchingCrossingCoordinateMap₁_edge₁ hn h hcard).trans hj.symm

lemma matchingCrossingCoordinateMap₂_surjective {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    Function.Surjective
      (matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard) := by
  intro j
  rcases freeCommonIndex_or_freeSwitch hn j with ⟨k, hkj⟩ | hj
  · refine ⟨matchingEdgeIndex M₂ (matchingCommonEdgeAt M₁ M₂ hcard k)
      (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard), ?_⟩
    exact (matchingCrossingCoordinateMap₂_common_at hn h hcard k).trans hkj
  · refine ⟨matchingCrossingCrossIndex₁ h, ?_⟩
    exact (matchingCrossingCoordinateMap₂_cross₁ hn h hcard).trans hj.symm

lemma matchingCrossing_changedSelectedVertices_eq_of_completion_eq {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂) (b₁ b₂ : BooleanCube n)
    (hcomp : matchingCompletion M₁ b₁ = matchingCompletion M₂ b₂) :
    ({matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₁ h),
      matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₂ h)} :
        Finset (Fin (2 * n))) =
      ({matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h),
        matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h)} :
        Finset (Fin (2 * n))) := by
  have hsubset :
      ({matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₁ h),
        matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₂ h)} :
          Finset (Fin (2 * n))) ⊆
        ({matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h),
          matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h)} :
          Finset (Fin (2 * n))) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with hv | hv
    · let k := matchingCrossingEdgeIndex₁ h
      let e := matchingEdge M₁ k
      have hechanged : e ∈ matchingChangedEdges M₁ M₂ := by
        simpa [e, k, matchingCrossingEdgeIndex₁_spec h] using h.edge₁_changed
      have heM₁ : e ∈ matchingEdges M₁ :=
        (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hechanged)).1
      have henotM₂ : e ∉ matchingEdges M₂ :=
        (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hechanged)).2
      have hvM₁ : v ∈ e := by
        have hv' : matchingSelectedVertex M₁ b₁ k ∈ matchingEdge M₁ k := by
          cases hbit : b₁ k <;> simp [matchingSelectedVertex, matchingEdge, hbit]
        simpa [e, k, hv] using hv'
      have hvcomp₁ : v ∈ (matchingCompletion M₁ b₁).1 := by
        rw [hv]
        exact matchingSelectedVertex_mem_matchingCompletion M₁ b₁ k
      have hvcomp₂ : v ∈ (matchingCompletion M₂ b₂).1 := by
        rw [← hcomp]
        exact hvcomp₁
      have hvimage : v ∈ Finset.univ.image (matchingSelectedVertex M₂ b₂) := by
        simpa [matchingCompletion] using hvcomp₂
      rcases Finset.mem_image.mp hvimage with ⟨l, -, hl⟩
      let e' := matchingEdge M₂ l
      have he'M₂ : e' ∈ matchingEdges M₂ := by
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
      have hvM₂ : v ∈ e' := by
        have hv' : matchingSelectedVertex M₂ b₂ l ∈ matchingEdge M₂ l := by
          cases hbit : b₂ l <;> simp [matchingSelectedVertex, matchingEdge, hbit]
        simpa [e', hl] using hv'
      have he'notcommon : e' ∉ matchingCommonEdges M₁ M₂ := by
        intro he'common
        have he'M₁ : e' ∈ matchingEdges M₁ := (Finset.mem_inter.mp he'common).1
        have he'eq : e = e' := matchingEdges_eq_of_mem_of_common_vertex M₁
          heM₁ he'M₁ hvM₁ hvM₂
        exact henotM₂ (he'eq.symm ▸ he'M₂)
      have he'changed : e' ∈ matchingChangedEdges M₂ M₁ := by
        change e' ∈ (matchingEdges M₂ \ matchingEdges M₁)
        refine Finset.mem_sdiff.mpr ⟨he'M₂, ?_⟩
        intro he'M₁
        exact he'notcommon (Finset.mem_inter.mpr ⟨he'M₁, he'M₂⟩)
      have hchanged : matchingChangedEdges M₂ M₁ = {h.cross₁, h.cross₂} :=
        finset_eq_pair_of_card_eq_two hadj.2 h.cross₁_changed h.cross₂_changed
          h.cross_ne.symm
      have he'pair : e' = h.cross₁ ∨ e' = h.cross₂ := by
        rw [hchanged] at he'changed
        simpa [eq_comm] using he'changed
      rcases he'pair with he'cross | he'cross
      · left
        have hlidx : l = matchingCrossingCrossIndex₁ h := by
          apply matchingEdge_injective M₂
          calc
            matchingEdge M₂ l = e' := rfl
            _ = h.cross₁ := he'cross
            _ = matchingEdge M₂ (matchingCrossingCrossIndex₁ h) :=
              (matchingCrossingCrossIndex₁_spec h).symm
        calc
          v = matchingSelectedVertex M₂ b₂ l := hl.symm
          _ = matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h) := by
            rw [hlidx]
      · right
        have hlidx : l = matchingCrossingCrossIndex₂ h := by
          apply matchingEdge_injective M₂
          calc
            matchingEdge M₂ l = e' := rfl
            _ = h.cross₂ := he'cross
            _ = matchingEdge M₂ (matchingCrossingCrossIndex₂ h) :=
              (matchingCrossingCrossIndex₂_spec h).symm
        calc
          v = matchingSelectedVertex M₂ b₂ l := hl.symm
          _ = matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h) := by
            rw [hlidx]
    · let k := matchingCrossingEdgeIndex₂ h
      let e := matchingEdge M₁ k
      have hechanged : e ∈ matchingChangedEdges M₁ M₂ := by
        simpa [e, k, matchingCrossingEdgeIndex₂_spec h] using h.edge₂_changed
      have heM₁ : e ∈ matchingEdges M₁ :=
        (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hechanged)).1
      have henotM₂ : e ∉ matchingEdges M₂ :=
        (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hechanged)).2
      have hvM₁ : v ∈ e := by
        have hv' : matchingSelectedVertex M₁ b₁ k ∈ matchingEdge M₁ k := by
          cases hbit : b₁ k <;> simp [matchingSelectedVertex, matchingEdge, hbit]
        simpa [e, k, hv] using hv'
      have hvcomp₁ : v ∈ (matchingCompletion M₁ b₁).1 := by
        rw [hv]
        exact matchingSelectedVertex_mem_matchingCompletion M₁ b₁ k
      have hvcomp₂ : v ∈ (matchingCompletion M₂ b₂).1 := by
        rw [← hcomp]
        exact hvcomp₁
      have hvimage : v ∈ Finset.univ.image (matchingSelectedVertex M₂ b₂) := by
        simpa [matchingCompletion] using hvcomp₂
      rcases Finset.mem_image.mp hvimage with ⟨l, -, hl⟩
      let e' := matchingEdge M₂ l
      have he'M₂ : e' ∈ matchingEdges M₂ := by
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
      have hvM₂ : v ∈ e' := by
        have hv' : matchingSelectedVertex M₂ b₂ l ∈ matchingEdge M₂ l := by
          cases hbit : b₂ l <;> simp [matchingSelectedVertex, matchingEdge, hbit]
        simpa [e', hl] using hv'
      have he'notcommon : e' ∉ matchingCommonEdges M₁ M₂ := by
        intro he'common
        have he'M₁ : e' ∈ matchingEdges M₁ := (Finset.mem_inter.mp he'common).1
        have he'eq : e = e' := matchingEdges_eq_of_mem_of_common_vertex M₁
          heM₁ he'M₁ hvM₁ hvM₂
        exact henotM₂ (he'eq.symm ▸ he'M₂)
      have he'changed : e' ∈ matchingChangedEdges M₂ M₁ := by
        change e' ∈ (matchingEdges M₂ \ matchingEdges M₁)
        refine Finset.mem_sdiff.mpr ⟨he'M₂, ?_⟩
        intro he'M₁
        exact he'notcommon (Finset.mem_inter.mpr ⟨he'M₁, he'M₂⟩)
      have hchanged : matchingChangedEdges M₂ M₁ = {h.cross₁, h.cross₂} :=
        finset_eq_pair_of_card_eq_two hadj.2 h.cross₁_changed h.cross₂_changed
          h.cross_ne.symm
      have he'pair : e' = h.cross₁ ∨ e' = h.cross₂ := by
        rw [hchanged] at he'changed
        simpa [eq_comm] using he'changed
      rcases he'pair with he'cross | he'cross
      · left
        have hlidx : l = matchingCrossingCrossIndex₁ h := by
          apply matchingEdge_injective M₂
          calc
            matchingEdge M₂ l = e' := rfl
            _ = h.cross₁ := he'cross
            _ = matchingEdge M₂ (matchingCrossingCrossIndex₁ h) :=
              (matchingCrossingCrossIndex₁_spec h).symm
        calc
          v = matchingSelectedVertex M₂ b₂ l := hl.symm
          _ = matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h) := by
            rw [hlidx]
      · right
        have hlidx : l = matchingCrossingCrossIndex₂ h := by
          apply matchingEdge_injective M₂
          calc
            matchingEdge M₂ l = e' := rfl
            _ = h.cross₂ := he'cross
            _ = matchingEdge M₂ (matchingCrossingCrossIndex₂ h) :=
              (matchingCrossingCrossIndex₂_spec h).symm
        calc
          v = matchingSelectedVertex M₂ b₂ l := hl.symm
          _ = matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h) := by
            rw [hlidx]
  apply Finset.eq_of_subset_of_card_le hsubset
  have hcard₁ :
      ({matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₁ h),
        matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₂ h)} :
          Finset (Fin (2 * n))).card = 2 := by
    have hne : matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₁ h) ≠
        matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₂ h) := by
      intro heq
      exact matchingCrossingEdgeIndices_ne h
        (matchingSelectedVertex_injective M₁ b₁ heq)
    simp [hne]
  have hcard₂ :
      ({matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h),
        matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h)} :
          Finset (Fin (2 * n))).card = 2 := by
    have hne : matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h) ≠
        matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h) := by
      intro heq
      exact matchingCrossingCrossIndices_ne h
        (matchingSelectedVertex_injective M₂ b₂ heq)
    simp [hne]
  rw [hcard₂, hcard₁]

end Slice.LowDegreeTest
