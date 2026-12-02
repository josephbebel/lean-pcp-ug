import Slice.LowDegreeTest.Section4.IntersectionSurjectivity

/-!
# Selected vertices at a common completion of two crossing matchings

If two crossing matchings have the same completion at cube points `b₁` and `b₂`, then on the
changed edges one bit decides the selected vertices: both matchings select the first and fourth
crossing vertices, or both select the second and third
(`matchingCrossing_selectedDiagonal_of_completion_eq`).
-/

namespace Slice.LowDegreeTest

/-- If `matchingCompletion M₁ b₁ = matchingCompletion M₂ b₂` for crossing adjacent matchings, then
for some bit `s`, on the changed edges `M₁` selects the first and fourth crossing vertices and
`M₂` selects the first and fourth (if `s` is true), or `M₁` selects the second and third and
`M₂` the third and second (if `s` is false). -/
lemma matchingCrossing_selectedDiagonal_of_completion_eq {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂) (b₁ b₂ : BooleanCube n)
    (hcomp : matchingCompletion M₁ b₁ = matchingCompletion M₂ b₂) :
    ∃ s : Bool,
      matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₁ h) =
          (if s = true then h.firstVertex else h.secondVertex) ∧
      matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₂ h) =
          (if s = true then h.fourthVertex else h.thirdVertex) ∧
      matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h) =
          (if s = true then h.firstVertex else h.thirdVertex) ∧
      matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h) =
          (if s = true then h.fourthVertex else h.secondVertex) := by
  let a₁ := matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₁ h)
  let a₂ := matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₂ h)
  let c₁ := matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h)
  let c₂ := matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h)
  change ∃ s : Bool,
    a₁ = (if s = true then h.firstVertex else h.secondVertex) ∧
      a₂ = (if s = true then h.fourthVertex else h.thirdVertex) ∧
      c₁ = (if s = true then h.firstVertex else h.thirdVertex) ∧
      c₂ = (if s = true then h.fourthVertex else h.secondVertex)
  have hset : ({a₁, a₂} : Finset (Fin (2 * n))) = {c₁, c₂} := by
    exact matchingCrossing_changedSelectedVertices_eq_of_completion_eq hadj h b₁ b₂
      hcomp
  have ha₁mem : a₁ ∈ h.edge₁ := by
    have hv : matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₁ h) ∈
        matchingEdge M₁ (matchingCrossingEdgeIndex₁ h) := by
      cases hbit : b₁ (matchingCrossingEdgeIndex₁ h) <;>
        simp [matchingSelectedVertex, matchingEdge, hbit]
    simpa [a₁, matchingCrossingEdgeIndex₁_spec h] using hv
  have ha₂mem : a₂ ∈ h.edge₂ := by
    have hv : matchingSelectedVertex M₁ b₁ (matchingCrossingEdgeIndex₂ h) ∈
        matchingEdge M₁ (matchingCrossingEdgeIndex₂ h) := by
      cases hbit : b₁ (matchingCrossingEdgeIndex₂ h) <;>
        simp [matchingSelectedVertex, matchingEdge, hbit]
    simpa [a₂, matchingCrossingEdgeIndex₂_spec h] using hv
  have hc₁mem : c₁ ∈ h.cross₁ := by
    have hv : matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₁ h) ∈
        matchingEdge M₂ (matchingCrossingCrossIndex₁ h) := by
      cases hbit : b₂ (matchingCrossingCrossIndex₁ h) <;>
        simp [matchingSelectedVertex, matchingEdge, hbit]
    simpa [c₁, matchingCrossingCrossIndex₁_spec h] using hv
  have hc₂mem : c₂ ∈ h.cross₂ := by
    have hv : matchingSelectedVertex M₂ b₂ (matchingCrossingCrossIndex₂ h) ∈
        matchingEdge M₂ (matchingCrossingCrossIndex₂ h) := by
      cases hbit : b₂ (matchingCrossingCrossIndex₂ h) <;>
        simp [matchingSelectedVertex, matchingEdge, hbit]
    simpa [c₂, matchingCrossingCrossIndex₂_spec h] using hv
  have ha₁cases : a₁ = h.firstVertex ∨ a₁ = h.secondVertex := by
    rw [h.edge₁_eq] at ha₁mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ha₁mem
  have ha₂cases : a₂ = h.thirdVertex ∨ a₂ = h.fourthVertex := by
    rw [h.edge₂_eq] at ha₂mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ha₂mem
  have hc₁cases : c₁ = h.firstVertex ∨ c₁ = h.thirdVertex := by
    rw [h.cross₁_eq] at hc₁mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hc₁mem
  have hc₂cases : c₂ = h.secondVertex ∨ c₂ = h.fourthVertex := by
    rw [h.cross₂_eq] at hc₂mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hc₂mem
  have hedge₁M₁ : h.edge₁ ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using h.edge₁_changed)).1
  have hedge₂M₁ : h.edge₂ ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using h.edge₂_changed)).1
  have hcross₁M₂ : h.cross₁ ∈ matchingEdges M₂ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using h.cross₁_changed)).1
  have hcross₂M₂ : h.cross₂ ∈ matchingEdges M₂ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using h.cross₂_changed)).1
  have hcard_edge₁ : h.edge₁.card = 2 :=
    matchingEdge_card_of_mem_matchingEdges M₁ hedge₁M₁
  have hcard_edge₂ : h.edge₂.card = 2 :=
    matchingEdge_card_of_mem_matchingEdges M₁ hedge₂M₁
  have hcard_cross₁ : h.cross₁.card = 2 :=
    matchingEdge_card_of_mem_matchingEdges M₂ hcross₁M₂
  have hcard_cross₂ : h.cross₂.card = 2 :=
    matchingEdge_card_of_mem_matchingEdges M₂ hcross₂M₂
  have hfirst_second : h.firstVertex ≠ h.secondVertex := by
    intro heq
    rw [h.edge₁_eq, heq] at hcard_edge₁
    simp at hcard_edge₁
  have hthird_fourth : h.thirdVertex ≠ h.fourthVertex := by
    intro heq
    rw [h.edge₂_eq, heq] at hcard_edge₂
    simp at hcard_edge₂
  have hfirst_third : h.firstVertex ≠ h.thirdVertex := by
    intro heq
    rw [h.cross₁_eq, heq] at hcard_cross₁
    simp at hcard_cross₁
  have hsecond_fourth : h.secondVertex ≠ h.fourthVertex := by
    intro heq
    rw [h.cross₂_eq, heq] at hcard_cross₂
    simp at hcard_cross₂
  have hdisj : Disjoint h.edge₁ h.edge₂ :=
    matchingEdges_disjoint_of_ne M₁ hedge₁M₁ hedge₂M₁ h.edge_ne
  have hfirst_fourth : h.firstVertex ≠ h.fourthVertex := by
    intro heq
    have hv₁ : h.firstVertex ∈ h.edge₁ := by
      rw [h.edge₁_eq]
      simp
    have hv₂ : h.fourthVertex ∈ h.edge₂ := by
      rw [h.edge₂_eq]
      simp
    exact (Finset.disjoint_left.mp hdisj) hv₁ (by simpa [heq] using hv₂)
  have hsecond_third : h.secondVertex ≠ h.thirdVertex := by
    intro heq
    have hv₁ : h.secondVertex ∈ h.edge₁ := by
      rw [h.edge₁_eq]
      simp
    have hv₂ : h.thirdVertex ∈ h.edge₂ := by
      rw [h.edge₂_eq]
      simp
    exact (Finset.disjoint_left.mp hdisj) hv₁ (by simpa [heq] using hv₂)
  have hsecond_ne_cross₁ : h.secondVertex ≠ c₁ := by
    intro heq
    rcases hc₁cases with hc | hc
    · exact hfirst_second (heq.trans hc).symm
    · exact hsecond_third (heq.trans hc)
  have hfirst_ne_cross₂ : h.firstVertex ≠ c₂ := by
    intro heq
    rcases hc₂cases with hc | hc
    · exact hfirst_second (heq.trans hc)
    · exact hfirst_fourth (heq.trans hc)
  have hthird_ne_cross₂ : h.thirdVertex ≠ c₂ := by
    intro heq
    rcases hc₂cases with hc | hc
    · exact hsecond_third (heq.trans hc).symm
    · exact hthird_fourth (heq.trans hc)
  have hfourth_ne_cross₁ : h.fourthVertex ≠ c₁ := by
    intro heq
    rcases hc₁cases with hc | hc
    · exact hfirst_fourth (heq.trans hc).symm
    · exact hthird_fourth (heq.trans hc).symm
  have ha₁rhs : a₁ = c₁ ∨ a₁ = c₂ := by
    have : a₁ ∈ ({c₁, c₂} : Finset (Fin (2 * n))) := by
      rw [← hset]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have ha₂rhs : a₂ = c₁ ∨ a₂ = c₂ := by
    have : a₂ ∈ ({c₁, c₂} : Finset (Fin (2 * n))) := by
      rw [← hset]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases ha₁cases with ha₁first | ha₁second
  · have hfirstc₁ : h.firstVertex = c₁ := by
      rcases ha₁rhs with hfc₁ | hfc₂
      · exact ha₁first ▸ hfc₁
      · exact False.elim (hfirst_ne_cross₂ (ha₁first ▸ hfc₂))
    have ha₂_ne_first : a₂ ≠ h.firstVertex := by
      intro ha₂first
      rcases ha₂cases with ha₂third | ha₂fourth
      · exact hfirst_third (ha₂first.symm.trans ha₂third)
      · exact hfirst_fourth (ha₂first.symm.trans ha₂fourth)
    have ha₂c₂ : a₂ = c₂ := by
      rcases ha₂rhs with ha₂c₁ | ha₂c₂
      · exact False.elim (ha₂_ne_first (ha₂c₁.trans hfirstc₁.symm))
      · exact ha₂c₂
    have ha₂fourth : a₂ = h.fourthVertex := by
      rcases ha₂cases with ha₂third | ha₂fourth
      · rcases hc₂cases with hc₂second | hc₂fourth
        · exact False.elim (hsecond_third.symm
            ((ha₂third.symm.trans ha₂c₂).trans hc₂second))
        · exact False.elim (hthird_fourth
            ((ha₂third.symm.trans ha₂c₂).trans hc₂fourth))
      · exact ha₂fourth
    refine ⟨true, ?_⟩
    exact ⟨ha₁first, ha₂fourth, hfirstc₁.symm, ha₂c₂.symm.trans ha₂fourth⟩
  · have hsecondc₂ : h.secondVertex = c₂ := by
      rcases ha₁rhs with hsc₁ | hsc₂
      · exact False.elim (hsecond_ne_cross₁ (ha₁second ▸ hsc₁))
      · exact ha₁second ▸ hsc₂
    have ha₂_ne_second : a₂ ≠ h.secondVertex := by
      intro ha₂second
      rcases ha₂cases with ha₂third | ha₂fourth
      · exact hsecond_third (ha₂second.symm.trans ha₂third)
      · exact hsecond_fourth (ha₂second.symm.trans ha₂fourth)
    have ha₂c₁ : a₂ = c₁ := by
      rcases ha₂rhs with ha₂c₁ | ha₂c₂
      · exact ha₂c₁
      · exact False.elim (ha₂_ne_second (ha₂c₂.trans hsecondc₂.symm))
    have ha₂third : a₂ = h.thirdVertex := by
      rcases ha₂cases with ha₂third | ha₂fourth
      · exact ha₂third
      · rcases hc₁cases with hc₁first | hc₁third
        · exact False.elim (hfirst_fourth.symm
            ((ha₂fourth.symm.trans ha₂c₁).trans hc₁first))
        · exact False.elim (hthird_fourth.symm
            ((ha₂fourth.symm.trans ha₂c₁).trans hc₁third))
    refine ⟨false, ?_⟩
    exact ⟨ha₁second, ha₂third, ha₂c₁.symm.trans ha₂third, hsecondc₂.symm⟩

end Slice.LowDegreeTest
