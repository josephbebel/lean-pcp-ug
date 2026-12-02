import Slice.LowDegreeTest.Section4.IntersectionDiagonal

/-!
# Common completions come from the common cube

Every slice point completed by both of two crossing matchings is the completion of a point of
their common cube (`matchingCrossing_exists_commonCube_of_completion_eq`).
-/

namespace Slice.LowDegreeTest

/-- If `matchingCompletion M₁ b₁ = matchingCompletion M₂ b₂` for crossing adjacent matchings with
`n - 2` common edges, then `b₁ = matchingCrossingCube₁ z` and `b₂ = matchingCrossingCube₂ z` for
some `z ∈ {0,1}^(n-1)`. -/
lemma matchingCrossing_exists_commonCube_of_completion_eq {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (b₁ b₂ : BooleanCube n)
    (hcomp : matchingCompletion M₁ b₁ = matchingCompletion M₂ b₂) :
    ∃ z : BooleanCube (n - 1),
      matchingCrossingCube₁ hn h hcard z = b₁ ∧
      matchingCrossingCube₂ hn h hcard z = b₂ := by
  classical
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ :=
    matchingCrossing_selectedDiagonal_of_completion_eq hadj h b₁ b₂ hcomp
  let z : BooleanCube (n - 1) := fun j =>
    if hj : ∃ k : Fin (n - 2), freeCommonIndex hn k = j then
      b₁ (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard
        (Classical.choose hj))
        (matchingCommonEdgeAt_mem_left M₁ M₂ (Classical.choose hj) hcard))
    else
      s
  have hfreeCommon_injective : Function.Injective (freeCommonIndex hn) := by
    intro k l hkl
    apply Fin.ext
    simpa [freeCommonIndex] using
      congrArg (fun q : Fin (n - 1) => q.1) hkl
  have hz_common (k : Fin (n - 2)) :
      z (freeCommonIndex hn k) =
        b₁ (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
          (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)) := by
    dsimp [z]
    split
    next hj =>
      have hk : Classical.choose hj = k := hfreeCommon_injective
        (by simpa using (Classical.choose_spec hj))
      simp [hk]
    next hj =>
      exact False.elim (hj ⟨k, rfl⟩)
  have hz_switch : z (freeSwitchIndex hn) = s := by
    dsimp [z]
    split
    next hj =>
      rcases hj with ⟨k, hk⟩
      have hval := congrArg Fin.val hk
      simp [freeCommonIndex, freeSwitchIndex] at hval
      have hklt := k.isLt
      omega
    next hj =>
      rfl
  have hbit_of_selected_eq {M : PerfectMatching n} {b c : BooleanCube n}
      {k : Fin n} (heq : matchingSelectedVertex M b k =
        matchingSelectedVertex M c k) : b k = c k := by
    by_cases hb : b k = true
    · by_cases hc : c k = true
      · exact hb.trans hc.symm
      · have hc' : c k = false := Bool.eq_false_of_ne_true hc
        exfalso
        have hleft : M.left k = M.right k := by
          simpa [matchingSelectedVertex, hb, hc'] using heq
        exact (ne_of_lt (M.left_lt_right k)) hleft
    · have hb' : b k = false := Bool.eq_false_of_ne_true hb
      by_cases hc : c k = true
      · exfalso
        have hright : M.right k = M.left k := by
          simpa [matchingSelectedVertex, hb', hc] using heq
        exact (ne_of_lt (M.left_lt_right k)) hright.symm
      · have hc' : c k = false := Bool.eq_false_of_ne_true hc
        exact hb'.trans hc'.symm
  have hbit_common {k₁ k₂ : Fin n}
      (hedge : matchingEdge M₁ k₁ = matchingEdge M₂ k₂) : b₁ k₁ = b₂ k₂ := by
    obtain ⟨hleft, hright⟩ := matching_left_right_eq_of_matchingEdge_eq hedge
    by_cases hb : b₁ k₁ = true
    · have hmem := (matchingCompletion_mem_left_iff M₁ b₁ k₁).mpr hb
      rw [hcomp] at hmem
      have hmem' : M₂.left k₂ ∈ (matchingCompletion M₂ b₂).1 := by
        simpa [hleft] using hmem
      have hb₂ : b₂ k₂ = true :=
        (matchingCompletion_mem_left_iff M₂ b₂ k₂).mp hmem'
      exact hb.trans hb₂.symm
    · have hb' : b₁ k₁ = false := Bool.eq_false_of_ne_true hb
      have hmem := (matchingCompletion_mem_right_iff M₁ b₁ k₁).mpr hb'
      rw [hcomp] at hmem
      have hmem' : M₂.right k₂ ∈ (matchingCompletion M₂ b₂).1 := by
        simpa [hright] using hmem
      have hb₂ : b₂ k₂ = false :=
        (matchingCompletion_mem_right_iff M₂ b₂ k₂).mp hmem'
      exact hb'.trans hb₂.symm
  have hcube₁ : matchingCrossingCube₁ hn h hcard z = b₁ := by
    funext i
    by_cases hcommon : matchingEdge M₁ i ∈ matchingCommonEdges M₁ M₂
    · let k := matchingCommonCoordinateOfEdge M₁ M₂ hcard
        (matchingEdge M₁ i) hcommon
      have hedge : matchingCommonEdgeAt M₁ M₂ hcard k = matchingEdge M₁ i := by
        exact matchingCommonEdgeAt_coordinateOfEdge M₁ M₂ hcard
          (matchingEdge M₁ i) hcommon
      have hi : matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
          (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard) = i := by
        apply matchingEdge_injective M₁
        rw [matchingEdgeIndex_spec M₁, hedge]
      have hvalue := matchingCrossingCube₁_common_at hn h hcard k z
      rw [hz_common k] at hvalue
      have hvalue' : matchingCrossingCube₁ hn h hcard z
          (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
            (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)) = b₁ i :=
        hvalue.trans (congrArg b₁ hi)
      rw [hi] at hvalue'
      exact hvalue'
    · have hechanged : matchingEdge M₁ i ∈ matchingChangedEdges M₁ M₂ := by
        have hnotM₂ : matchingEdge M₁ i ∉ matchingEdges M₂ := by
          intro heM₂
          exact hcommon (Finset.mem_inter.mpr ⟨
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, heM₂⟩)
        exact Finset.mem_sdiff.mpr ⟨
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hnotM₂⟩
      have hchanged : matchingChangedEdges M₁ M₂ = {h.edge₁, h.edge₂} :=
        finset_eq_pair_of_card_eq_two (matchingChangedEdges_card_of_adjacent hadj)
          h.edge₁_changed h.edge₂_changed h.edge_ne.symm
      rw [hchanged] at hechanged
      simp only [Finset.mem_insert, Finset.mem_singleton] at hechanged
      rcases hechanged with heq | heq
      · have hi : i = matchingCrossingEdgeIndex₁ h := by
          apply matchingEdge_injective M₁
          calc
            matchingEdge M₁ i = h.edge₁ := heq
            _ = matchingEdge M₁ (matchingCrossingEdgeIndex₁ h) :=
              (matchingCrossingEdgeIndex₁_spec h).symm
        rw [hi]
        apply hbit_of_selected_eq
        rw [matchingCrossingCube₁_edge₁_selected]
        rw [hz_switch]
        exact hs₁.symm
      · have hi : i = matchingCrossingEdgeIndex₂ h := by
          apply matchingEdge_injective M₁
          calc
            matchingEdge M₁ i = h.edge₂ := heq
            _ = matchingEdge M₁ (matchingCrossingEdgeIndex₂ h) :=
              (matchingCrossingEdgeIndex₂_spec h).symm
        rw [hi]
        apply hbit_of_selected_eq
        rw [matchingCrossingCube₁_edge₂_selected]
        rw [hz_switch]
        exact hs₂.symm
  have hcube₂ : matchingCrossingCube₂ hn h hcard z = b₂ := by
    funext i
    by_cases hcommon : matchingEdge M₂ i ∈ matchingCommonEdges M₁ M₂
    · let k := matchingCommonCoordinateOfEdge M₁ M₂ hcard
        (matchingEdge M₂ i) hcommon
      have hedge : matchingCommonEdgeAt M₁ M₂ hcard k = matchingEdge M₂ i := by
        exact matchingCommonEdgeAt_coordinateOfEdge M₁ M₂ hcard
          (matchingEdge M₂ i) hcommon
      have hi : matchingEdgeIndex M₂ (matchingCommonEdgeAt M₁ M₂ hcard k)
          (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard) = i := by
        apply matchingEdge_injective M₂
        rw [matchingEdgeIndex_spec M₂, hedge]
      have hvalue := matchingCrossingCube₂_common_at hn h hcard k z
      rw [hz_common k] at hvalue
      have hedge₁ : matchingEdge M₁
          (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
            (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)) =
          matchingCommonEdgeAt M₁ M₂ hcard k :=
        matchingEdgeIndex_spec M₁ _ _
      have hedgeM : matchingEdge M₁
          (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
            (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)) =
          matchingEdge M₂ i := by
        exact hedge₁.trans hedge
      have hbit := hbit_common hedgeM
      have hvalue' : matchingCrossingCube₂ hn h hcard z
          (matchingEdgeIndex M₂ (matchingCommonEdgeAt M₁ M₂ hcard k)
            (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard)) = b₂ i :=
        hvalue.trans hbit
      rw [hi] at hvalue'
      exact hvalue'
    · have hechanged : matchingEdge M₂ i ∈ matchingChangedEdges M₂ M₁ := by
        have hnotM₁ : matchingEdge M₂ i ∉ matchingEdges M₁ := by
          intro heM₁
          exact hcommon (Finset.mem_inter.mpr ⟨heM₁,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        exact Finset.mem_sdiff.mpr ⟨
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hnotM₁⟩
      have hchanged : matchingChangedEdges M₂ M₁ = {h.cross₁, h.cross₂} :=
        finset_eq_pair_of_card_eq_two hadj.2 h.cross₁_changed h.cross₂_changed
          h.cross_ne.symm
      rw [hchanged] at hechanged
      simp only [Finset.mem_insert, Finset.mem_singleton] at hechanged
      rcases hechanged with heq | heq
      · have hi : i = matchingCrossingCrossIndex₁ h := by
          apply matchingEdge_injective M₂
          calc
            matchingEdge M₂ i = h.cross₁ := heq
            _ = matchingEdge M₂ (matchingCrossingCrossIndex₁ h) :=
              (matchingCrossingCrossIndex₁_spec h).symm
        rw [hi]
        apply hbit_of_selected_eq
        rw [matchingCrossingCube₂_cross₁_selected]
        rw [hz_switch]
        exact hs₃.symm
      · have hi : i = matchingCrossingCrossIndex₂ h := by
          apply matchingEdge_injective M₂
          calc
            matchingEdge M₂ i = h.cross₂ := heq
            _ = matchingEdge M₂ (matchingCrossingCrossIndex₂ h) :=
              (matchingCrossingCrossIndex₂_spec h).symm
        rw [hi]
        apply hbit_of_selected_eq
        rw [matchingCrossingCube₂_cross₂_selected]
        rw [hz_switch]
        exact hs₄.symm
  exact ⟨z, hcube₁, hcube₂⟩

end Slice.LowDegreeTest
