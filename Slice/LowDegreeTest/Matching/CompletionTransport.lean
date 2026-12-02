import Slice.LowDegreeTest.Matching.Cube

/-!
# Completions of two crossing matchings

For two adjacent matchings with a crossing (`MatchingCrossing`), the selected vertices on the
common edges and on the changed edges are related so that both matchings produce the same
completion at corresponding cube points (`matchingCrossing_matchingCompletion_eq`).
-/

namespace Slice.LowDegreeTest

lemma matchingCommonCoordinateOfEdge_at {n : ℕ}
    (M₁ M₂ : PerfectMatching n)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (k : Fin (n - 2)) :
    matchingCommonCoordinateOfEdge M₁ M₂ hcard
        (matchingCommonEdgeAt M₁ M₂ hcard k)
        (matchingCommonEdgeAt_mem M₁ M₂ k hcard) = k := by
  unfold matchingCommonCoordinateOfEdge
  have hsub :
      (⟨matchingCommonEdgeAt M₁ M₂ hcard k,
        matchingCommonEdgeAt_mem M₁ M₂ k hcard⟩ :
        {e // e ∈ matchingCommonEdges M₁ M₂}) =
      (matchingCommonEdges M₁ M₂).equivFin.symm (Fin.cast hcard.symm k) := by
    apply Subtype.ext
    rfl
  rw [hsub]
  simp

lemma matching_left_right_eq_of_matchingEdge_eq {n : ℕ}
    {M₁ M₂ : PerfectMatching n} {k₁ k₂ : Fin n}
    (heq : matchingEdge M₁ k₁ = matchingEdge M₂ k₂) :
    M₁.left k₁ = M₂.left k₂ ∧ M₁.right k₁ = M₂.right k₂ := by
  have hpair := matchingEdge_eq_pair_endpoints M₁ k₁
    (M₂.left k₂) (M₂.right k₂) (by
      rw [heq]
      rfl)
  rcases hpair with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · exact ⟨hleft, hright⟩
  · exfalso
    apply (not_lt_of_ge (le_of_lt (M₂.left_lt_right k₂)))
    simpa [hleft, hright] using M₁.left_lt_right k₁

lemma matchingCrossing_common_selected_eq {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1))
    (e : Finset (Fin (2 * n)))
    (he : e ∈ matchingCommonEdges M₁ M₂) :
    matchingSelectedVertex M₁
        (matchingCrossingCube₁ hn h hcard z)
        (matchingEdgeIndex M₁ e (Finset.mem_inter.mp he).1) =
      matchingSelectedVertex M₂
        (matchingCrossingCube₂ hn h hcard z)
        (matchingEdgeIndex M₂ e (Finset.mem_inter.mp he).2) := by
  let k₁ := matchingEdgeIndex M₁ e (Finset.mem_inter.mp he).1
  let k₂ := matchingEdgeIndex M₂ e (Finset.mem_inter.mp he).2
  have hedge₁ : matchingEdge M₁ k₁ = e := by
    exact matchingEdgeIndex_spec M₁ e (Finset.mem_inter.mp he).1
  have hedge₂ : matchingEdge M₂ k₂ = e := by
    exact matchingEdgeIndex_spec M₂ e (Finset.mem_inter.mp he).2
  have hmap₁ : matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard k₁ =
      freeCommonIndex hn (matchingCommonCoordinateOfEdge M₁ M₂ hcard e he) := by
    have hcommon : matchingEdge M₁ k₁ ∈ matchingCommonEdges M₁ M₂ := by
      rw [hedge₁]
      exact he
    unfold matchingCrossingCoordinateMap₁
    simp only [dite_eq_left hcommon]
    simp only [hedge₁]
  have hmap₂ : matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard k₂ =
      freeCommonIndex hn (matchingCommonCoordinateOfEdge M₁ M₂ hcard e he) := by
    have hcommon : matchingEdge M₂ k₂ ∈ matchingCommonEdges M₁ M₂ := by
      rw [hedge₂]
      exact he
    unfold matchingCrossingCoordinateMap₂
    simp only [dite_eq_left hcommon]
    simp only [hedge₂]
  have hk₁_ne₁ : k₁ ≠ matchingCrossingEdgeIndex₁ h := by
    intro hk
    have hedge : e = h.edge₁ := by
      calc
        e = matchingEdge M₁ k₁ := hedge₁.symm
        _ = matchingEdge M₁ (matchingCrossingEdgeIndex₁ h) := by rw [hk]
        _ = h.edge₁ := matchingCrossingEdgeIndex₁_spec h
    exact matchingCrossing_edge₁_not_common h (hedge ▸ he)
  have hk₁_ne₂ : k₁ ≠ matchingCrossingEdgeIndex₂ h := by
    intro hk
    have hedge : e = h.edge₂ := by
      calc
        e = matchingEdge M₁ k₁ := hedge₁.symm
        _ = matchingEdge M₁ (matchingCrossingEdgeIndex₂ h) := by rw [hk]
        _ = h.edge₂ := matchingCrossingEdgeIndex₂_spec h
    exact matchingCrossing_edge₂_not_common h (hedge ▸ he)
  have hk₂_ne₁ : k₂ ≠ matchingCrossingCrossIndex₁ h := by
    intro hk
    have hedge : e = h.cross₁ := by
      calc
        e = matchingEdge M₂ k₂ := hedge₂.symm
        _ = matchingEdge M₂ (matchingCrossingCrossIndex₁ h) := by rw [hk]
        _ = h.cross₁ := matchingCrossingCrossIndex₁_spec h
    exact matchingCrossing_cross₁_not_common h (hedge ▸ he)
  have hk₂_ne₂ : k₂ ≠ matchingCrossingCrossIndex₂ h := by
    intro hk
    have hedge : e = h.cross₂ := by
      calc
        e = matchingEdge M₂ k₂ := hedge₂.symm
        _ = matchingEdge M₂ (matchingCrossingCrossIndex₂ h) := by rw [hk]
        _ = h.cross₂ := matchingCrossingCrossIndex₂_spec h
    exact matchingCrossing_cross₂_not_common h (hedge ▸ he)
  have hflip₁ : matchingCrossingFlip₁ h k₁ = false := by
    simp [matchingCrossingFlip₁, hk₁_ne₁, hk₁_ne₂]
  have hflip₂ : matchingCrossingFlip₂ h k₂ = false := by
    simp [matchingCrossingFlip₂, hk₂_ne₁, hk₂_ne₂]
  have hsame : matchingEdge M₁ k₁ = matchingEdge M₂ k₂ :=
    hedge₁.trans hedge₂.symm
  obtain ⟨hleft, hright⟩ := matching_left_right_eq_of_matchingEdge_eq hsame
  have hbit : matchingCrossingCube₁ hn h hcard z k₁ =
      matchingCrossingCube₂ hn h hcard z k₂ := by
    simp [matchingCrossingCube₁, matchingCrossingCube₂, hflip₁, hflip₂,
      hmap₁, hmap₂]
  change matchingSelectedVertex M₁
      (matchingCrossingCube₁ hn h hcard z) k₁ =
    matchingSelectedVertex M₂
      (matchingCrossingCube₂ hn h hcard z) k₂
  simp [matchingSelectedVertex, hleft, hright, hbit]

lemma matchingCrossingCube₂_cross₁_selected {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) :
    matchingSelectedVertex M₂
        (matchingCrossingCube₂ hn h hcard z)
        (matchingCrossingCrossIndex₁ h) =
      if z (freeSwitchIndex hn) = true then h.firstVertex else h.thirdVertex := by
  have hpair := matchingEdge_eq_pair_endpoints M₂
    (matchingCrossingCrossIndex₁ h) h.firstVertex h.thirdVertex
    (by rw [matchingCrossingCrossIndex₁_spec h, h.cross₁_eq])
  have hidxmap := matchingCrossingCoordinateMap₂_cross₁ hn h hcard
  have hidxflip := matchingCrossingFlip₂_cross₁ h
  rcases hpair with ⟨hla, hrc⟩ | ⟨hlc, hra⟩
  · have hac : h.firstVertex ≠ h.thirdVertex := by
      intro hac
      exact (ne_of_lt (M₂.left_lt_right _)) (hla.trans (hac.trans hrc.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₂, hidxmap, hidxflip,
        hla, hrc, hac, hz]
  · have hca : h.thirdVertex ≠ h.firstVertex := by
      intro hca
      exact (ne_of_lt (M₂.left_lt_right _)) (hlc.trans (hca.trans hra.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₂, hidxmap, hidxflip,
        hlc, hra, hz]

lemma matchingCrossingCube₂_cross₂_selected {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) :
    matchingSelectedVertex M₂
        (matchingCrossingCube₂ hn h hcard z)
        (matchingCrossingCrossIndex₂ h) =
      if z (freeSwitchIndex hn) = true then h.fourthVertex else h.secondVertex := by
  have hpair := matchingEdge_eq_pair_endpoints M₂
    (matchingCrossingCrossIndex₂ h) h.secondVertex h.fourthVertex
    (by rw [matchingCrossingCrossIndex₂_spec h, h.cross₂_eq])
  have hidxmap := matchingCrossingCoordinateMap₂_cross₂ hn h hcard
  have hidxflip := matchingCrossingFlip₂_cross₂ h
  rcases hpair with ⟨hlb, hrd⟩ | ⟨hld, hrb⟩
  · have hbd : h.secondVertex ≠ h.fourthVertex := by
      intro hbd
      exact (ne_of_lt (M₂.left_lt_right _)) (hlb.trans (hbd.trans hrd.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₂, hidxmap, hidxflip,
        hlb, hrd, hz]
  · have hdb : h.fourthVertex ≠ h.secondVertex := by
      intro hdb
      exact (ne_of_lt (M₂.left_lt_right _)) (hld.trans (hdb.trans hrb.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₂, hidxmap, hidxflip,
        hld, hrb, hdb, hz]

lemma matchingCrossing_changedSelectedVertices_eq {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) :
    insert
        (matchingSelectedVertex M₁ (matchingCrossingCube₁ hn h hcard z)
          (matchingCrossingEdgeIndex₁ h))
        (insert
          (matchingSelectedVertex M₁ (matchingCrossingCube₁ hn h hcard z)
            (matchingCrossingEdgeIndex₂ h))
          (∅ : Finset (Fin (2 * n)))) =
      insert
        (matchingSelectedVertex M₂ (matchingCrossingCube₂ hn h hcard z)
          (matchingCrossingCrossIndex₁ h))
        (insert
          (matchingSelectedVertex M₂ (matchingCrossingCube₂ hn h hcard z)
            (matchingCrossingCrossIndex₂ h))
          (∅ : Finset (Fin (2 * n)))) := by
  rw [matchingCrossingCube₁_edge₁_selected,
    matchingCrossingCube₁_edge₂_selected,
    matchingCrossingCube₂_cross₁_selected,
    matchingCrossingCube₂_cross₂_selected]
  cases hz : z (freeSwitchIndex hn) with
  | false =>
    ext x
    simp only [Finset.mem_insert, Finset.notMem_empty,
      Bool.false_eq_true, ↓reduceIte]
    constructor <;> intro hx
    · simpa only [or_false, false_or, or_comm] using hx
    · simpa only [or_false, false_or, or_comm] using hx
  | true =>
    simp

/-- For adjacent perfect matchings `M₁`, `M₂` with a crossing and `n - 2` common edges, the two
matchings give the same slice point when completed at the cube points `matchingCrossingCube₁ z`
and `matchingCrossingCube₂ z` determined by the same `z ∈ {0,1}^(n-1)`. -/
lemma matchingCrossing_matchingCompletion_eq {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) :
    matchingCompletion M₁ (matchingCrossingCube₁ hn h hcard z) =
      matchingCompletion M₂ (matchingCrossingCube₂ hn h hcard z) := by
  apply Subtype.ext
  ext v
  constructor
  · intro hv
    have hv' : v ∈ Finset.univ.image
        (matchingSelectedVertex M₁ (matchingCrossingCube₁ hn h hcard z)) := by
      simpa [matchingCompletion] using hv
    rcases Finset.mem_image.mp hv' with ⟨k, -, rfl⟩
    let e := matchingEdge M₁ k
    have he₁ : e ∈ matchingEdges M₁ := by
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    by_cases he₂ : e ∈ matchingEdges M₂
    · have he : e ∈ matchingCommonEdges M₁ M₂ :=
        Finset.mem_inter.mpr ⟨he₁, he₂⟩
      have hk : k = matchingEdgeIndex M₁ e (Finset.mem_inter.mp he).1 := by
        apply matchingEdge_injective M₁
        calc
          matchingEdge M₁ k = e := rfl
          _ = matchingEdge M₁ (matchingEdgeIndex M₁ e (Finset.mem_inter.mp he).1) :=
            (matchingEdgeIndex_spec M₁ e (Finset.mem_inter.mp he).1).symm
      have hsel := matchingCrossing_common_selected_eq hn h hcard z e he
      rw [hk]
      rw [hsel]
      exact matchingSelectedVertex_mem_matchingCompletion M₂ _ _
    · have hdiff : e ∈ matchingChangedEdges M₁ M₂ :=
        Finset.mem_sdiff.mpr ⟨he₁, he₂⟩
      have hchanged : matchingChangedEdges M₁ M₂ = {h.edge₁, h.edge₂} :=
        finset_eq_pair_of_card_eq_two (matchingChangedEdges_card_of_adjacent hadj)
          h.edge₁_changed h.edge₂_changed h.edge_ne.symm
      rw [hchanged] at hdiff
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
      have hvchanged : matchingSelectedVertex M₁
          (matchingCrossingCube₁ hn h hcard z) k ∈
          ({matchingSelectedVertex M₁ (matchingCrossingCube₁ hn h hcard z)
              (matchingCrossingEdgeIndex₁ h),
            matchingSelectedVertex M₁ (matchingCrossingCube₁ hn h hcard z)
              (matchingCrossingEdgeIndex₂ h)} : Finset (Fin (2 * n))) := by
        rcases hdiff with heq | heq
        · have hk : k = matchingCrossingEdgeIndex₁ h := by
            apply matchingEdge_injective M₁
            calc
              matchingEdge M₁ k = e := rfl
              _ = h.edge₁ := heq
              _ = matchingEdge M₁ (matchingCrossingEdgeIndex₁ h) :=
                (matchingCrossingEdgeIndex₁_spec h).symm
          simp [hk]
        · have hk : k = matchingCrossingEdgeIndex₂ h := by
            apply matchingEdge_injective M₁
            calc
              matchingEdge M₁ k = e := rfl
              _ = h.edge₂ := heq
              _ = matchingEdge M₁ (matchingCrossingEdgeIndex₂ h) :=
                (matchingCrossingEdgeIndex₂_spec h).symm
          simp [hk]
      have hvchanged' : matchingSelectedVertex M₁
          (matchingCrossingCube₁ hn h hcard z) k ∈
          insert
            (matchingSelectedVertex M₁ (matchingCrossingCube₁ hn h hcard z)
              (matchingCrossingEdgeIndex₁ h))
            (insert
              (matchingSelectedVertex M₁ (matchingCrossingCube₁ hn h hcard z)
                (matchingCrossingEdgeIndex₂ h))
              (∅ : Finset (Fin (2 * n)))) := by
        simpa using hvchanged
      rw [matchingCrossing_changedSelectedVertices_eq hn h hcard z] at hvchanged'
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hvchanged'
      rcases hvchanged' with hvchanged | hvchanged
      · rw [hvchanged]
        exact matchingSelectedVertex_mem_matchingCompletion M₂ _ _
      · rw [hvchanged]
        exact matchingSelectedVertex_mem_matchingCompletion M₂ _ _
  · intro hv
    have hv' : v ∈ Finset.univ.image
        (matchingSelectedVertex M₂ (matchingCrossingCube₂ hn h hcard z)) := by
      simpa [matchingCompletion] using hv
    rcases Finset.mem_image.mp hv' with ⟨k, -, rfl⟩
    let e := matchingEdge M₂ k
    have he₂ : e ∈ matchingEdges M₂ := by
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    by_cases he₁ : e ∈ matchingEdges M₁
    · have he : e ∈ matchingCommonEdges M₁ M₂ :=
        Finset.mem_inter.mpr ⟨he₁, he₂⟩
      have hk : k = matchingEdgeIndex M₂ e (Finset.mem_inter.mp he).2 := by
        apply matchingEdge_injective M₂
        calc
          matchingEdge M₂ k = e := rfl
          _ = matchingEdge M₂ (matchingEdgeIndex M₂ e (Finset.mem_inter.mp he).2) :=
            (matchingEdgeIndex_spec M₂ e (Finset.mem_inter.mp he).2).symm
      have hsel := matchingCrossing_common_selected_eq hn h hcard z e he
      rw [hk]
      rw [hsel.symm]
      exact matchingSelectedVertex_mem_matchingCompletion M₁ _ _
    · have hdiff : e ∈ matchingChangedEdges M₂ M₁ :=
        Finset.mem_sdiff.mpr ⟨he₂, he₁⟩
      have hchanged : matchingChangedEdges M₂ M₁ = {h.cross₁, h.cross₂} :=
        finset_eq_pair_of_card_eq_two hadj.2 h.cross₁_changed h.cross₂_changed
          h.cross_ne.symm
      rw [hchanged] at hdiff
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
      have hvchanged : matchingSelectedVertex M₂
          (matchingCrossingCube₂ hn h hcard z) k ∈
          ({matchingSelectedVertex M₂ (matchingCrossingCube₂ hn h hcard z)
              (matchingCrossingCrossIndex₁ h),
            matchingSelectedVertex M₂ (matchingCrossingCube₂ hn h hcard z)
              (matchingCrossingCrossIndex₂ h)} : Finset (Fin (2 * n))) := by
        rcases hdiff with heq | heq
        · have hk : k = matchingCrossingCrossIndex₁ h := by
            apply matchingEdge_injective M₂
            calc
              matchingEdge M₂ k = e := rfl
              _ = h.cross₁ := heq
              _ = matchingEdge M₂ (matchingCrossingCrossIndex₁ h) :=
                (matchingCrossingCrossIndex₁_spec h).symm
          simp [hk]
        · have hk : k = matchingCrossingCrossIndex₂ h := by
            apply matchingEdge_injective M₂
            calc
              matchingEdge M₂ k = e := rfl
              _ = h.cross₂ := heq
              _ = matchingEdge M₂ (matchingCrossingCrossIndex₂ h) :=
                (matchingCrossingCrossIndex₂_spec h).symm
          simp [hk]
      have hvchanged' : matchingSelectedVertex M₂
          (matchingCrossingCube₂ hn h hcard z) k ∈
          insert
            (matchingSelectedVertex M₂ (matchingCrossingCube₂ hn h hcard z)
              (matchingCrossingCrossIndex₁ h))
            (insert
              (matchingSelectedVertex M₂ (matchingCrossingCube₂ hn h hcard z)
                (matchingCrossingCrossIndex₂ h))
              (∅ : Finset (Fin (2 * n)))) := by
        simpa using hvchanged
      rw [← matchingCrossing_changedSelectedVertices_eq hn h hcard z] at hvchanged'
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hvchanged'
      rcases hvchanged' with hvchanged | hvchanged
      · rw [hvchanged]
        exact matchingSelectedVertex_mem_matchingCompletion M₁ _ _
      · rw [hvchanged]
        exact matchingSelectedVertex_mem_matchingCompletion M₁ _ _

end Slice.LowDegreeTest
