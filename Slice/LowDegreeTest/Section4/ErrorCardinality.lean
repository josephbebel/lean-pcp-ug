import Slice.LowDegreeTest.Section4.CubeDistance

/-!
# Embedding the common cube into the matching cubes

The maps from the common cube of two crossing matchings into the two matching cubes are
injective, and their values on the common coordinates are computed. These facts let error sets
on the matching cubes be compared with error sets on the common cube.
-/

namespace Slice.LowDegreeTest

lemma freeCommonIndex_or_freeSwitch {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) :
    (∃ k : Fin (n - 2), freeCommonIndex hn k = j) ∨
      j = freeSwitchIndex hn := by
  by_cases hj : j = freeSwitchIndex hn
  · exact Or.inr hj
  · left
    let k : Fin (n - 2) := ⟨j.1, by
      by_contra hnot
      have hge : n - 2 ≤ j.1 := Nat.le_of_not_gt hnot
      have heq : j.1 = n - 2 := by omega
      apply hj
      apply Fin.ext
      simp [freeSwitchIndex]
      exact heq⟩
    refine ⟨k, ?_⟩
    apply Fin.ext
    rfl

lemma matchingCrossingCoordinateMap₁_common_at {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (_h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (k : Fin (n - 2)) :
    matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard
        (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
          (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)) =
      freeCommonIndex hn k := by
  have hmap := matchingEdgeIndex_spec M₁
    (matchingCommonEdgeAt M₁ M₂ hcard k)
    (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)
  have hcommon : matchingEdge M₁
      (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
        (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)) ∈
      matchingCommonEdges M₁ M₂ := by
    rw [hmap]
    exact matchingCommonEdgeAt_mem M₁ M₂ k hcard
  have hcoord : matchingCommonCoordinateOfEdge M₁ M₂ hcard
      (matchingCommonEdgeAt M₁ M₂ hcard k)
      (matchingCommonEdgeAt_mem M₁ M₂ k hcard) = k := by
    simp [matchingCommonCoordinateOfEdge, matchingCommonEdgeAt]
  simp only [matchingCrossingCoordinateMap₁, dite_eq_left hcommon]
  have hcoord' : matchingCommonCoordinateOfEdge M₁ M₂ hcard
      (matchingEdge M₁ (matchingEdgeIndex M₁
        (matchingCommonEdgeAt M₁ M₂ hcard k)
        (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard))) hcommon = k := by
    simpa only [hmap] using hcoord
  exact congrArg (freeCommonIndex hn) hcoord'

lemma matchingCrossingCoordinateMap₂_common_at {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (_h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (k : Fin (n - 2)) :
    matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard
        (matchingEdgeIndex M₂ (matchingCommonEdgeAt M₁ M₂ hcard k)
          (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard)) =
      freeCommonIndex hn k := by
  have hmap := matchingEdgeIndex_spec M₂
    (matchingCommonEdgeAt M₁ M₂ hcard k)
    (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard)
  have hcommon : matchingEdge M₂
      (matchingEdgeIndex M₂ (matchingCommonEdgeAt M₁ M₂ hcard k)
        (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard)) ∈
      matchingCommonEdges M₁ M₂ := by
    rw [hmap]
    exact matchingCommonEdgeAt_mem M₁ M₂ k hcard
  have hcoord : matchingCommonCoordinateOfEdge M₁ M₂ hcard
      (matchingCommonEdgeAt M₁ M₂ hcard k)
      (matchingCommonEdgeAt_mem M₁ M₂ k hcard) = k := by
    simp [matchingCommonCoordinateOfEdge, matchingCommonEdgeAt]
  simp only [matchingCrossingCoordinateMap₂, dite_eq_left hcommon]
  have hcoord' : matchingCommonCoordinateOfEdge M₁ M₂ hcard
      (matchingEdge M₂ (matchingEdgeIndex M₂
        (matchingCommonEdgeAt M₁ M₂ hcard k)
        (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard))) hcommon = k := by
    simpa only [hmap] using hcoord
  exact congrArg (freeCommonIndex hn) hcoord'

lemma matchingCrossingCube₁_common_at {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (k : Fin (n - 2)) (z : BooleanCube (n - 1)) :
    matchingCrossingCube₁ hn h hcard z
        (matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
          (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)) =
      z (freeCommonIndex hn k) := by
  let i := matchingEdgeIndex M₁ (matchingCommonEdgeAt M₁ M₂ hcard k)
    (matchingCommonEdgeAt_mem_left M₁ M₂ k hcard)
  have hmap : matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard i =
      freeCommonIndex hn k := by
    exact matchingCrossingCoordinateMap₁_common_at hn h hcard k
  have hedge : matchingEdge M₁ i = matchingCommonEdgeAt M₁ M₂ hcard k := by
    exact matchingEdgeIndex_spec M₁ _ _
  have hi₁ : i ≠ matchingCrossingEdgeIndex₁ h := by
    intro heq
    apply matchingCrossing_edge₁_not_common h
    rw [← matchingCrossingEdgeIndex₁_spec h, ← heq, hedge]
    exact matchingCommonEdgeAt_mem M₁ M₂ k hcard
  have hi₂ : i ≠ matchingCrossingEdgeIndex₂ h := by
    intro heq
    apply matchingCrossing_edge₂_not_common h
    rw [← matchingCrossingEdgeIndex₂_spec h, ← heq, hedge]
    exact matchingCommonEdgeAt_mem M₁ M₂ k hcard
  have hflip : matchingCrossingFlip₁ h i = false := by
    simp [matchingCrossingFlip₁, hi₁, hi₂]
  change (if matchingCrossingFlip₁ h i = true then
      !(z (matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard i))
    else z (matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard i)) =
      z (freeCommonIndex hn k)
  rw [hflip, hmap]
  simp

lemma matchingCrossingCube₂_common_at {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (k : Fin (n - 2)) (z : BooleanCube (n - 1)) :
    matchingCrossingCube₂ hn h hcard z
        (matchingEdgeIndex M₂ (matchingCommonEdgeAt M₁ M₂ hcard k)
          (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard)) =
      z (freeCommonIndex hn k) := by
  let i := matchingEdgeIndex M₂ (matchingCommonEdgeAt M₁ M₂ hcard k)
    (matchingCommonEdgeAt_mem_right M₁ M₂ k hcard)
  have hmap : matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard i =
      freeCommonIndex hn k := by
    exact matchingCrossingCoordinateMap₂_common_at hn h hcard k
  have hedge : matchingEdge M₂ i = matchingCommonEdgeAt M₁ M₂ hcard k := by
    exact matchingEdgeIndex_spec M₂ _ _
  have hi₁ : i ≠ matchingCrossingCrossIndex₁ h := by
    intro heq
    apply matchingCrossing_cross₁_not_common h
    rw [← matchingCrossingCrossIndex₁_spec h, ← heq, hedge]
    exact matchingCommonEdgeAt_mem M₁ M₂ k hcard
  have hi₂ : i ≠ matchingCrossingCrossIndex₂ h := by
    intro heq
    apply matchingCrossing_cross₂_not_common h
    rw [← matchingCrossingCrossIndex₂_spec h, ← heq, hedge]
    exact matchingCommonEdgeAt_mem M₁ M₂ k hcard
  have hflip : matchingCrossingFlip₂ h i = false := by
    simp [matchingCrossingFlip₂, hi₁, hi₂]
  change (if matchingCrossingFlip₂ h i = true then
      !(z (matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard i))
    else z (matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard i)) =
      z (freeCommonIndex hn k)
  rw [hflip, hmap]
  simp

lemma matchingCrossingCube₁_injective {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    Function.Injective (matchingCrossingCube₁ hn h hcard) := by
  intro z₁ z₂ heq
  funext j
  rcases freeCommonIndex_or_freeSwitch hn j with ⟨k, hkj⟩ | hj
  · have hz : z₁ (freeCommonIndex hn k) = z₂ (freeCommonIndex hn k) := by
      rw [← matchingCrossingCube₁_common_at hn h hcard k z₁,
        ← matchingCrossingCube₁_common_at hn h hcard k z₂]
      exact congrFun heq _
    simpa [hkj] using hz
  · rw [hj]
    have hi := congrFun heq (matchingCrossingEdgeIndex₁ h)
    have hmap := matchingCrossingCoordinateMap₁_edge₁ hn h hcard
    cases hf : matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₁ h) with
    | false =>
        simpa [matchingCrossingCube₁, hmap, hf] using hi
    | true =>
        simpa [matchingCrossingCube₁, hmap, hf] using hi

lemma matchingCrossingCube₂_injective {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    Function.Injective (matchingCrossingCube₂ hn h hcard) := by
  intro z₁ z₂ heq
  funext j
  rcases freeCommonIndex_or_freeSwitch hn j with ⟨k, hkj⟩ | hj
  · have hz : z₁ (freeCommonIndex hn k) = z₂ (freeCommonIndex hn k) := by
      rw [← matchingCrossingCube₂_common_at hn h hcard k z₁,
        ← matchingCrossingCube₂_common_at hn h hcard k z₂]
      exact congrFun heq _
    simpa [hkj] using hz
  · rw [hj]
    have hi := congrFun heq (matchingCrossingCrossIndex₁ h)
    have hmap := matchingCrossingCoordinateMap₂_cross₁ hn h hcard
    cases hf : matchingCrossingFlip₂ h (matchingCrossingCrossIndex₁ h) with
    | false =>
        simpa [matchingCrossingCube₂, hmap, hf] using hi
    | true =>
        simpa [matchingCrossingCube₂, hmap, hf] using hi

lemma flattenBooleanCube_injective {n₁ n₂ : ℕ} :
    Function.Injective
      (fun y : BooleanCube n₁ × BooleanCube n₂ =>
        flattenBooleanCube y.1 y.2) := by
  intro y₁ y₂ heq
  apply Prod.ext
  · funext i
    have hi := congrFun heq (finSumFinEquiv (Sum.inl i))
    simpa [flattenBooleanCube] using hi
  · funext j
    have hj := congrFun heq (finSumFinEquiv (Sum.inr j))
    simpa [flattenBooleanCube] using hj

lemma matchingCrossingCommonEmbedding₁_injective {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    Function.Injective (fun y : BooleanCube n₁ × BooleanCube (n₀ - 1) =>
      (y.1, matchingCrossingCube₁ hn h hcard y.2)) := by
  intro y₁ y₂ heq
  change (y₁.1, matchingCrossingCube₁ hn h hcard y₁.2) =
    (y₂.1, matchingCrossingCube₁ hn h hcard y₂.2) at heq
  apply Prod.ext
  · simpa using congrArg (fun q : BooleanCube n₁ × BooleanCube n₀ => q.1) heq
  · apply matchingCrossingCube₁_injective hn h hcard
    exact congrArg (fun q : BooleanCube n₁ × BooleanCube n₀ => q.2) heq

lemma matchingCrossingCommonEmbedding₂_injective {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    Function.Injective (fun y : BooleanCube n₁ × BooleanCube (n₀ - 1) =>
      (y.1, matchingCrossingCube₂ hn h hcard y.2)) := by
  intro y₁ y₂ heq
  change (y₁.1, matchingCrossingCube₂ hn h hcard y₁.2) =
    (y₂.1, matchingCrossingCube₂ hn h hcard y₂.2) at heq
  apply Prod.ext
  · simpa using congrArg (fun q : BooleanCube n₁ × BooleanCube n₀ => q.1) heq
  · apply matchingCrossingCube₂_injective hn h hcard
    exact congrArg (fun q : BooleanCube n₁ × BooleanCube n₀ => q.2) heq

end Slice.LowDegreeTest
