import Slice.LowDegreeTest.BooleanCube.Affine
import Slice.LowDegreeTest.Matching.Coordinates

/-!
# The common cube of two crossing matchings

For two crossing matchings, both matching cubes `{0,1}^n` are parametrized by one cube
`{0,1}^(n-1)` (`matchingCrossingCube₁`, `matchingCrossingCube₂`): the common edges share their
coordinates and the four changed edges use one switch coordinate. The file defines these
coordinate maps and cube points and records which vertices they select.
-/

namespace Slice.LowDegreeTest

lemma two_le_of_matchingAdjacent {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂) :
    2 ≤ n := by
  have hle : (matchingEdges M₁ \ matchingEdges M₂).card ≤
      (matchingEdges M₁).card :=
    Finset.card_le_card Finset.sdiff_subset
  rw [h.1, matchingEdges_card M₁] at hle
  omega

/-- The coordinate of `{0,1}^(n-1)` assigned to the `k`-th common edge: `k` itself. -/
noncomputable def freeCommonIndex {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 2)) : Fin (n - 1) :=
  ⟨k, by omega⟩

/-- The switch coordinate `n - 2` of `{0,1}^(n-1)`, shared by the four changed edges. -/
noncomputable def freeSwitchIndex {n : ℕ} (hn : 2 ≤ n) : Fin (n - 1) :=
  ⟨n - 2, by omega⟩

/-- The position of a common edge `e` of `M₁` and `M₂` in the enumeration of the common edges;
the inverse of `matchingCommonEdgeAt`. -/
noncomputable def matchingCommonCoordinateOfEdge {n : ℕ}
    (M₁ M₂ : PerfectMatching n)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (e : Finset (Fin (2 * n)))
    (he : e ∈ matchingCommonEdges M₁ M₂) : Fin (n - 2) :=
  Fin.cast hcard ((matchingCommonEdges M₁ M₂).equivFin ⟨e, he⟩)

lemma matchingCommonEdgeAt_coordinateOfEdge {n : ℕ}
    (M₁ M₂ : PerfectMatching n)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (e : Finset (Fin (2 * n)))
    (he : e ∈ matchingCommonEdges M₁ M₂) :
    matchingCommonEdgeAt M₁ M₂ hcard
        (matchingCommonCoordinateOfEdge M₁ M₂ hcard e he) = e := by
  unfold matchingCommonEdgeAt matchingCommonCoordinateOfEdge
  simp

/-- The index in `M₁` of the first changed edge `h.edge₁` of the crossing. -/
noncomputable def matchingCrossingEdgeIndex₁ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) : Fin n :=
  matchingEdgeIndex M₁ h.edge₁
    ((Finset.mem_sdiff.mp (by
      simpa [matchingChangedEdges] using h.edge₁_changed)).1)

/-- The index in `M₁` of the second changed edge `h.edge₂` of the crossing. -/
noncomputable def matchingCrossingEdgeIndex₂ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) : Fin n :=
  matchingEdgeIndex M₁ h.edge₂
    ((Finset.mem_sdiff.mp (by
      simpa [matchingChangedEdges] using h.edge₂_changed)).1)

/-- The index in `M₂` of the first new edge `h.cross₁` of the crossing. -/
noncomputable def matchingCrossingCrossIndex₁ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) : Fin n :=
  matchingEdgeIndex M₂ h.cross₁
    ((Finset.mem_sdiff.mp (by
      simpa [matchingChangedEdges] using h.cross₁_changed)).1)

/-- The index in `M₂` of the second new edge `h.cross₂` of the crossing. -/
noncomputable def matchingCrossingCrossIndex₂ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) : Fin n :=
  matchingEdgeIndex M₂ h.cross₂
    ((Finset.mem_sdiff.mp (by
      simpa [matchingChangedEdges] using h.cross₂_changed)).1)

lemma matchingCrossingEdgeIndex₁_spec {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingEdge M₁ (matchingCrossingEdgeIndex₁ h) = h.edge₁ := by
  exact matchingEdgeIndex_spec M₁ h.edge₁ _

lemma matchingCrossingEdgeIndex₂_spec {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingEdge M₁ (matchingCrossingEdgeIndex₂ h) = h.edge₂ := by
  exact matchingEdgeIndex_spec M₁ h.edge₂ _

lemma matchingCrossingCrossIndex₁_spec {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingEdge M₂ (matchingCrossingCrossIndex₁ h) = h.cross₁ := by
  exact matchingEdgeIndex_spec M₂ h.cross₁ _

lemma matchingCrossingCrossIndex₂_spec {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingEdge M₂ (matchingCrossingCrossIndex₂ h) = h.cross₂ := by
  exact matchingEdgeIndex_spec M₂ h.cross₂ _

/-- The coordinate of `{0,1}^(n-1)` read by the `k`-th edge of `M₁`: its common-edge coordinate
if the edge is shared with `M₂`, and the switch coordinate otherwise. -/
noncomputable def matchingCrossingCoordinateMap₁ {n : ℕ}
    (hn : 2 ≤ n) (M₁ M₂ : PerfectMatching n)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    Fin n → Fin (n - 1) := fun k =>
  if hk : matchingEdge M₁ k ∈ matchingCommonEdges M₁ M₂ then
    freeCommonIndex hn
      (matchingCommonCoordinateOfEdge M₁ M₂ hcard (matchingEdge M₁ k) hk)
  else
    freeSwitchIndex hn

/-- The coordinate of `{0,1}^(n-1)` read by the `k`-th edge of `M₂`: its common-edge coordinate
if the edge is shared with `M₁`, and the switch coordinate otherwise. -/
noncomputable def matchingCrossingCoordinateMap₂ {n : ℕ}
    (hn : 2 ≤ n) (M₁ M₂ : PerfectMatching n)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    Fin n → Fin (n - 1) := fun k =>
  if hk : matchingEdge M₂ k ∈ matchingCommonEdges M₁ M₂ then
    freeCommonIndex hn
      (matchingCommonCoordinateOfEdge M₁ M₂ hcard (matchingEdge M₂ k) hk)
  else
    freeSwitchIndex hn

/-- The edges of `M₁` whose coordinate is negated in `matchingCrossingCube₁`. The flips on the two
changed edges are chosen so that the switch coordinate `true` selects `firstVertex` and
`fourthVertex`, and `false` selects `secondVertex` and `thirdVertex`. -/
noncomputable def matchingCrossingFlip₁ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) : Fin n → Bool :=
  fun k =>
    if k = matchingCrossingEdgeIndex₁ h then
      decide (M₁.left k = h.secondVertex)
    else if k = matchingCrossingEdgeIndex₂ h then
      decide (M₁.left k = h.thirdVertex)
    else
      false

/-- The edges of `M₂` whose coordinate is negated in `matchingCrossingCube₂`, chosen as in
`matchingCrossingFlip₁` so that the switch coordinate selects the same four vertices. -/
noncomputable def matchingCrossingFlip₂ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) : Fin n → Bool :=
  fun k =>
    if k = matchingCrossingCrossIndex₁ h then
      decide (M₂.left k = h.thirdVertex)
    else if k = matchingCrossingCrossIndex₂ h then
      decide (M₂.left k = h.secondVertex)
    else
      false

lemma matchingCrossingEdgeIndices_ne {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingCrossingEdgeIndex₁ h ≠ matchingCrossingEdgeIndex₂ h := by
  intro heq
  apply h.edge_ne
  rw [← matchingCrossingEdgeIndex₁_spec h, heq,
    matchingCrossingEdgeIndex₂_spec h]

lemma matchingCrossingCrossIndices_ne {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingCrossingCrossIndex₁ h ≠ matchingCrossingCrossIndex₂ h := by
  intro heq
  apply h.cross_ne
  rw [← matchingCrossingCrossIndex₁_spec h, heq,
    matchingCrossingCrossIndex₂_spec h]

lemma matchingCrossing_edge₁_not_common {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    h.edge₁ ∉ matchingCommonEdges M₁ M₂ := by
  intro he
  exact (Finset.mem_sdiff.mp (by
    simpa [matchingChangedEdges] using h.edge₁_changed)).2
      (Finset.mem_inter.mp he).2

lemma matchingCrossing_edge₂_not_common {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    h.edge₂ ∉ matchingCommonEdges M₁ M₂ := by
  intro he
  exact (Finset.mem_sdiff.mp (by
    simpa [matchingChangedEdges] using h.edge₂_changed)).2
      (Finset.mem_inter.mp he).2

lemma matchingCrossing_cross₁_not_common {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    h.cross₁ ∉ matchingCommonEdges M₁ M₂ := by
  intro he
  exact (Finset.mem_sdiff.mp (by
    simpa [matchingChangedEdges] using h.cross₁_changed)).2
      (Finset.mem_inter.mp he).1

lemma matchingCrossing_cross₂_not_common {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    h.cross₂ ∉ matchingCommonEdges M₁ M₂ := by
  intro he
  exact (Finset.mem_sdiff.mp (by
    simpa [matchingChangedEdges] using h.cross₂_changed)).2
      (Finset.mem_inter.mp he).1

lemma matchingCrossingCoordinateMap₁_edge₁ {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard
        (matchingCrossingEdgeIndex₁ h) = freeSwitchIndex hn := by
  have hnot : matchingEdge M₁ (matchingCrossingEdgeIndex₁ h) ∉
      matchingCommonEdges M₁ M₂ := by
    simpa [matchingCrossingEdgeIndex₁_spec h] using
      matchingCrossing_edge₁_not_common h
  simp [matchingCrossingCoordinateMap₁, hnot]

lemma matchingCrossingCoordinateMap₁_edge₂ {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard
        (matchingCrossingEdgeIndex₂ h) = freeSwitchIndex hn := by
  have hnot : matchingEdge M₁ (matchingCrossingEdgeIndex₂ h) ∉
      matchingCommonEdges M₁ M₂ := by
    simpa [matchingCrossingEdgeIndex₂_spec h] using
      matchingCrossing_edge₂_not_common h
  simp [matchingCrossingCoordinateMap₁, hnot]

lemma matchingCrossingCoordinateMap₂_cross₁ {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard
        (matchingCrossingCrossIndex₁ h) = freeSwitchIndex hn := by
  have hnot : matchingEdge M₂ (matchingCrossingCrossIndex₁ h) ∉
      matchingCommonEdges M₁ M₂ := by
    simpa [matchingCrossingCrossIndex₁_spec h] using
      matchingCrossing_cross₁_not_common h
  simp [matchingCrossingCoordinateMap₂, hnot]

lemma matchingCrossingCoordinateMap₂_cross₂ {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2) :
    matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard
        (matchingCrossingCrossIndex₂ h) = freeSwitchIndex hn := by
  have hnot : matchingEdge M₂ (matchingCrossingCrossIndex₂ h) ∉
      matchingCommonEdges M₁ M₂ := by
    simpa [matchingCrossingCrossIndex₂_spec h] using
      matchingCrossing_cross₂_not_common h
  simp [matchingCrossingCoordinateMap₂, hnot]

lemma matchingCrossingFlip₁_edge₁ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₁ h) =
      decide (M₁.left (matchingCrossingEdgeIndex₁ h) = h.secondVertex) := by
  simp [matchingCrossingFlip₁]

lemma matchingCrossingFlip₁_edge₂ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₂ h) =
      decide (M₁.left (matchingCrossingEdgeIndex₂ h) = h.thirdVertex) := by
  simp [matchingCrossingFlip₁, (matchingCrossingEdgeIndices_ne h).symm]

lemma matchingCrossingFlip₂_cross₁ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingCrossingFlip₂ h (matchingCrossingCrossIndex₁ h) =
      decide (M₂.left (matchingCrossingCrossIndex₁ h) = h.thirdVertex) := by
  simp [matchingCrossingFlip₂]

lemma matchingCrossingFlip₂_cross₂ {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : MatchingCrossing M₁ M₂) :
    matchingCrossingFlip₂ h (matchingCrossingCrossIndex₂ h) =
      decide (M₂.left (matchingCrossingCrossIndex₂ h) = h.secondVertex) := by
  simp [matchingCrossingFlip₂, (matchingCrossingCrossIndices_ne h).symm]

lemma matchingEdge_eq_pair_endpoints {n : ℕ} (M : PerfectMatching n)
    (k : Fin n) (a b : Fin (2 * n))
    (heq : matchingEdge M k = {a, b}) :
    (M.left k = a ∧ M.right k = b) ∨
      (M.left k = b ∧ M.right k = a) := by
  have hleft : M.left k = a ∨ M.left k = b := by
    have : M.left k ∈ matchingEdge M k := by simp [matchingEdge]
    rw [heq] at this
    simpa [eq_comm] using this
  have hright : M.right k = a ∨ M.right k = b := by
    have : M.right k ∈ matchingEdge M k := by simp [matchingEdge]
    rw [heq] at this
    simpa [eq_comm] using this
  have hne : M.left k ≠ M.right k := ne_of_lt (M.left_lt_right k)
  rcases hleft with hla | hlb
  · rcases hright with hra | hrb
    · exact False.elim (hne (hla.trans hra.symm))
    · exact Or.inl ⟨hla, hrb⟩
  · rcases hright with hra | hrb
    · exact Or.inr ⟨hlb, hra⟩
    · exact False.elim (hne (hlb.trans hrb.symm))

/-- The point of the `M₁`-cube `{0,1}^n` determined by `z ∈ {0,1}^(n-1)`: the `k`-th edge reads
the coordinate `matchingCrossingCoordinateMap₁ k` of `z`, negated where `matchingCrossingFlip₁`
is `true`. -/
noncomputable def matchingCrossingCube₁ {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) : BooleanCube n :=
  fun k =>
    if matchingCrossingFlip₁ h k = true then
      !(z (matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard k))
    else
      z (matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard k)

/-- The point of the `M₂`-cube `{0,1}^n` determined by `z ∈ {0,1}^(n-1)`, defined as
`matchingCrossingCube₁` with the maps of `M₂`. -/
noncomputable def matchingCrossingCube₂ {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) : BooleanCube n :=
  fun k =>
    if matchingCrossingFlip₂ h k = true then
      !(z (matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard k))
    else
      z (matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard k)

/-- On the first changed edge, `matchingCrossingCube₁` selects `firstVertex` when the switch
coordinate is `true` and `secondVertex` otherwise. -/
lemma matchingCrossingCube₁_edge₁_selected {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) :
    matchingSelectedVertex M₁
        (matchingCrossingCube₁ hn h hcard z)
        (matchingCrossingEdgeIndex₁ h) =
      if z (freeSwitchIndex hn) = true then h.firstVertex else h.secondVertex := by
  have hpair := matchingEdge_eq_pair_endpoints M₁
    (matchingCrossingEdgeIndex₁ h) h.firstVertex h.secondVertex
    (by rw [matchingCrossingEdgeIndex₁_spec h, h.edge₁_eq])
  have hidxmap := matchingCrossingCoordinateMap₁_edge₁ hn h hcard
  have hidxflip := matchingCrossingFlip₁_edge₁ h
  rcases hpair with ⟨hla, hrb⟩ | ⟨hlb, hra⟩
  · have hab : h.firstVertex ≠ h.secondVertex := by
      intro hab
      exact (ne_of_lt (M₁.left_lt_right _)) (hla.trans (hab.trans hrb.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₁, hidxmap, hidxflip,
        hla, hrb, hab, hz]
  · have hba : h.secondVertex ≠ h.firstVertex := by
      intro hba
      exact (ne_of_lt (M₁.left_lt_right _)) (hlb.trans (hba.trans hra.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₁, hidxmap, hidxflip,
        hlb, hra, hz]

/-- On the second changed edge, `matchingCrossingCube₁` selects `fourthVertex` when the switch
coordinate is `true` and `thirdVertex` otherwise. -/
lemma matchingCrossingCube₁_edge₂_selected {n : ℕ}
    (hn : 2 ≤ n) {M₁ M₂ : PerfectMatching n}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n - 2)
    (z : BooleanCube (n - 1)) :
    matchingSelectedVertex M₁
        (matchingCrossingCube₁ hn h hcard z)
        (matchingCrossingEdgeIndex₂ h) =
      if z (freeSwitchIndex hn) = true then h.fourthVertex else h.thirdVertex := by
  have hpair := matchingEdge_eq_pair_endpoints M₁
    (matchingCrossingEdgeIndex₂ h) h.thirdVertex h.fourthVertex
    (by rw [matchingCrossingEdgeIndex₂_spec h, h.edge₂_eq])
  have hidxmap := matchingCrossingCoordinateMap₁_edge₂ hn h hcard
  have hidxflip := matchingCrossingFlip₁_edge₂ h
  rcases hpair with ⟨hlc, hrd⟩ | ⟨hld, hrc⟩
  · have hcd : h.thirdVertex ≠ h.fourthVertex := by
      intro hcd
      exact (ne_of_lt (M₁.left_lt_right _)) (hlc.trans (hcd.trans hrd.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₁, hidxmap, hidxflip,
        hlc, hrd, hz]
  · have hdc : h.fourthVertex ≠ h.thirdVertex := by
      intro hdc
      exact (ne_of_lt (M₁.left_lt_right _)) (hld.trans (hdc.trans hrc.symm))
    cases hz : z (freeSwitchIndex hn) <;>
      simp [matchingSelectedVertex, matchingCrossingCube₁, hidxmap, hidxflip,
        hld, hrc, hdc, hz]

end Slice.LowDegreeTest
