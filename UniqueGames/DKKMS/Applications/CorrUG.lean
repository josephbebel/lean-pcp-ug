import UniqueGames.DKKMS.MainResult.Weighted
import UniqueGames.DKKMS.Applications.WeightedSquare

/-!
# The weighted form of the Unique Games corollary

The corollary to the main theorem of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof
of the 2-to-1 Games Conjecture?*, Section 1.5: for every `ε > 0`, Gap-3Lin reduces to
distinguishing Unique Games instances of value at least `1/2` from those of value at most `ε`.
Here it is proved for weighted games (`weightedCorollaryUG`, `weightedCorollaryUG_holds`).

The proof composes the weighted reduction of the main theorem (`weightedMainResult`, the proof
of Section 5.3) with the conversion of Appendix A.1: squaring the `2`-to-`1` game over the common
left alphabet, splitting each constraint into two matchings, and padding
(`paddedSquareGame`). The abstract edge index is kept until the final reindexing by `Fin`, so the
two matching copies of an edge are never merged by deduplicating endpoints.
-/

noncomputable section

namespace UniqueGames.DKKMS.WeightedUnique

open Classical
open WeightedTwoToOneSquare

/-- The abstract edge type after squaring, splitting into two matchings, and padding. -/
abbrev ConvertedEdge (G : WeightedBundledGame) :=
  (SquareEdge G.game × Fin 2) ⊕ Unit

/-- The weighted Unique Game obtained from a `2`-to-`1` game by squaring, splitting into two
matchings, and padding, before reindexing by `Fin`. -/
abbrev convertedRawGame (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) :=
  paddedSquareGame G.game hG δ hδ

/-- The converted game of `convertedRawGame`, as a `WeightedBundledGame` with `Fin`-indexed
vertices and edges. -/
def convertedBundled (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) : WeightedBundledGame where
  nA := Fintype.card (Option (Fin G.nA))
  nB := Fintype.card (Option (Fin G.nA))
  sA := G.sA
  sB := G.sA
  nE := Fintype.card (ConvertedEdge G)
  game := (convertedRawGame G hG δ hδ).reindexVertices
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (ConvertedEdge G)).symm

/-- The assignment of the reindexed converted game corresponding to one of the raw converted
game. -/
def toConvertedAssignment (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (c : (convertedRawGame G hG δ hδ).Assignment) :
    (convertedBundled G hG δ hδ).game.Assignment :=
  WeightedGame.toReindexAssignment
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (ConvertedEdge G)).symm c

/-- The assignment of the raw converted game corresponding to one of the reindexed converted
game. -/
def ofConvertedAssignment (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (c : (convertedBundled G hG δ hδ).game.Assignment) :
    (convertedRawGame G hG δ hδ).Assignment :=
  WeightedGame.ofReindexAssignment
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (ConvertedEdge G)).symm c

theorem value_toConvertedAssignment (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (c : (convertedRawGame G hG δ hδ).Assignment) :
    (convertedBundled G hG δ hδ).game.value (toConvertedAssignment G hG δ hδ c) =
      (convertedRawGame G hG δ hδ).value c := by
  exact WeightedGame.value_reindexVertices (convertedRawGame G hG δ hδ)
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (ConvertedEdge G)).symm c _
    (fun e => WeightedGame.satisfies_toReindexAssignment _ _ _ _ e)

theorem value_ofConvertedAssignment (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (c : (convertedBundled G hG δ hδ).game.Assignment) :
    (convertedRawGame G hG δ hδ).value (ofConvertedAssignment G hG δ hδ c) =
      (convertedBundled G hG δ hδ).game.value c := by
  exact (WeightedGame.value_reindexVertices (convertedRawGame G hG δ hδ)
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (Option (Fin G.nA))).symm
    (Fintype.equivFin (ConvertedEdge G)).symm
    (ofConvertedAssignment G hG δ hδ c) c
    (fun e => (WeightedGame.satisfies_ofReindexAssignment _ _ _ c e).symm)).symm

theorem convertedBundled_isUniqueGame (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) : (convertedBundled G hG δ hδ).IsUniqueGame :=
  WeightedGame.isDTo1_reindexVertices _ _ _
    (paddedSquareGame_isUniqueGame G.game hG δ hδ)

theorem convertedBundled_yes (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (hy : G.Yes (1 - δ)) :
    (convertedBundled G hG δ hδ).Yes (1 / 2) := by
  obtain ⟨c, hc⟩ := hy
  obtain ⟨c', hc'⟩ := paddedSquareGame_completeness G.game hG δ hδ c hc
  exact ⟨toConvertedAssignment G hG δ hδ c', by
    rw [value_toConvertedAssignment]
    exact hc'⟩

theorem convertedBundled_no (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (hn : G.No δ) :
    (convertedBundled G hG δ hδ).No (6 * δ) := by
  intro c
  rw [← value_ofConvertedAssignment G hG δ hδ c]
  exact paddedSquareGame_soundness G.game hG δ hδ hn (ofConvertedAssignment G hG δ hδ c)

/-- The conversion to a Unique Game, extended to all games: a `2`-to-`1` game goes to
`convertedBundled`, any other game to `trivialWeightedBundledGame`. -/
def uniqueReduction (δ : ℝ) (hδ : 0 ≤ δ) (G : WeightedBundledGame) :
    WeightedBundledGame :=
  if hG : G.IsDTo1 2 then convertedBundled G hG δ hδ else trivialWeightedBundledGame

/-- The weighted `2`-to-`1`-to-Unique gap reduction at source soundness `δ ≥ 0`: `2`-to-`1`
games with left alphabet `sA`, value at least `1 - δ` and `AlmostPerfect δ` go to Unique Games
with the same left alphabet and value at least `1/2`, and those of value at most `δ` go to Unique
Games of value at most `6δ`. -/
theorem twoToOneToUniqueReduction (sA : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    GapReduces
      (fun G : WeightedBundledGame =>
        G.sA = sA ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.No δ)
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No (6 * δ)) := by
  refine ⟨uniqueReduction δ hδ, ?_, ?_⟩
  · rintro G ⟨hsA, hG, _, hy⟩
    simp only [uniqueReduction, dite_eq_left hG]
    exact ⟨hsA, convertedBundled_isUniqueGame G hG δ hδ,
      convertedBundled_yes G hG δ hδ hy⟩
  · rintro G ⟨hsA, hG, hn⟩
    simp only [uniqueReduction, dite_eq_left hG]
    exact ⟨hsA, convertedBundled_isUniqueGame G hG δ hδ,
      convertedBundled_no G hG δ hδ hn⟩

/-- The weighted form of the Unique Games corollary of DKKMS at Gap-3Lin soundness `s`: for every
`ε > 0` there are `ε₀ > 0` and an alphabet size `sA` such that Gap-3Lin with completeness
`1 - ε₀` and soundness `s` reduces to Unique Games with left alphabet `sA`, distinguishing value
at least `1/2` from value at most `ε`. -/
def WeightedUGHalfStatementAt (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
    GapReduces (Gap3LinYes ε₀) (Gap3LinNo s)
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε)

/-- **The Unique Games corollary of DKKMS, weighted form.**  For every Gap-3Lin soundness
`s < 1`, `WeightedUGHalfStatementAt s` holds: compose `weightedMainResult` at `δ = ε/6` with
`twoToOneToUniqueReduction`. -/
theorem weightedCorollaryUG (s : ℝ) (hs1 : s < 1) : WeightedUGHalfStatementAt s := by
  intro ε hε
  let δ := ε / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨ε₀, hε₀, sA, hmain⟩ := weightedMainResult s hs1 δ hδ
  refine ⟨ε₀, hε₀, sA, ?_⟩
  have hconvert := twoToOneToUniqueReduction sA δ hδ.le
  have h6 : 6 * δ = ε := by dsimp [δ]; ring
  simpa only [h6] using hmain.trans hconvert

/-- The weighted Unique Games corollary of DKKMS for some Gap-3Lin soundness `s ∈ [1/2, 1)`. -/
def WeightedUGHalfStatement : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ WeightedUGHalfStatementAt s

/-- **The weighted Unique Games corollary of DKKMS** holds, with Gap-3Lin soundness `s = 1/2`. -/
theorem weightedCorollaryUG_holds : WeightedUGHalfStatement :=
  ⟨1 / 2, le_refl _, by norm_num, weightedCorollaryUG _ (by norm_num)⟩

end UniqueGames.DKKMS.WeightedUnique
