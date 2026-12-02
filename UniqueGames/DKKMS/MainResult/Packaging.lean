import UniqueGames.DKKMS.MainResult.Section53
import UniqueGames.DKKMS.Reduction.Alphabet
import UniqueGames.DKKMS.Weighted.Bundled

/-!
# `G_folded` as a `WeightedBundledGame`

The last structural step of the reduction of Dinur–Khot–Kindler–Minzer–Safra (DKKMS):
`foldedGame` has abstract vertices (a quotient `Ã` and a `BVertex`) and dependent alphabets (a
linear function on each vertex's own subspace), while the main theorem (`MainResultStatement`,
Section 1.2 of the paper) is stated for games with vertices `Fin nA`/`Fin nB` and alphabets
`Fin sA`/`Fin sB`.  `foldedBundled` is `G_folded` reindexed in this form.

The reindexing has two steps:

* `UniqueGames.DKKMS.Reduction.Alphabet` identifies the alphabets (`foldedAlphabetEquiv` at
  dimension `ℓ`, `bAlphabetEquiv` at `ℓ-1`) and the `B` vertices, and
  `foldedVertexEquivFin` (in `UniqueGames.DKKMS.MainResult.Section53`) the `A` vertices;
* `WeightedGame.constAlphabet` and then `WeightedGame.reindexVertices` transport the game along
  them, in that order (`UniqueGames.DKKMS.Weighted.Game` explains why the order is forced).

Assignments move both ways with the value unchanged, which is what the two halves of the gap
need: completeness pushes an assignment forward to exhibit a large value (`foldedBundled_yes`),
soundness pulls one back to contradict the NO promise (`foldedBundled_no`).  The vertex-removal
clause transfers as `foldedBundled_almostPerfect`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Classical in
/-- **`G_folded`, reindexed.**  The alphabets become `Fin (2^ℓ)` and `Fin (2^{ℓ-1})`, and the
vertices and the edge index become `Fin` of their cardinalities. -/
def foldedBundled (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    WeightedBundledGame where
  nA := Nat.card (FoldedVertex hthin k ell)
  nB := Nat.card (BVertex ι ell)
  sA := 2 ^ ell
  sB := 2 ^ (ell - 1)
  nE := Fintype.card (GoodEdge inst ell k)
  game :=
    ((foldedGame hthin β h0 h1 hne hell hlk).constAlphabet
        (fun c => foldedAlphabetEquiv c) (fun b => bAlphabetEquiv b)).reindexVertices
      foldedVertexEquivFin.symm bVertexEquivFin.symm (Fintype.equivFin _).symm

open Classical in
@[simp] theorem foldedBundled_game (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    (foldedBundled hthin h0 h1 hne hell hlk).game
      = ((foldedGame hthin β h0 h1 hne hell hlk).constAlphabet
          (fun c => foldedAlphabetEquiv c) (fun b => bAlphabetEquiv b)).reindexVertices
        foldedVertexEquivFin.symm bVertexEquivFin.symm (Fintype.equivFin _).symm :=
  rfl

open Classical in
/-- An assignment of `G_folded`, pushed forward to the reindexed game. -/
def toBundledAssignment (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (c : (foldedGame hthin β h0 h1 hne hell hlk).Assignment) :
    (foldedBundled hthin h0 h1 hne hell hlk).game.Assignment :=
  WeightedGame.toReindexAssignment _ _ _
    (WeightedGame.toConstAssignment _ _ c)

open Classical in
/-- An assignment of the reindexed game, pulled back to `G_folded`. -/
def ofBundledAssignment (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (c : (foldedBundled hthin h0 h1 hne hell hlk).game.Assignment) :
    (foldedGame hthin β h0 h1 hne hell hlk).Assignment :=
  WeightedGame.ofConstAssignment _ _
    (WeightedGame.ofReindexAssignment _ _ _ c)

open Classical in
/-- **Reindexing preserves the value, forwards.** -/
theorem value_toBundledAssignment (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (c : (foldedGame hthin β h0 h1 hne hell hlk).Assignment) :
    (foldedBundled hthin h0 h1 hne hell hlk).game.value
        (toBundledAssignment hthin h0 h1 hne hell hlk c)
      = (foldedGame hthin β h0 h1 hne hell hlk).value c := by
  classical
  exact (WeightedGame.value_reindexVertices
      ((foldedGame hthin β h0 h1 hne hell hlk).constAlphabet
        (fun c => foldedAlphabetEquiv c) (fun b => bAlphabetEquiv b))
      foldedVertexEquivFin.symm bVertexEquivFin.symm (Fintype.equivFin _).symm
      (WeightedGame.toConstAssignment _ _ c) _
      (fun e' => WeightedGame.satisfies_toReindexAssignment _ _ _ _ e')).trans
    (WeightedGame.value_toConstAssignment _ _ _ c)

open Classical in
/-- **Reindexing preserves the value, backwards.** -/
theorem value_ofBundledAssignment (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (c : (foldedBundled hthin h0 h1 hne hell hlk).game.Assignment) :
    (foldedGame hthin β h0 h1 hne hell hlk).value
        (ofBundledAssignment hthin h0 h1 hne hell hlk c)
      = (foldedBundled hthin h0 h1 hne hell hlk).game.value c := by
  classical
  exact (WeightedGame.value_ofConstAssignment _ _ _ _).trans
    (WeightedGame.value_reindexVertices
      ((foldedGame hthin β h0 h1 hne hell hlk).constAlphabet
        (fun c => foldedAlphabetEquiv c) (fun b => bAlphabetEquiv b))
      foldedVertexEquivFin.symm bVertexEquivFin.symm (Fintype.equivFin _).symm
      (WeightedGame.ofReindexAssignment _ _ _ c) c
      (fun e' => (WeightedGame.satisfies_ofReindexAssignment _ _ _ c e').symm)).symm

/-! ## Transferring the three clauses

With the value lemmas, both halves of the gap move to the reindexed game unchanged.  The
`2`-to-`1` property moves too, since neither reindexing step changes the fibre sizes.
-/

open Classical in
/-- **The reindexed game is `2`-to-`1`** (for `1 ≤ ℓ`). -/
theorem foldedBundled_isDTo1 (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) (hell1 : 1 ≤ ell) :
    (foldedBundled hthin h0 h1 hne hell hlk).IsDTo1 2 :=
  WeightedGame.isDTo1_reindexVertices _ _ _
    (WeightedGame.isDTo1_constAlphabet _ _ (foldedGame_isDTo1 hell1))

open Classical in
/-- **The YES clause transfers**: an assignment of `G_folded` of value at least `t` gives one of
the reindexed game of value at least `t`. -/
theorem foldedBundled_yes (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) {t : ℝ}
    {c : (foldedGame hthin β h0 h1 hne hell hlk).Assignment}
    (h : t ≤ (foldedGame hthin β h0 h1 hne hell hlk).value c) :
    (foldedBundled hthin h0 h1 hne hell hlk).Yes t :=
  ⟨toBundledAssignment hthin h0 h1 hne hell hlk c, by
    rw [value_toBundledAssignment]; exact h⟩

open Classical in
/-- **The NO clause transfers.**  Every assignment of the reindexed game pulls back to one of
`G_folded` with the same value, so a bound there is a bound here. -/
theorem foldedBundled_no (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) {t : ℝ}
    (h : ∀ c : (foldedGame hthin β h0 h1 hne hell hlk).Assignment,
      (foldedGame hthin β h0 h1 hne hell hlk).value c ≤ t) :
    (foldedBundled hthin h0 h1 hne hell hlk).No t := by
  intro c
  rw [← value_ofBundledAssignment hthin h0 h1 hne hell hlk c]
  exact h _

/-! ## The removal clause, transported

`WeightedBundledGame.AlmostPerfect` takes the deleted set as a `Finset (Fin nA)`, so the
unassignable classes are moved through `foldedVertexEquivFin`.  The `B` side deletes nothing, and
the deleted mass transfers along the edge equivalence in the same way as the value.
-/

open Classical in
/-- The deleted vertices: the `A`-vertices of the reindexed game whose class is unassignable for
`α` (`ClassUnassignable`), as a subset of `Fin nA`. -/
def removedClasses (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) (α : Space ι) :
    Finset (Fin (foldedBundled hthin h0 h1 hne hell hlk).nA) :=
  Finset.univ.filter fun a => ClassUnassignable inst α (foldedVertexEquivFin.symm a)

/-- **The deleted mass is the same sum, read through the edge equivalence.**

This is `WeightedGame.sum_weight_filter_reindexVertices`: the filter on the reindexed game holds at
`x` precisely when the class of `eE x` is unassignable, so the two sums have the same terms. -/
theorem sum_weight_removedClasses (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) (α : Space ι) :
    (∑ x ∈ (foldedBundled hthin h0 h1 hne hell hlk).game.edges.filter fun x =>
        (foldedBundled hthin h0 h1 hne hell hlk).game.left x
          ∈ removedClasses hthin h0 h1 hne hell hlk α ∨
          (foldedBundled hthin h0 h1 hne hell hlk).game.right x ∈ (∅ : Finset _),
      (foldedBundled hthin h0 h1 hne hell hlk).game.weight x)
      = ∑ x ∈ (foldedGame hthin β h0 h1 hne hell hlk).edges.filter fun x =>
          ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x),
        (foldedGame hthin β h0 h1 hne hell hlk).weight x := by
  have hclass : ∀ x : Fin (foldedBundled hthin h0 h1 hne hell hlk).nE,
      ((foldedBundled hthin h0 h1 hne hell hlk).game.left x
          ∈ removedClasses hthin h0 h1 hne hell hlk α ∨
        (foldedBundled hthin h0 h1 hne hell hlk).game.right x ∈ (∅ : Finset _))
      ↔ ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left
          ((Fintype.equivFin (GoodEdge inst ell k)).symm x)) := by
    classical
    intro x
    constructor
    · rintro (hA | hB)
      · have hmem := (Finset.mem_filter.1 hA).2
        simpa [foldedBundled_game, WeightedGame.reindexVertices,
          WeightedGame.constAlphabet_left, Equiv.symm_symm, Equiv.apply_symm_apply] using hmem
      · exact absurd hB (Finset.notMem_empty _)
    · intro hy
      refine Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      simpa [foldedBundled_game, WeightedGame.reindexVertices,
        WeightedGame.constAlphabet_left, Equiv.symm_symm, Equiv.apply_symm_apply] using hy
  refine Finset.sum_nbij' (fun x => (Fintype.equivFin (GoodEdge inst ell k)).symm x)
    (fun y => Fintype.equivFin (GoodEdge inst ell k) y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxe, hxP⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hy, hyy⟩ := Finset.mem_map.1 hxe
    have hid : (Fintype.equivFin (GoodEdge inst ell k)).symm x = y := by
      rw [← hyy, Equiv.symm_symm]
      exact Equiv.symm_apply_apply _ _
    refine Finset.mem_filter.2 ⟨by rw [hid]; exact hy, ?_⟩
    exact (hclass x).1 hxP
  · intro y hy
    obtain ⟨hye, hyP⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · refine Finset.mem_map.2 ⟨y, hye, ?_⟩
      rw [Equiv.symm_symm]
      rfl
    · refine (hclass _).2 ?_
      rwa [Equiv.symm_apply_apply]
  · intro x _
    exact Equiv.apply_symm_apply _ _
  · intro y _
    exact Equiv.symm_apply_apply _ _
  · intro x _
    rfl

open Classical in
/-- **The paper's "moreover" clause on the reindexed game.**  If the edges of `G_folded` at
unassignable classes have total weight at most `δ`, the reindexed game is `δ`-almost perfect: the
completeness assignment satisfies every edge outside the deleted classes. -/
theorem foldedBundled_almostPerfect (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) (α : Space ι)
    {δ : ℝ}
    (hmass : (∑ x ∈ (foldedGame hthin β h0 h1 hne hell hlk).edges.filter fun x =>
        ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x),
      (foldedGame hthin β h0 h1 hne hell hlk).weight x) ≤ δ) :
    (foldedBundled hthin h0 h1 hne hell hlk).AlmostPerfect δ := by
  classical
  obtain ⟨-, hsat⟩ := exists_removal hthin h0 h1 hne hell hlk α
  refine ⟨toBundledAssignment hthin h0 h1 hne hell hlk
      (completenessAssignment hthin h0 h1 hne hell hlk α),
    removedClasses hthin h0 h1 hne hell hlk α, ∅, ?_, ?_⟩
  · exact le_trans (le_of_eq (sum_weight_removedClasses hthin h0 h1 hne hell hlk α)) hmass
  · -- and every surviving edge is satisfied
    intro e' he' hA _
    have hmem : (Fintype.equivFin (GoodEdge inst ell k)).symm e'
        ∈ (foldedGame hthin β h0 h1 hne hell hlk).edges := by
      obtain ⟨y, hy, hyy⟩ := Finset.mem_map.1 he'
      have hid : (Fintype.equivFin (GoodEdge inst ell k)).symm e' = y := by
        rw [← hyy, Equiv.symm_symm]
        exact Equiv.symm_apply_apply _ _
      rw [hid]
      exact hy
    have hnot : ¬ ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left
        ((Fintype.equivFin (GoodEdge inst ell k)).symm e')) := by
      intro hc
      refine hA ?_
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simpa [foldedBundled_game, WeightedGame.reindexVertices,
        WeightedGame.constAlphabet_left, Equiv.symm_symm, Equiv.symm_apply_apply] using hc
    have h := hsat _ hmem hnot
    exact (WeightedGame.satisfies_toReindexAssignment _ _ _ _ e').2
      ((WeightedGame.satisfies_toConstAssignment _ _ _ _).2 h)

end ThreeLin

end UniqueGames.DKKMS
