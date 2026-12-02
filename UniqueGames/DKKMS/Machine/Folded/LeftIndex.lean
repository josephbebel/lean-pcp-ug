import UniqueGames.DKKMS.TheoremB.FoldedEnumerate
import UniqueGames.DKKMS.MainResult.Packaging

/-!
# Left-endpoint indices relative to a folded-class listing

Part of the polynomial-time machine for the reduction of Dinur–Khot–Kindler–Minzer–Safra
(DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*, which must emit, for each good edge,
the index of its left endpoint among the folded `A`-vertices.

`LeftIndexListing` specifies, for each good edge `q < M`, an index `li q < F.M` whose
representative in the folded-class listing `F` lies in the folded class of
`ThreeLin.aVertexOf` that edge. This file proves that such indices are unique, that they exist
(from `FoldedVertexListing.surj`), that the listing's length equals `foldedBundled.nA`, and that
`li` computes the folded game's left endpoint. It does not give a machine computing `li`.

The first-occurrence numbering in `UniqueGames.DKKMS.Machine.Class.FirstOccurrence` numbers the
classes along the good-edge family instead, using the surjectivity proved in
`UniqueGames.DKKMS.TheoremB.AVertexSurjective` to reach every folded class; its
`ClassIndexListing` does not need a separate folded-class listing.

Two records with different tuple address functions are compared through the common `6k`-column
frame of the `PFoldRel` pair test; equal local window codes do not by themselves imply equal
subspaces.
-/

noncomputable section

namespace UniqueGames.DKKMS

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {k ell : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## §1  The left endpoint of a good edge, as the folded game reads it -/

open Classical in
/-- The folded game's left endpoint of a good edge `x` is `FoldedVertex.mk (aVertexOf x.2)`.
This holds by `rfl`; stating it as a `simp` lemma avoids unfolding `foldedGame` and its six
hypotheses at each use. -/
@[simp] theorem foldedGame_left {hthin : inst.PairwiseThin} {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
    {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k}
    (x : GoodEdge inst ell k) :
    (foldedGame hthin β h0 h1 hne hell hlk).left x = FoldedVertex.mk (aVertexOf x.2) :=
  rfl

/-! ## §2  The specification

`Ed` is a good-edge family indexed by `q < M` (as supplied by `UniqueGames.DKKMS.GoodEdgeListing`;
it is partial because `EdgeIndex` is empty when `ell > I.n`), and `F` is a folded-class listing (as
supplied by `ThreeLin.FoldedRecordListing.toListing`). The specification is stated against these
mathematical families, not against tape contents. -/

open Boolean
open Classical in
/-- `li` is a left-endpoint index function for the good edges `Ed q` (`q < M`) relative to the
folded listing `F`: for each `q < M`, `li q < F.M` and the representative `F.rep (li q)` lies in
the folded class of the left endpoint `aVertexOf (Ed q)`. -/
def LeftIndexListing (hthin : inst.PairwiseThin) (M : ℕ)
    (Ed : ∀ q, q < M → EdgeIndex ι E ell)
    (hEd : ∀ q (hq : q < M), Ed q hq ∈ goodEdges inst ell k)
    (F : FoldedEnumerate.FoldedVertexListing hthin k ell) (li : ℕ → ℕ) : Prop :=
  ∀ q (hq : q < M), ∃ h : li q < F.M,
    (FoldedVertex.mk (F.rep ⟨li q, h⟩).toAVertex : FoldedVertex hthin k ell)
      = FoldedVertex.mk (aVertexOf (hEd q hq))

namespace LeftIndexListing

variable {hthin : inst.PairwiseThin} {M : ℕ}
  {Ed : ∀ q, q < M → EdgeIndex ι E ell}
  {hEd : ∀ q (hq : q < M), Ed q hq ∈ goodEdges inst ell k}
  {F : FoldedEnumerate.FoldedVertexListing hthin k ell} {li : ℕ → ℕ}

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Every index is in range. -/
theorem lt (h : LeftIndexListing hthin M Ed hEd F li) {q : ℕ} (hq : q < M) : li q < F.M :=
  (h q hq).choose

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The class named is the edge's left endpoint. -/
theorem class_eq (h : LeftIndexListing hthin M Ed hEd F li) {q : ℕ} (hq : q < M) :
    (FoldedVertex.mk (F.rep ⟨li q, h.lt hq⟩).toAVertex : FoldedVertex hthin k ell)
      = FoldedVertex.mk (aVertexOf (hEd q hq)) :=
  (h q hq).choose_spec

end LeftIndexListing

/-! ## §3  Uniqueness

The specification determines `li` on `[0, M)`. Since `F.inj` is stated for `PFoldRel`, the
equality of the two folded classes is converted through `FoldedVertex.mk_eq_mk_iff` and
`FoldedEnumerate.pFoldRel_iff` before it applies, as in `card_of_repFamily`. -/

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- Two left-endpoint index functions for the same edges and listing agree on `[0, M)`. -/
theorem LeftIndexListing.unique {hthin : inst.PairwiseThin} {M : ℕ}
    {Ed : ∀ q, q < M → EdgeIndex ι E ell}
    {hEd : ∀ q (hq : q < M), Ed q hq ∈ goodEdges inst ell k}
    {F : FoldedEnumerate.FoldedVertexListing hthin k ell} {li li' : ℕ → ℕ}
    (h : LeftIndexListing hthin M Ed hEd F li)
    (h' : LeftIndexListing hthin M Ed hEd F li') {q : ℕ} (hq : q < M) : li q = li' q := by
  have hcls : (FoldedVertex.mk (F.rep ⟨li q, h.lt hq⟩).toAVertex : FoldedVertex hthin k ell)
      = FoldedVertex.mk (F.rep ⟨li' q, h'.lt hq⟩).toAVertex := by
    rw [h.class_eq hq, h'.class_eq hq]
  have := F.inj ⟨li q, h.lt hq⟩ ⟨li' q, h'.lt hq⟩
    (FoldedEnumerate.pFoldRel_iff.2 (FoldedVertex.mk_eq_mk_iff.1 hcls))
  exact congrArg Fin.val this

/-! ## §4  Existence

Every folded class, in particular each good edge's left endpoint, is named by
`FoldedVertexListing.surj`. The index function is obtained by choice; this is an existence
statement, not a construction by a machine. -/

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- For every good-edge family and folded-class listing there is a left-endpoint index function. -/
theorem exists_leftIndexListing (hthin : inst.PairwiseThin) (M : ℕ)
    (Ed : ∀ q, q < M → EdgeIndex ι E ell)
    (hEd : ∀ q (hq : q < M), Ed q hq ∈ goodEdges inst ell k)
    (F : FoldedEnumerate.FoldedVertexListing hthin k ell) :
    ∃ li : ℕ → ℕ, LeftIndexListing hthin M Ed hEd F li := by
  classical
  have hchoice : ∀ q : ℕ, ∃ j : ℕ, ∀ hq : q < M, ∃ h : j < F.M,
      (FoldedVertex.mk (F.rep ⟨j, h⟩).toAVertex : FoldedVertex hthin k ell)
        = FoldedVertex.mk (aVertexOf (hEd q hq)) := by
    intro q
    by_cases hq : q < M
    · obtain ⟨j, hj⟩ := F.surj (FoldedVertex.mk (aVertexOf (hEd q hq)))
      exact ⟨j.1, fun hq' => ⟨j.2, by
        have : hq' = hq := rfl
        subst this
        simpa using hj⟩⟩
    · exact ⟨0, fun hq' => absurd hq' hq⟩
  choose li hli using hchoice
  exact ⟨li, fun q hq => hli q hq⟩

/-! ## §5  Class count and left endpoint

First, the count: `F.M = Nat.card (FoldedVertex hthin k ell)`, which is `foldedBundled.nA`, so the
listing's length is the `A`-vertex count of the emitted game (and
`WeightedUnique.convertedBundled` has `nA = nB = F.M + 1`).

Second, the endpoint: `li` computes `(foldedGame …).left` through the listing, which is what
`MultPresentation.present`'s `leftIdx e = (G.game.left e : ℕ)` requires. It does so in the
listing's own numbering of the classes rather than in `Section53.foldedVertexEquivFin`'s; the
relabelling invariance of `UniqueGames.DKKMS.TheoremB.Relabelling` makes this sufficient, and
`FoldedEnumerate.foldedVertexEquivFin'` gives the corresponding equivalence. -/

open Classical in
/-- The length `F.M` of a folded-class listing equals the `A`-vertex count
`(foldedBundled …).nA`. -/
theorem FoldedEnumerate.FoldedVertexListing.card_eq_foldedBundled_nA
    {hthin : inst.PairwiseThin} (F : FoldedEnumerate.FoldedVertexListing hthin k ell)
    {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty)
    (hell : ell ≤ k) (hlk : ell + 2 < k) :
    F.M = (foldedBundled hthin h0 h1 hne hell hlk).nA :=
  F.card

open Classical in
/-- If `li` is a left-endpoint index function, the folded game's left endpoint of edge `q` is the
class of `F.rep (li q)`. -/
theorem LeftIndexListing.foldedGame_left_eq {hthin : inst.PairwiseThin} {M : ℕ}
    {Ed : ∀ q, q < M → EdgeIndex ι E ell}
    {hEd : ∀ q (hq : q < M), Ed q hq ∈ goodEdges inst ell k}
    {F : FoldedEnumerate.FoldedVertexListing hthin k ell} {li : ℕ → ℕ}
    (h : LeftIndexListing hthin M Ed hEd F li) {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
    {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k}
    {q : ℕ} (hq : q < M) :
    (foldedGame hthin β h0 h1 hne hell hlk).left ⟨Ed q hq, hEd q hq⟩
      = FoldedVertex.mk (F.rep ⟨li q, h.lt hq⟩).toAVertex :=
  (h.class_eq hq).symm


end ThreeLin

end UniqueGames.DKKMS

end
