import UniqueGames.ConstantRegime.CompressedQary.ListCover.CommonIndex
import UniqueGames.ConstantRegime.DHKBridge.Selection

/-!
# DHK certificate → common global explanation list → full-atlas cover input

This file is the connective layer of the DHK common-explanation bridge, following
`UniqueGames/ConstantRegime/docs/notes/dhk_to_common_explanation_input_proof.md` Parts IV, VI, VII and
`UniqueGames/ConstantRegime/docs/notes/dhk_product_fractional_verdict.md` §14.

The deterministic chain it ties together is already mostly present in the worktree:

* the *finite selection* layer is `UniqueGames/ConstantRegime/DHKBridge/Selection.lean`
  (`unique_good_match`, `accept_not_explained_subset`, `accept_not_explained_prob_le`);
* the *global-list → cover input* layer is
  `UniqueGames/ConstantRegime/CompressedQary/ListCover/CommonIndex.lean`
  (`fullAtlasListCoverAgreementInputOfGlobalList(WithDummy)`), where every patch list is the image
  of one common ambient label list under `patch.eval`, so cover agreement is exact (ξ = ζ = 0).

The only step that this file *cannot* prove — and which the design notes (doc1 §15; doc2 Parts V,
X) explicitly identify as **not** a consequence of DHK distributional soundness — is the analytic
"global semantics" step: that each DHK good candidate `i` is the local restriction of one global
ambient label `global i`, i.e. that the value the verifier observes at a patch is
`patch.eval (global i)`.  That fact is supplied here only as a hypothesis / interface; it is the
genuine remaining obligation of the concrete long-code/Mossel inner verifier.

Everything actually proved in this file is finite set theory.  No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime

open ConstantRegime
open ConstantRegime.AffineProjectionQuotientEdge

noncomputable section

local instance instFactNatPrimeTwo_dhkCommonAtlasCover : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_dhkCommonAtlasCover : NeZero 2 :=
  ⟨by decide⟩

variable {m r : ℕ} {Candidate : Type*}

/--
**Deterministic builder (doc2 §21 + §14 dummy augmentation).**  A DHK good candidate set `Good`
together with a global-semantics map `global : Candidate → AffineLabelSpace 2 m` and a dummy
ambient label `lam0` yields the full-atlas cover-style input with exact agreement (ξ = ζ = 0) and
list budget `M + 1`.

This is a pure delegation to the common-index machinery: the patch lists are the images of the
single ambient list `Good.image global` under each `patch.eval`, so the cover agreement is exact
and nonemptiness is guaranteed by the dummy label. -/
def coverInputOfGoodGlobal
    [Nonempty (FullAtlasInterPair m r)] [Nonempty (FullAtlasFiberPair m r)]
    (Good : Finset Candidate) (global : Candidate → AffineLabelSpace 2 m)
    (lam0 : AffineLabelSpace 2 m) {M : ℕ}
    (hcard : Good.card ≤ M) :
    FullAtlasListCoverAgreementInput m r (M + 1) :=
  fullAtlasListCoverAgreementInputOfGlobalListWithDummy (Good.image global) lam0
    (le_trans Finset.card_image_le hcard)

/--
**Explained labels lie in the patch lists (doc2 §22, membership half).**  If `i ∈ Good`, then the
global label `global i` restricts at every patch `patch` to a candidate inside the common-index
patch list `Good.image global`.

Combined with the analytic global-semantics obligation — that an *explained* accepting view has its
local label at `patch` equal to `patch.eval (global i)` for the selected `i` — this gives the doc2
§22 conclusion that every accepting explained local view has all its labels in the cover lists.
The membership step proved here is the finite part; the equality of the observed label with
`patch.eval (global i)` is the analytic boundary left as a hypothesis. -/
theorem globalLabel_mem_patchList
    (Good : Finset Candidate) (global : Candidate → AffineLabelSpace 2 m)
    (patch : QuotientPatch 2 m r) {i : Candidate} (hi : i ∈ Good) :
    patch.eval (global i) ∈
      fullAtlasPatchListsOfGlobalList (m := m) (r := r) (Good.image global) patch := by
  rw [mem_fullAtlasPatchListsOfGlobalList]
  exact ⟨global i, Finset.mem_image.2 ⟨i, hi, rfl⟩, rfl⟩

end

end UniqueGames.ConstantRegime
