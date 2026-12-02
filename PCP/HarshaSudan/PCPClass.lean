import PCP.Verifier.Query
import PCP.Verifier.QueryPadding
import PCP.Verifier.AsymptoticScale
import PCP.Composition.Soundness
import Mathlib.Data.Finset.Sort

/-!
# Harsha–Sudan, Definition 1: the class `PCP_{c,s}[r,q]`

Definition 1 of Harsha–Sudan, *Small PCPs with low query complexity* (ECCC TR00-061), together
with the remark that follows it:

> Definition 1 For functions `r, q : ℤ⁺ → ℤ⁺`, a probabilistic oracle machine (or verifier) `V`
> is `(r,q)`-restricted if on input `x` of length `n`, the verifier tosses at most `r(n)` random
> coins and queries an oracle `π` for at most `q(n)` **bits**. A language `L ∈ PCP_{c,s}[r,q]` if
> there exists an `(r,q)`-restricted verifier that satisfies the following properties on input
> `x`.
>
> Completeness If `x ∈ L` then there exists `π` such that `V` on oracle access to `π` accepts
> with probability at least `c`.
>
> Soundness If `x ∉ L` then for every oracle `π`, the verifier `V` accepts with probability
> strictly less than `s`.
>
> ... it is well-known that the size of a probabilistically checkable proof ... is at most
> `2^{r(n)+q(n)}`.

## Main definitions and results

* `RandTape`: `r`-bit random tapes.
* `CompletenessAtLeast`, `SoundnessBelow`, `PCPMembership`: Definition 1.
* `PCPMembership.mono`: membership is monotone in `c`, `s`, `r` and `q`.
* `exists_pcpMembership_proofSize_le`: the remark after Definition 1, that proofs of length
  `2^{r(n)+q(n)}` suffice.

## Formalization choices

* **Bit-counted randomness.** "tosses at most `r(n)` random coins" is modeled by `RandTape r`,
  the type of `r`-bit strings, matching the paper's `r(n)`-bit convention exactly (as opposed to
  the abstract `Fintype`-random-string convention used elsewhere in this library for `PCP_s[r,q]`
  notations that only track `log₂ |Rand|`).
* **Bit-counted queries.** "queries an oracle `π` for at most `q(n)` bits" is modeled by fixing
  `answerBits := 1` in `PCP.QueryPCPVerifier` (module `PCP.Verifier.Query`) and letting
  `queryCount := q n`: each of the `q(n)` queries returns one proof bit, so the verifier's total
  view is exactly `q(n)` bits (this library's other `PCP_s[r,q]` citations, e.g.
  `PCP.BSVW03.ShortPCP`, make the same `answerBits := 1` choice).
* **Language-relative completeness/soundness.** Definition 1 states completeness and soundness
  against the *language* `L`, not against a `validProof` predicate of the verifier itself.
  `CompletenessAtLeast`/`SoundnessBelow` below are accordingly stated directly against a given
  `L : Stmt → Prop`, ignoring `QueryPCPVerifier.validProof` entirely.  Since
  `QueryPCPVerifier` still has a `validProof` field, every verifier built for a `PCPMembership`
  witness in this file sets it to the language predicate itself, `fun φ _ => L n φ`; nothing
  proved here depends on that field.
* **Strict soundness.** `SoundnessBelow` uses strict `<`, following the paper's "accepts with
  probability *strictly* less than `s`", as opposed to the `≤` convention used by
  `PCP.QueryPCPVerifier.Soundness` elsewhere in this library.
-/

namespace PCP.HarshaSudan
section

open PCP.HarshaSudan PCP.HarshaSudan
open PCP.QueryPCPVerifier Probability

noncomputable section

/-- Bit-counted randomness: an `r`-bit random tape, matching the paper's "tosses at most `r(n)`
random coins" (Definition 1). -/
abbrev RandTape (r : ℕ) : Type := Fin r → Bool

@[simp] theorem card_randTape (r : ℕ) : Fintype.card (RandTape r) = 2 ^ r := by
  simp

/-- Splitting an `(r₁+r₂)`-bit tape into its first `r₁` and last `r₂` bits. -/
def splitTape (r₁ r₂ : ℕ) : RandTape (r₁ + r₂) ≃ RandTape r₁ × RandTape r₂ :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin r₁) (Fin r₂) Bool)

/-- The uniform probability of an event on `(r₁+r₂)`-bit tapes is the average, over the
first `r₁` bits, of the probability over the last `r₂` bits. -/
theorem eventProb_splitTape {r₁ r₂ : ℕ} (E : RandTape (r₁ + r₂) → Prop) :
    eventProb E =
      Probability.avg (fun R₁ : RandTape r₁ =>
        eventProb (fun R₂ : RandTape r₂ => E ((splitTape r₁ r₂).symm (R₁, R₂)))) := by
  rw [eventProb_equiv (splitTape r₁ r₂) E (fun p => E ((splitTape r₁ r₂).symm p))
    (fun R => by simp)]
  exact eventProb_prod_eq_avg_right _

variable {Stmt : Type*} {proofSize q r : ℕ}

/-- Completeness at threshold `c` against a language `L`, Definition 1's completeness clause:
every `L`-member statement has a proof accepted with probability at least
`c`. -/
def CompletenessAtLeast (V : QueryPCPVerifier Stmt proofSize 1 q (RandTape r))
    (c : ℝ) (L : Stmt → Prop) : Prop :=
  ∀ φ, L φ → ∃ π : QueryProof proofSize 1, c ≤ V.acceptanceProb φ π

/-- Soundness below threshold `s` against a language `L`, Definition 1's soundness clause:
every non-member statement is accepted with probability *strictly* less than
`s` by every purported proof. -/
def SoundnessBelow (V : QueryPCPVerifier Stmt proofSize 1 q (RandTape r))
    (s : ℝ) (L : Stmt → Prop) : Prop :=
  ∀ φ, ¬ L φ → ∀ π : QueryProof proofSize 1, V.acceptanceProb φ π < s

/-- A language family `L n : Stmt n → Prop` (statements of "size" `n`) belongs to
`PCP_{c,s}[r,q]` (Definition 1): for every `n` there is a `(r n, q n)`-restricted, bit-counted
verifier witnessing completeness `c` and soundness `s` against `L n`. The witnessed `proofSize` is
existential — Definition 1 does not fix it, only bounds it implicitly via `r` and `q`
(the remark after Definition 1, formalized separately as `exists_pcpMembership_proofSize_le`). -/
structure PCPMembership (Stmt : ℕ → Type) (L : ∀ n, Stmt n → Prop) (c s : ℝ) (r q : ℕ → ℕ) where
  /-- The proof length used at input size `n`. -/
  proofSize : ℕ → ℕ
  /-- The bit-counted, `(r n, q n)`-restricted verifier at input size `n`. -/
  verifier : ∀ n, QueryPCPVerifier (Stmt n) (proofSize n) 1 (q n) (RandTape (r n))
  /-- Completeness: members are accepted with probability at least `c`. -/
  completeness : ∀ n, CompletenessAtLeast (verifier n) c (L n)
  /-- Soundness: non-members are accepted with probability strictly less than `s`. -/
  soundness : ∀ n, SoundnessBelow (verifier n) s (L n)

/-! ## Padding verifiers to more randomness and more queries

Definition 1's `(r,q)`-restricted verifier can always be run with more random bits and more
queries without changing its acceptance behaviour: extra random bits are sampled and ignored,
extra queries are repeated against one fresh, always-ignored proof location. The following two
verifier transforms make this precise; `PCPMembership.mono` composes them.  They are declared in
the `PCP.QueryPCPVerifier` namespace so they compose with dot notation, like
`PCP.QueryPCPVerifier.padProofSize`. -/

/-- Splitting an `r'`-bit tape (`r ≤ r'`) into its first `r` bits (matching `Fin.castLE`) and
its remaining `r' - r` bits. -/
def randTapeSplitEquiv {r r' : ℕ} (h : r ≤ r') :
    RandTape r' ≃ RandTape r × RandTape (r' - r) where
  toFun R := (fun i => R (Fin.castLE h i), fun i => R ⟨r + i, by omega⟩)
  invFun p := fun j => if hj : (j : ℕ) < r then p.1 ⟨j, hj⟩ else p.2 ⟨j - r, by omega⟩
  left_inv R := by
    funext j
    by_cases hj : (j : ℕ) < r
    · simp [hj, Fin.castLE]
    · simp only [hj, dite_false]
      have : (⟨r + ((j : ℕ) - r), by omega⟩ : Fin r') = j := by
        apply Fin.ext; simp; omega
      rw [this]
  right_inv p := by
    ext j
    · simp [Fin.castLE]
    · simp only
      have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp only [hj, dite_false]
      have : (⟨r + (j : ℕ) - r, by omega⟩ : Fin (r' - r)) = j := by
        apply Fin.ext; simp
      rw [this]

theorem eventProb_fst_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    eventProb (fun p : A × B => E p.1) = eventProb E := by
  rw [eventProb_prod_eq_avg_right]
  have hconst : ∀ a, eventProb (fun _ : B => E a) = propIndicator (E a) := fun a =>
    eventProb_const (Ω := B) (E a)
  simp only [hconst]
  unfold eventProb propIndicator
  rfl

/-- Restricting an `r'`-bit tape to its first `r` bits preserves uniform event probability: the
extra bits are sampled and averaged away. -/
theorem eventProb_restrict_randTape {r r' : ℕ} (h : r ≤ r') (E : RandTape r → Prop) :
    eventProb (fun R' : RandTape r' => E (fun j => R' (Fin.castLE h j))) = eventProb E := by
  have heq :
      (fun R' : RandTape r' => E (fun j => R' (Fin.castLE h j)))
        = (fun R' => E ((randTapeSplitEquiv h R').1)) := rfl
  rw [heq,
    eventProb_equiv (randTapeSplitEquiv h) (fun R' => E ((randTapeSplitEquiv h R').1))
      (fun p => E p.1) (fun R' => Iff.rfl)]
  exact eventProb_fst_eq E

end

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
open PCP.QueryPCPVerifier Probability

open PCP.HarshaSudan PCP.HarshaSudan

variable {Stmt : Type*} {proofSize answerBits queryCount : ℕ}

/-- Run a query verifier with an `r'`-bit tape (`r ≤ r'`) by feeding it only the first `r` bits
and ignoring the rest. -/
def _root_.PCP.QueryPCPVerifier.padRandTape {r r' : ℕ} (h : r ≤ r')
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount (RandTape r)) :
    QueryPCPVerifier Stmt proofSize answerBits queryCount (RandTape r') where
  query := fun φ R i => V.query φ (fun j => R (Fin.castLE h j)) i
  acceptLocal := fun φ R answers => V.acceptLocal φ (fun j => R (Fin.castLE h j)) answers
  validProof := V.validProof

theorem _root_.PCP.QueryPCPVerifier.padRandTape_accepts {r r' : ℕ} (h : r ≤ r')
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount (RandTape r))
    (φ : Stmt) (π : QueryProof proofSize answerBits) (R : RandTape r') :
    (V.padRandTape h).accepts φ π R = V.accepts φ π (fun j => R (Fin.castLE h j)) := rfl

theorem _root_.PCP.QueryPCPVerifier.padRandTape_acceptanceProb {r r' : ℕ} (h : r ≤ r')
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount (RandTape r))
    (φ : Stmt) (π : QueryProof proofSize answerBits) :
    (V.padRandTape h).acceptanceProb φ π = V.acceptanceProb φ π := by
  unfold acceptanceProb
  simp only [padRandTape_accepts]
  exact eventProb_restrict_randTape h (fun R => V.accepts φ π R)

theorem _root_.PCP.QueryPCPVerifier.padRandTape_hasValidProof_iff {r r' : ℕ} (h : r ≤ r')
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount (RandTape r)) (φ : Stmt) :
    (V.padRandTape h).HasValidProof φ ↔ V.HasValidProof φ := Iff.rfl

variable {Rand : Type*} [Fintype Rand] {queryCount' : ℕ}

/-- Run a query verifier with `queryCount' ≥ queryCount` queries by padding the extra queries to
one fresh proof location the verifier never inspects. -/
def _root_.PCP.QueryPCPVerifier.padQueryCount (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : queryCount ≤ queryCount') :
    QueryPCPVerifier Stmt (proofSize + 1) answerBits queryCount' Rand where
  query := fun φ R i =>
    if hi : (i : ℕ) < queryCount then Fin.castSucc (V.query φ R ⟨i, hi⟩) else Fin.last proofSize
  acceptLocal := fun φ R answers => V.acceptLocal φ R (fun i => answers (Fin.castLE h i))
  validProof := fun φ π => V.validProof φ (fun i => π (Fin.castSucc i))

theorem _root_.PCP.QueryPCPVerifier.padQueryCount_accepts (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : queryCount ≤ queryCount') (φ : Stmt)
    (π : QueryProof (proofSize + 1) answerBits) (R : Rand) :
    (V.padQueryCount h).accepts φ π R = V.accepts φ (fun i => π (Fin.castSucc i)) R := by
  have hlocal :
      (fun i : Fin queryCount =>
          (localView (V.padQueryCount h) φ π R) (Fin.castLE h i))
        = localView V φ (fun i => π (Fin.castSucc i)) R := by
    funext i
    have hi : (i : ℕ) < queryCount := i.isLt
    simp [localView, padQueryCount, hi]
  show V.acceptLocal φ R (fun i : Fin queryCount =>
      (localView (V.padQueryCount h) φ π R) (Fin.castLE h i)) = _
  rw [hlocal]
  rfl

theorem _root_.PCP.QueryPCPVerifier.padQueryCount_acceptanceProb
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : queryCount ≤ queryCount') (φ : Stmt) (π : QueryProof (proofSize + 1) answerBits) :
    (V.padQueryCount h).acceptanceProb φ π = V.acceptanceProb φ (fun i => π (Fin.castSucc i)) := by
  unfold acceptanceProb
  apply congrArg eventProb
  funext R
  exact propext (by rw [padQueryCount_accepts V h φ π R])

/-! ## Restriction to the queried positions

For a fixed statement, only the image of the verifier's query map can affect acceptance.  The
following construction ranks that finite image, embeds it into the positions of a proof of any
sufficiently large length `N`, and proves that acceptance probabilities are preserved in both
directions. -/

/-- The positions of the original proof queried on a fixed statement, across all randomness and
query slots. -/
def _root_.PCP.QueryPCPVerifier.queriedPositions
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt) :
    Finset (Fin proofSize) :=
  Finset.univ.image (fun ri : Rand × Fin queryCount => V.query φ ri.1 ri.2)

theorem _root_.PCP.QueryPCPVerifier.queriedPositions_card_le
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt) :
    (queriedPositions V φ).card ≤ Fintype.card Rand * queryCount := by
  calc
    (queriedPositions V φ).card
        ≤ (Finset.univ : Finset (Rand × Fin queryCount)).card :=
      Finset.card_image_le
    _ = Fintype.card Rand * queryCount := by simp [Fintype.card_prod]

theorem _root_.PCP.QueryPCPVerifier.query_mem_queriedPositions
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (φ : Stmt) (R : Rand) (i : Fin queryCount) :
    V.query φ R i ∈ queriedPositions V φ := by
  simp [queriedPositions]

/-- Rank the positions queried on `φ` in increasing proof-position order. -/
def _root_.PCP.QueryPCPVerifier.queriedPositionEquiv
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt) :
    ↥(queriedPositions V φ) ≃ Fin (queriedPositions V φ).card :=
  ((queriedPositions V φ).orderIsoOfFin rfl).symm.toEquiv

/-- Embed the ranked queried positions into the positions `Fin N` of a length-`N` proof. -/
def _root_.PCP.QueryPCPVerifier.encodeQueriedPosition
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt) :
    ↥(queriedPositions V φ) → Fin N :=
  fun x => Fin.castLE (hN φ) (queriedPositionEquiv V φ x)

theorem _root_.PCP.QueryPCPVerifier.encodeQueriedPosition_injective
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt) :
    Function.Injective (encodeQueriedPosition V N hN φ) :=
  (Fin.castLE_injective _).comp (queriedPositionEquiv V φ).injective

/-- Restrict an original proof to the ranked positions queried on `φ`, filling unused new positions
arbitrarily. -/
noncomputable def _root_.PCP.QueryPCPVerifier.compressProof
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt)
    (π : QueryProof proofSize answerBits) :
    QueryProof N answerBits := fun j =>
  if h : ∃ x : ↥(queriedPositions V φ), encodeQueriedPosition V N hN φ x = j then
    π (Classical.choose h).1
  else
    QueryProof.defaultSymbol answerBits

theorem _root_.PCP.QueryPCPVerifier.compressProof_query
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt)
    (π : QueryProof proofSize answerBits) (R : Rand) (i : Fin queryCount) :
    compressProof V N hN φ π
        (encodeQueriedPosition V N hN φ
          ⟨V.query φ R i, query_mem_queriedPositions V φ R i⟩) =
      π (V.query φ R i) := by
  classical
  let x : ↥(queriedPositions V φ) :=
    ⟨V.query φ R i, query_mem_queriedPositions V φ R i⟩
  have hx : ∃ y : ↥(queriedPositions V φ),
      encodeQueriedPosition V N hN φ y = encodeQueriedPosition V N hN φ x :=
    ⟨x, rfl⟩
  rw [show compressProof V N hN φ π (encodeQueriedPosition V N hN φ x) =
      π (Classical.choose hx).1 by simp only [compressProof, hx, dite_true]]
  have hxy : Classical.choose hx = x :=
    encodeQueriedPosition_injective V N hN φ (Classical.choose_spec hx)
  rw [hxy]

/-- Expand a length-`N` proof back to a proof of the original length.  Values at positions the
verifier never queries are arbitrary. -/
def _root_.PCP.QueryPCPVerifier.expandProof
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt)
    (π : QueryProof N answerBits) :
    QueryProof proofSize answerBits :=
  fun j =>
    if hj : j ∈ queriedPositions V φ then
      π (encodeQueriedPosition V N hN φ ⟨j, hj⟩)
    else
      QueryProof.defaultSymbol answerBits

/-- The verifier on proofs of length `N` obtained by relabelling every query by its rank in the
finite set of positions queried on that statement. -/
def _root_.PCP.QueryPCPVerifier.compressToQueriedPositions
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) :
    QueryPCPVerifier Stmt N answerBits queryCount Rand where
  query := fun φ R i =>
    encodeQueriedPosition V N hN φ
      ⟨V.query φ R i, query_mem_queriedPositions V φ R i⟩
  acceptLocal := V.acceptLocal
  validProof := fun φ π => V.validProof φ (expandProof V N hN φ π)

theorem _root_.PCP.QueryPCPVerifier.expandProof_query
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt)
    (π : QueryProof N answerBits) (R : Rand) (i : Fin queryCount) :
    expandProof V N hN φ π (V.query φ R i) =
      π ((compressToQueriedPositions V N hN).query φ R i) := by
  simp [expandProof, compressToQueriedPositions, query_mem_queriedPositions]

theorem _root_.PCP.QueryPCPVerifier.compressToQueriedPositions_acceptanceProb_compressProof
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt)
    (π : QueryProof proofSize answerBits) :
    (compressToQueriedPositions V N hN).acceptanceProb φ (compressProof V N hN φ π) =
      V.acceptanceProb φ π := by
  unfold acceptanceProb
  apply congrArg eventProb
  funext R
  change V.acceptLocal φ R _ = V.acceptLocal φ R _
  apply congrArg (V.acceptLocal φ R)
  funext i
  exact compressProof_query V N hN φ π R i

theorem _root_.PCP.QueryPCPVerifier.compressToQueriedPositions_acceptanceProb_expandProof
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (N : ℕ)
    (hN : ∀ φ, (queriedPositions V φ).card ≤ N) (φ : Stmt)
    (π : QueryProof N answerBits) :
    (compressToQueriedPositions V N hN).acceptanceProb φ π =
      V.acceptanceProb φ (expandProof V N hN φ π) := by
  unfold acceptanceProb
  apply congrArg eventProb
  funext R
  change V.acceptLocal φ R _ = V.acceptLocal φ R _
  apply congrArg (V.acceptLocal φ R)
  funext i
  exact (expandProof_query V N hN φ π R i).symm

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section

open PCP.HarshaSudan PCP.HarshaSudan
open PCP.QueryPCPVerifier

noncomputable section

namespace PCPMembership

variable {Stmt : ℕ → Type} {L : ∀ n, Stmt n → Prop} {c s c' s' : ℝ} {r q r' q' : ℕ → ℕ}

/-- `PCPMembership` is monotone: a weaker completeness threshold, a weaker (larger) soundness
threshold, and larger randomness and query bounds only make membership easier. -/
def mono (M : PCPMembership Stmt L c s r q) (hc : c' ≤ c) (hs : s ≤ s')
    (hr : ∀ n, r n ≤ r' n) (hq : ∀ n, q n ≤ q' n) :
    PCPMembership Stmt L c' s' r' q' where
  proofSize := fun n => M.proofSize n + 1
  verifier := fun n => ((M.verifier n).padRandTape (hr n)).padQueryCount (hq n)
  completeness := fun n φ hφ => by
    obtain ⟨π, hπ⟩ := M.completeness n φ hφ
    refine ⟨QueryProof.extendProofSize (M.proofSize n + 1) π, ?_⟩
    have hext : (fun i : Fin (M.proofSize n) =>
        QueryProof.extendProofSize (M.proofSize n + 1) π (Fin.castSucc i)) = π := by
      funext i
      simp [QueryProof.extendProofSize, i.isLt]
    rw [padQueryCount_acceptanceProb, hext, padRandTape_acceptanceProb]
    exact hc.trans hπ
  soundness := fun n φ hφ π => by
    rw [padQueryCount_acceptanceProb, padRandTape_acceptanceProb]
    exact lt_of_lt_of_le (M.soundness n φ hφ _) hs

end PCPMembership

/-- The remark after Definition 1: "the size of a probabilistically checkable proof ... is at
most `2^{r(n)+q(n)}`."  Every membership witness can be re-encoded so that its proof length is at
most `2^{r(n)+q(n)}`, by restricting the proof to the positions the verifier can query across all
`2^{r(n)}` random strings and `q(n)` query slots. -/
theorem exists_pcpMembership_proofSize_le
    {Stmt : ℕ → Type} {L : ∀ n, Stmt n → Prop} {c s : ℝ} {r q : ℕ → ℕ}
    (M : PCPMembership Stmt L c s r q) :
    ∃ M' : PCPMembership Stmt L c s r q, ∀ n, M'.proofSize n ≤ 2 ^ (r n + q n) := by
  let N : ℕ → ℕ := fun n => 2 ^ (r n + q n)
  have hqpow : ∀ k : ℕ, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        have hpos : 0 < 2 ^ k := pow_pos (by omega) k
        omega
  have hcard : ∀ n φ,
      (queriedPositions (M.verifier n) φ).card ≤ N n := by
    intro n φ
    calc
      (queriedPositions (M.verifier n) φ).card
          ≤ Fintype.card (RandTape (r n)) * q n :=
        queriedPositions_card_le (M.verifier n) φ
      _ = 2 ^ (r n) * q n := by rw [card_randTape]
      _ ≤ 2 ^ (r n) * 2 ^ (q n) :=
        Nat.mul_le_mul_left (2 ^ (r n)) (hqpow (q n))
      _ = N n := by simp [N, pow_add]
  let M' : PCPMembership Stmt L c s r q := {
    proofSize := N
    verifier := fun n =>
      compressToQueriedPositions (M.verifier n) (N n) (hcard n)
    completeness := fun n φ hφ => by
      obtain ⟨π, hπ⟩ := M.completeness n φ hφ
      refine ⟨compressProof (M.verifier n) (N n) (hcard n) φ π, ?_⟩
      rw [compressToQueriedPositions_acceptanceProb_compressProof]
      exact hπ
    soundness := fun n φ hφ π => by
      rw [compressToQueriedPositions_acceptanceProb_expandProof]
      exact M.soundness n φ hφ _ }
  refine ⟨M', ?_⟩
  intro n
  exact le_rfl

end

end
end PCP.HarshaSudan
