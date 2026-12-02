import PCP.BGHSV04.Basic
import PCP.RobustLTC.Proximity
import Codes.Spielman.Family

/-!
# Alphabet reduction to a binary proof by Spielman encoding

Section 8.3 and Lemma 2.13 of the paper turn a verifier whose proof positions carry `a`-bit
symbols into one with a binary proof: each proof position is replaced by a block holding the
original `a` bits followed by their Spielman codeword, and the new verifier reads whole blocks
and checks them for consistency. This file sets up a verifier interface with Boolean input and
`a`-bit proof symbols (`MixedQueryPCPVerifier`, `MixedPCPPVerifier`), defines the binary verifier
`binaryProofQueryVerifier`, and proves that it inherits completeness, soundness and robust
soundness, the last with the constant factor `spielmanRobustFactor a`.

## Main results

* `MixedPCPPVerifier.binary_completeness`, `MixedPCPPVerifier.binary_soundness`: completeness
  and soundness of the binary verifier, with the original block read back verbatim.
* `MixedPCPPVerifier.binary_robustSoundness`: robust soundness `ρ` of the original verifier
  gives robust soundness `spielmanRobustFactor a * ρ` of the binary one, decoding each proof
  block to the nearest Spielman codeword.
* `binaryLocalDistToAccept_ge_of_inputMismatch`: the input part of the local distance transfers
  without the factor `spielmanRobustFactor a`.

As in the paper's construction, the binary proof keeps the original block: it is the first
component of `spielmanAugmentedProofOracle`, and the Spielman codeword is the second.
-/

namespace PCP.BGHSV04
section

open PCP
open Codes.Spielman

noncomputable section

/-! ### A verifier with Boolean input and `a`-bit proof symbols

The `PCPPVerifier` of `PCP.BGHSV04.Basic` uses one alphabet for both the implicit input and the
proof. Lemma 2.13 has a different shape: the input is already Boolean, while each proof position
is an `a`-bit symbol. The verifier interface below has exactly these two kinds of query, so the
alphabet reduction can be stated without coercing the input oracle into the proof alphabet.
-/

/-- A pair language with Boolean input: for each explicit input `x`, the set of implicit inputs
`y : Fin K → Bool` that are accepted. -/
abbrev BinaryPairLanguage (X : Type*) (K : ℕ) := X → (Fin K → Bool) → Prop

/-- A query position of a mixed verifier: either one of the `K` input bits (`Sum.inl`) or one
of the `proofLen` proof positions (`Sum.inr`). -/
abbrev MixedQueryTarget (K proofLen : ℕ) := Fin K ⊕ Fin proofLen

/-- An answer to a mixed query: a single bit for an input position, an `a`-bit symbol for a
proof position. -/
abbrev MixedQueryAnswer (a : ℕ) := Bool ⊕ (Fin a → Bool)

/-- A nonadaptive verifier with `queryCount` queries whose input oracle is Boolean and whose proof
oracle has `proofLen` positions carrying `a`-bit symbols. On explicit input `x` and randomness
`R`, `query x R` gives the queried positions and `acceptLocal x R` is the acceptance predicate on
the answers. -/
structure MixedQueryPCPVerifier
    (X : Type*) (K proofLen a queryCount : ℕ) (Rand : Type*) [Fintype Rand] where
  query : X → Rand → Fin queryCount → MixedQueryTarget K proofLen
  acceptLocal : X → Rand → (Fin queryCount → MixedQueryAnswer a) → Prop

namespace MixedQueryPCPVerifier

variable {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]

/-- The answers the verifier sees on input oracle `y` and proof `π`. -/
def localView (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    Fin queryCount → MixedQueryAnswer a :=
  fun j => Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π) (V.query x R j)

/-- The verifier accepts `(y, π)` on randomness `R`. -/
def accepts (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) : Prop :=
  V.acceptLocal x R (V.localView x y π R)

/-- The probability, over uniform `R`, that the verifier accepts `(y, π)`. -/
def acceptanceProb (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) : ℝ :=
  Probability.eventProb fun R => V.accepts x y π R

end MixedQueryPCPVerifier

/-- A mixed verifier that is a PCP of proximity for the pair language `L` with proximity
parameter `δ` and soundness error `s`: every `y ∈ L x` has a proof accepted with probability `1`,
and every `y` at relative distance at least `δ` from all of `L x` is accepted with probability at
most `s` against every proof. -/
structure MixedPCPPVerifier
    (X : Type*) (K proofLen a queryCount : ℕ) (Rand : Type*) [Fintype Rand]
    (L : BinaryPairLanguage X K) (δ s : ℝ) where
  toQueryVerifier : MixedQueryPCPVerifier X K proofLen a queryCount Rand
  completeness : ∀ x y, L x y → ∃ π : Fin proofLen → Fin a → Bool,
    ∀ R, toQueryVerifier.accepts x y π R
  soundness : ∀ x y, (∀ y', L x y' → δ ≤ RobustLTC.relativeDistance y y') →
    ∀ π : Fin proofLen → Fin a → Bool,
      toQueryVerifier.acceptanceProb x y π ≤ s

/-! ### The concrete binary oracle layout

For every proof position, the transformed oracle stores the original `a` bits first and the
Spielman codeword's `b` bits second.  The product equivalence is the finite reindexing used by
both the query map and the flattened oracle; it is not an additional proof assumption.
-/

/-- The block length `b` of the Spielman code on `a`-bit messages. -/
abbrev eccBlockLength (a : ℕ) : ℕ := spielmanECCFamily.blockLength a

/-- The length of the binary proof: `proofLen` blocks of `a + b` bits each. -/
abbrev binaryProofLength (a proofLen : ℕ) : ℕ := proofLen * (a + eccBlockLength a)

/-- The identification of `Fin 2` with `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def eccFinTwoToBool (j : Fin 2) : Bool :=
  if j = 0 then false else true

/-- The identification of `Bool` with `Fin 2`, inverse to `eccFinTwoToBool`. -/
def eccBoolToFinTwo (b : Bool) : Fin 2 :=
  if b then 1 else 0

@[simp] theorem eccFinTwoToBool_boolToFinTwo (b : Bool) :
    eccFinTwoToBool (eccBoolToFinTwo b) = b := by
  cases b <;> simp [eccFinTwoToBool, eccBoolToFinTwo]

@[simp] theorem eccBoolToFinTwo_finTwoToBool (j : Fin 2) :
    eccBoolToFinTwo (eccFinTwoToBool j) = j := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> decide

/-- The position in the binary proof of bit `j` of the original symbol at proof position `i`:
the `j`-th bit of block `i`. -/
def originalBitPosition (a proofLen : ℕ) (i : Fin proofLen) (j : Fin a) :
    Fin (binaryProofLength a proofLen) :=
  ⟨i.val * (a + eccBlockLength a) + j.val, by
    dsimp [binaryProofLength]
    have hj : j.val < a + eccBlockLength a :=
      Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
    have hstep : i.val * (a + eccBlockLength a) + j.val <
        (i.val + 1) * (a + eccBlockLength a) := by
      simpa [Nat.succ_mul] using Nat.add_lt_add_left hj (i.val * (a + eccBlockLength a))
    have hblock : (i.val + 1) * (a + eccBlockLength a) ≤
        proofLen * (a + eccBlockLength a) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    simpa only [Nat.add_assoc] using hstep.trans_le hblock⟩

/-- The position in the binary proof of bit `j` of the Spielman codeword at proof position `i`:
bit `a + j` of block `i`. -/
def encodedBitPosition (a proofLen : ℕ) (i : Fin proofLen)
    (j : Fin (eccBlockLength a)) : Fin (binaryProofLength a proofLen) :=
  ⟨i.val * (a + eccBlockLength a) + a + j.val, by
    dsimp [binaryProofLength]
    have hj : a + j.val < a + eccBlockLength a := Nat.add_lt_add_left j.isLt a
    have hstep : i.val * (a + eccBlockLength a) + (a + j.val) <
        (i.val + 1) * (a + eccBlockLength a) := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hj (i.val * (a + eccBlockLength a))
    have hblock : (i.val + 1) * (a + eccBlockLength a) ≤
        proofLen * (a + eccBlockLength a) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    simpa only [Nat.add_assoc] using hstep.trans_le hblock⟩

/-- The binary proof with blocks `π i ++ τ i`, laid out block after block. -/
def flattenedProof (a proofLen : ℕ) (π : Fin proofLen → Fin a → Bool)
    (τ : Fin proofLen → Fin (eccBlockLength a) → Bool) :
    Fin (binaryProofLength a proofLen) → Bool :=
  fun p =>
    let ij : Fin proofLen × Fin (a + eccBlockLength a) := finProdFinEquiv.symm p
    Fin.addCases (fun j => π ij.1 j) (fun j => τ ij.1 j) ij.2

/-- The honest binary proof for `π`: block `i` holds `π i` followed by its Spielman codeword,
written over `Fin 2`. -/
def augmentedBinaryProof (a proofLen : ℕ) (π : Fin proofLen → Fin a → Bool) :
    Fin (binaryProofLength a proofLen) → Fin 2 :=
  fun p => eccBoolToFinTwo (flattenedProof a proofLen π
    (fun i => spielmanECCFamily.encode a (π i)) p)

theorem flattenedProof_originalBit (a proofLen : ℕ)
    (π : Fin proofLen → Fin a → Bool)
    (τ : Fin proofLen → Fin (eccBlockLength a) → Bool)
    (i : Fin proofLen) (j : Fin a) :
    flattenedProof a proofLen π τ (originalBitPosition a proofLen i j) = π i j := by
  have hpos : originalBitPosition a proofLen i j =
      finProdFinEquiv (i, Fin.castAdd (eccBlockLength a) j) := by
    apply Fin.ext
    simp [originalBitPosition, binaryProofLength, finProdFinEquiv]
    ac_rfl
  rw [hpos]
  simp [flattenedProof]

theorem flattenedProof_encodedBit (a proofLen : ℕ)
    (π : Fin proofLen → Fin a → Bool)
    (τ : Fin proofLen → Fin (eccBlockLength a) → Bool)
    (i : Fin proofLen) (j : Fin (eccBlockLength a)) :
    flattenedProof a proofLen π τ (encodedBitPosition a proofLen i j) = τ i j := by
  have hpos : encodedBitPosition a proofLen i j =
      finProdFinEquiv (i, Fin.natAdd a j) := by
    apply Fin.ext
    simp [encodedBitPosition, binaryProofLength, finProdFinEquiv]
    ac_rfl
  rw [hpos]
  simp [flattenedProof]

theorem augmentedBinaryProof_originalBit (a proofLen : ℕ)
    (π : Fin proofLen → Fin a → Bool) (i : Fin proofLen) (j : Fin a) :
    eccFinTwoToBool (augmentedBinaryProof a proofLen π (originalBitPosition a proofLen i j)) = π i j := by
  unfold augmentedBinaryProof
  have h := flattenedProof_originalBit (a := a) (proofLen := proofLen) π
    (fun i => spielmanECCFamily.encode a (π i)) i j
  rw [h]
  exact eccFinTwoToBool_boolToFinTwo _

theorem augmentedBinaryProof_encodedBit (a proofLen : ℕ)
    (π : Fin proofLen → Fin a → Bool) (i : Fin proofLen)
    (j : Fin (eccBlockLength a)) :
    eccFinTwoToBool (augmentedBinaryProof a proofLen π (encodedBitPosition a proofLen i j)) =
      spielmanECCFamily.encode a (π i) j := by
  unfold augmentedBinaryProof
  have h := flattenedProof_encodedBit (a := a) (proofLen := proofLen) π
    (fun i => spielmanECCFamily.encode a (π i)) i j
  rw [h]
  exact eccFinTwoToBool_boolToFinTwo _

/-- The number of queries of the binary verifier: a full block of `a + b` bits for each original
query. -/
def binaryQueryCount (a queryCount : ℕ) : ℕ :=
  queryCount * (a + eccBlockLength a)

/-- The binary verifier's query for slot `s` of the block of original query `j`. An input query
reads the same input bit in every slot; a proof query at position `i` reads the `s`-th bit of
block `i`. -/
def binaryQueryPosition {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (j : Fin queryCount)
    (s : Fin (a + eccBlockLength a)) : Fin (K + binaryProofLength a proofLen) :=
  match V.query x R j with
  | Sum.inl k => Fin.castAdd (binaryProofLength a proofLen) k
  | Sum.inr i =>
      Fin.natAdd K
        (Fin.addCases
          (fun bit => originalBitPosition a proofLen i bit)
          (fun bit => encodedBitPosition a proofLen i bit) s)

/-- Slot `0` of a block, used to read the bit of an input query. -/
def binaryFirstSlot (a : ℕ) (hA : 0 < a) : Fin (a + eccBlockLength a) :=
  ⟨0, Nat.lt_of_lt_of_le hA (Nat.le_add_right _ _)⟩

/-- The mixed answer to original query `j` read from the binary answers: the bit in slot `0`
for an input query, the first `a` bits of the block for a proof query. -/
def binaryMixedAnswer {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2) (j : Fin queryCount) :
    MixedQueryAnswer a :=
  match V.query x R j with
  | Sum.inl _ =>
      Sum.inl (eccFinTwoToBool (answers
        (finProdFinEquiv (j, binaryFirstSlot a hA))))
  | Sum.inr _ =>
      Sum.inr (fun bit =>
        eccFinTwoToBool (answers
          (finProdFinEquiv (j, Fin.castAdd (eccBlockLength a) bit))))

/-- The codeword check for original query `j`: for a proof query, the last `b` bits of the block
are the Spielman encoding of its first `a` bits; for an input query, no condition. -/
def binaryCodeCheck {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (answers : Fin (binaryQueryCount a queryCount) → Fin 2)
    (j : Fin queryCount) : Prop :=
  match V.query x R j with
  | Sum.inl _ => True
  | Sum.inr _ =>
      ∀ bit : Fin (eccBlockLength a),
        eccFinTwoToBool (answers
          (finProdFinEquiv (j, Fin.natAdd a bit))) =
        spielmanECCFamily.encode a (fun originalBit =>
              eccFinTwoToBool (answers
                (finProdFinEquiv (j, Fin.castAdd (eccBlockLength a) originalBit)))) bit

/-- The repetition check for original query `j`: for an input query, all slots of the block carry
the same bit; for a proof query, no condition. -/
def binaryInputCheck {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2)
    (j : Fin queryCount) : Prop :=
  match V.query x R j with
  | Sum.inl _ =>
      ∀ s : Fin (a + eccBlockLength a),
        answers (finProdFinEquiv (j, s)) =
          answers (finProdFinEquiv (j, binaryFirstSlot a hA))
  | Sum.inr _ => True

/-- The binary verifier's acceptance predicate: the original verifier accepts the decoded mixed
answers, and every block passes its repetition and codeword checks. -/
def binaryAcceptLocal {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2) : Prop :=
  V.acceptLocal x R (fun j => binaryMixedAnswer V hA x R answers j) ∧
    (∀ j : Fin queryCount, binaryInputCheck V hA x R answers j) ∧
      ∀ j : Fin queryCount, binaryCodeCheck V x R answers j

/-- The binary verifier of Lemma 2.13: it reads one full block of `a + b` bits for each query of
`V` over the oracle `y ++ (binary proof)`, accepts by `binaryAcceptLocal`, and has answer
alphabet `Fin (2 ^ 1)`. -/
def binaryProofQueryVerifier {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) :
    QueryPCPVerifier X (K + binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand where
  query := fun x R p =>
    let js : Fin queryCount × Fin (a + eccBlockLength a) := finProdFinEquiv.symm p
    binaryQueryPosition V x R js.1 js.2
  acceptLocal := fun x R answers => binaryAcceptLocal V hA x R answers
  validProof := fun _ _ => True

/-- The binary oracle seen by the binary verifier: the input `y` followed by the honest binary
proof for `π`. -/
def binaryAugmentedOracle {K a proofLen : ℕ}
    (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) :
    Fin (K + binaryProofLength a proofLen) → Fin 2 :=
  Fin.append (fun i => eccBoolToFinTwo (y i)) (augmentedBinaryProof a proofLen π)

/-- The input part of a binary oracle, read as Booleans. -/
def binaryExtractInput {K a proofLen : ℕ}
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) : Fin K → Bool :=
  fun i => eccFinTwoToBool (z (Fin.castAdd (binaryProofLength a proofLen) i))

/-- The proof read off a binary oracle from the first `a` bits of every block. -/
def binaryExtractProof {K a proofLen : ℕ}
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) :
    Fin proofLen → Fin a → Bool :=
  fun i j => eccFinTwoToBool
    (z (Fin.natAdd K (originalBitPosition a proofLen i j)))

/-- The binary verifier's answers on the oracle `binaryAugmentedOracle y π`. -/
def binaryExpandedLocalView {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    Fin (binaryQueryCount a queryCount) → Fin 2 :=
  fun p =>
    let js : Fin queryCount × Fin (a + eccBlockLength a) := finProdFinEquiv.symm p
    binaryAugmentedOracle y π (binaryQueryPosition V x R js.1 js.2)

theorem binaryMixedAnswer_augmented {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand) (hA : 0 < a)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand)
    (j : Fin queryCount) :
    binaryMixedAnswer V hA x R
        (fun p => binaryAugmentedOracle y π
          (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
            (finProdFinEquiv.symm p).2)) j =
      MixedQueryPCPVerifier.localView V x y π R j := by
  cases hq : V.query x R j with
  | inl k =>
      simp [binaryMixedAnswer, binaryQueryPosition, binaryAugmentedOracle,
        MixedQueryPCPVerifier.localView, hq, binaryFirstSlot]
  | inr i =>
      simp only [binaryMixedAnswer, hq, MixedQueryPCPVerifier.localView]
      congr 1
      funext bit
      simp [ binaryQueryPosition, binaryAugmentedOracle,
         hq, augmentedBinaryProof_originalBit]

theorem binaryCodeCheck_augmented {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand) (x : X)
    (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand)
    (j : Fin queryCount) :
    binaryCodeCheck V x R
      (fun p => binaryAugmentedOracle y π
        (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2)) j := by
  cases hq : V.query x R j with
  | inl k => simp [binaryCodeCheck, hq]
  | inr i =>
      simp only [binaryCodeCheck, hq]
      intro bit
      simp [ binaryQueryPosition, binaryAugmentedOracle, hq,
        augmentedBinaryProof_encodedBit]
      congr 1
      funext originalBit
      exact (augmentedBinaryProof_originalBit a proofLen π i originalBit).symm

theorem binaryInputCheck_augmented {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand) (hA : 0 < a)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand)
    (j : Fin queryCount) :
    binaryInputCheck V hA x R
      (fun p => binaryAugmentedOracle y π
        (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2)) j := by
  cases hq : V.query x R j with
  | inl k =>
      simp [binaryInputCheck, binaryQueryPosition, binaryAugmentedOracle,
        hq, binaryFirstSlot]
  | inr i =>
      simp [binaryInputCheck, hq]

theorem binaryProofQueryVerifier_localView_augmented {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand) (hA : 0 < a)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (binaryProofQueryVerifier V hA).localView x
        (binaryAugmentedOracle y π) R =
      binaryExpandedLocalView V x y π R := by
  rfl

theorem binaryMixedAnswer_extracted {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand) (hA : 0 < a)
    (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (j : Fin queryCount) :
    binaryMixedAnswer V hA x R
        (fun p => z (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2)) j =
      MixedQueryPCPVerifier.localView V x (binaryExtractInput z)
        (binaryExtractProof z) R j := by
  cases hq : V.query x R j with
  | inl k =>
      simp [binaryMixedAnswer, binaryQueryPosition, MixedQueryPCPVerifier.localView,
        binaryExtractInput, hq, binaryFirstSlot]
  | inr i =>
      simp only [binaryMixedAnswer, hq, MixedQueryPCPVerifier.localView]
      congr 1
      funext bit
      simp [binaryQueryPosition, binaryExtractProof, hq]

theorem binaryProofQueryVerifier_accepts_augmented_iff {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand) (hA : 0 < a)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (binaryProofQueryVerifier V hA).accepts x (binaryAugmentedOracle y π) R ↔
      V.accepts x y π R := by
  change
    (binaryAcceptLocal V hA x R
      (fun p => binaryAugmentedOracle y π
        (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2))) ↔
      V.accepts x y π R
  unfold binaryAcceptLocal MixedQueryPCPVerifier.accepts
  rw [show (fun j => binaryMixedAnswer V hA x R
      (fun p => binaryAugmentedOracle y π
        (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2)) j) =
      V.localView x y π R by
        funext j
        exact binaryMixedAnswer_augmented V hA x y π R j]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, (fun j => binaryInputCheck_augmented V hA x y π R j),
      (fun j => binaryCodeCheck_augmented V x y π R j)⟩

theorem binaryProofQueryVerifier_accepts_implies_extracted {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand) (hA : 0 < a)
    (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (h : (binaryProofQueryVerifier V hA).accepts x z R) :
    V.accepts x (binaryExtractInput z) (binaryExtractProof z) R := by
  change
    binaryAcceptLocal V hA x R
      (fun p => z (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2)) at h
  unfold binaryAcceptLocal at h
  unfold MixedQueryPCPVerifier.accepts
  have hview : (fun j => binaryMixedAnswer V hA x R
      (fun p => z (binaryQueryPosition V x R (finProdFinEquiv.symm p).1
          (finProdFinEquiv.symm p).2)) j) =
      V.localView x (binaryExtractInput z) (binaryExtractProof z) R := by
        funext j
        exact binaryMixedAnswer_extracted V hA x z R j
  rw [← hview]
  exact h.1

/-- Completeness of the binary verifier: an accepted `y` has a proof `π` whose honest binary
proof is accepted for every random string. -/
theorem MixedPCPPVerifier.binary_completeness {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {δ s : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s) (hA : 0 < a) :
    ∀ x y, L x y → ∃ π : Fin proofLen → Fin a → Bool,
      ∀ R, (binaryProofQueryVerifier V.toQueryVerifier hA).accepts x
        (binaryAugmentedOracle y π) R := by
  intro x y hL
  obtain ⟨π, hπ⟩ := V.completeness x y hL
  exact ⟨π, fun R => (binaryProofQueryVerifier_accepts_augmented_iff
    V.toQueryVerifier hA x y π R).2 (hπ R)⟩

/-- Soundness of the binary verifier: if the input part of `z` is `δ`-far from `L x`, the binary
verifier accepts `z` with probability at most `s`. The proof reads the original symbols back from
the first `a` bits of each block. -/
theorem MixedPCPPVerifier.binary_soundness {X Rand : Type*}
    {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {δ s : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s) (hA : 0 < a)
    (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (hfar : ∀ y', L x y' → δ ≤
      RobustLTC.relativeDistance (binaryExtractInput z) y') :
    (binaryProofQueryVerifier V.toQueryVerifier hA).acceptanceProb x z ≤ s := by
  calc
    (binaryProofQueryVerifier V.toQueryVerifier hA).acceptanceProb x z ≤
        Probability.eventProb (fun R =>
          V.toQueryVerifier.accepts x (binaryExtractInput z) (binaryExtractProof z) R) := by
      apply Probability.eventProb_mono
      intro R hR
      exact binaryProofQueryVerifier_accepts_implies_extracted
        V.toQueryVerifier hA x z R hR
    _ = V.toQueryVerifier.acceptanceProb x (binaryExtractInput z) (binaryExtractProof z) := rfl
    _ ≤ s := V.soundness x (binaryExtractInput z) hfar (binaryExtractProof z)

/-! ### Robust local-distance transport -/

namespace MixedQueryPCPVerifier

variable {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]

/-- A view is compatible with the queries of `V` at `(x, R)`: input queries carry bit answers and
proof queries carry symbol answers. -/
def queryCompatible (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (view : Fin queryCount → MixedQueryAnswer a) : Prop :=
  ∀ j, match V.query x R j with
    | Sum.inl _ => ∃ b, view j = Sum.inl b
    | Sum.inr _ => ∃ π, view j = Sum.inr π

theorem localView_queryCompatible
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    V.queryCompatible x R (V.localView x y π R) := by
  intro j
  cases hq : V.query x R j with
  | inl k => exact ⟨y k, by simp [localView, hq]⟩
  | inr i => exact ⟨π i, by simp [localView, hq]⟩

theorem binaryMixedAnswer_queryCompatible
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2) :
    V.queryCompatible x R (fun j => binaryMixedAnswer V hA x R answers j) := by
  intro j
  cases hq : V.query x R j with
  | inl k =>
      refine ⟨eccFinTwoToBool (answers (finProdFinEquiv (j, binaryFirstSlot a hA))), ?_⟩
      simp [binaryMixedAnswer, hq]
  | inr i =>
      refine ⟨(fun bit => eccFinTwoToBool
        (answers (finProdFinEquiv (j, Fin.castAdd (eccBlockLength a) bit)))), ?_⟩
      simp [binaryMixedAnswer, hq]

/-- The relative distance of a view to the set of compatible views that `V` accepts at
`(x, R)`. -/
def localDistToAccept (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (view : Fin queryCount → MixedQueryAnswer a) (R : Rand) : ℝ :=
  RobustLTC.distanceToCode
    {w | V.acceptLocal x R w ∧ V.queryCompatible x R w} view

end MixedQueryPCPVerifier

namespace MixedPCPPVerifier

variable {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
  {L : BinaryPairLanguage X K} {δ s : ℝ}

/-- Robust soundness `ρ` of a mixed PCPP verifier: for every input `y` that is `δ`-far from
`L x` and every proof `π`, the expected distance of the local view to the accepted compatible
views is at least `ρ`. -/
def RobustSoundness (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (ρ : ℝ) : Prop :=
  ∀ x y, (∀ y', L x y' → δ ≤ RobustLTC.relativeDistance y y') →
    ∀ π, ρ ≤ Probability.avg (fun R =>
      MixedQueryPCPVerifier.localDistToAccept V.toQueryVerifier x
        (V.toQueryVerifier.localView x y π R) R)

end MixedPCPPVerifier

/-- The Hamming distance from a `b`-bit word to the Spielman codeword of the message `π`. -/
def spielmanEncodedBlockDistance (a : ℕ) (w : Fin (eccBlockLength a) → Bool)
    (π : Fin a → Bool) : ℕ :=
  RobustLTC.hammingDistance w (spielmanECCFamily.encode a π)

/-- A message whose Spielman codeword is nearest to `w` in Hamming distance (chosen by
`Classical.choose`). -/
noncomputable def nearestSpielmanMessage (a : ℕ)
    (w : Fin (eccBlockLength a) → Bool) : Fin a → Bool :=
  Classical.choose (Finite.exists_min (spielmanEncodedBlockDistance a w))

theorem nearestSpielmanMessage_distance_le (a : ℕ)
    (w : Fin (eccBlockLength a) → Bool) (π : Fin a → Bool) :
    spielmanEncodedBlockDistance a w (nearestSpielmanMessage a w) ≤
      spielmanEncodedBlockDistance a w π := by
  exact Classical.choose_spec (Finite.exists_min (spielmanEncodedBlockDistance a w)) π

theorem hammingDistance_triangle
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    (x y z : Index → Alphabet) :
    RobustLTC.hammingDistance x z ≤
      RobustLTC.hammingDistance x y + RobustLTC.hammingDistance y z := by
  classical
  unfold RobustLTC.hammingDistance
  let A : Finset Index := (Finset.univ : Finset Index).filter (fun i => x i ≠ y i)
  let B : Finset Index := (Finset.univ : Finset Index).filter (fun i => y i ≠ z i)
  let C : Finset Index := (Finset.univ : Finset Index).filter (fun i => x i ≠ z i)
  have hsub : C ⊆ A ∪ B := by
    intro i hi
    have hiz : x i ≠ z i := (Finset.mem_filter.mp hi).2
    by_cases hxy : x i ≠ y i
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
    · have hyz : y i ≠ z i := by
        intro hyz
        apply hiz
        exact (not_ne_iff.mp hxy).trans hyz
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The robustness loss of the alphabet reduction: `min 1 (d * b / (2 (a + b)))`, where `d` is the
relative distance of the Spielman code and `b = eccBlockLength a`. -/
def spielmanRobustFactor (a : ℕ) : ℝ :=
  min 1 (spielmanECCFamily.distance * (eccBlockLength a : ℝ) /
    (2 * (a + eccBlockLength a : ℕ) : ℝ))

theorem spielmanRobustFactor_nonneg {a : ℕ} :
    0 ≤ spielmanRobustFactor a := by
  unfold spielmanRobustFactor
  apply le_min
  · norm_num
  · exact div_nonneg
      (mul_nonneg (le_of_lt spielmanECCFamily.distance_pos) (Nat.cast_nonneg _))
      (by positivity)

theorem spielmanRobustFactor_le_one {a : ℕ} :
    spielmanRobustFactor a ≤ 1 := by
  exact min_le_left _ _

theorem spielmanRobustFactor_mul_block_le {a : ℕ} (hA : 0 < a) :
    spielmanRobustFactor a * (a + eccBlockLength a : ℝ) ≤
      spielmanECCFamily.distance * (eccBlockLength a : ℝ) / 2 := by
  have hblock : 0 < eccBlockLength a := by
    have hrate : 0 < spielmanECCFamily.rate * a :=
      Nat.mul_pos spielmanECCFamily.rate_pos hA
    exact lt_of_lt_of_le hrate (spielmanECCFamily.rate_mul_le_blockLength a)
  have htotal : 0 < (a + eccBlockLength a : ℝ) := by
    exact_mod_cast (Nat.add_pos_left hA _)
  have hfactor := min_le_right (1 : ℝ)
    (spielmanECCFamily.distance * (eccBlockLength a : ℝ) /
      (2 * (a + eccBlockLength a : ℕ) : ℝ))
  unfold spielmanRobustFactor
  have htotal_ne : (a + eccBlockLength a : ℝ) ≠ 0 := ne_of_gt htotal
  have hcast : (2 * (a + eccBlockLength a : ℕ) : ℝ) =
      2 * (a + eccBlockLength a : ℝ) := by norm_num
  rw [hcast] at hfactor ⊢
  calc
    min 1 (spielmanECCFamily.distance * (eccBlockLength a : ℝ) /
        (2 * (a + eccBlockLength a : ℝ))) * (a + eccBlockLength a : ℝ)
        ≤ (spielmanECCFamily.distance * (eccBlockLength a : ℝ) /
          (2 * (a + eccBlockLength a : ℝ))) *
            (a + eccBlockLength a : ℝ) :=
      mul_le_mul_of_nonneg_right hfactor (le_of_lt htotal)
    _ = spielmanECCFamily.distance * (eccBlockLength a : ℝ) / 2 := by
      field_simp

/-- Unique decoding: a word within half the minimum distance of the codeword of `π` decodes to
`π`. -/
theorem nearestSpielmanMessage_eq_of_close
    {a : ℕ} (hA : 0 < a) (w : Fin (eccBlockLength a) → Bool)
    (π : Fin a → Bool)
    (hclose :
      (RobustLTC.hammingDistance w (spielmanECCFamily.encode a π) : ℝ) <
        spielmanECCFamily.distance * (eccBlockLength a : ℝ) / 2) :
    nearestSpielmanMessage a w = π := by
  have hblock : 0 < eccBlockLength a := by
    have hrate : 0 < spielmanECCFamily.rate * a :=
      Nat.mul_pos spielmanECCFamily.rate_pos hA
    exact lt_of_lt_of_le hrate (spielmanECCFamily.rate_mul_le_blockLength a)
  have hblockR : 0 < (eccBlockLength a : ℝ) := by exact_mod_cast hblock
  by_contra hne
  have hmin := spielmanECCFamily.minRelativeDistance a
    (nearestSpielmanMessage a w) π hne
  have hmin' : spielmanECCFamily.distance * (eccBlockLength a : ℝ) ≤
      (RobustLTC.hammingDistance
        (spielmanECCFamily.encode a (nearestSpielmanMessage a w))
        (spielmanECCFamily.encode a π) : ℝ) := by
    unfold RobustLTC.relativeDistance at hmin
    rw [Fintype.card_fin] at hmin
    exact (le_div_iff₀ hblockR).mp hmin
  have hmin'' := hmin'
  have hdist :
      (RobustLTC.hammingDistance
        (spielmanECCFamily.encode a (nearestSpielmanMessage a w))
        (spielmanECCFamily.encode a π) : ℝ) <
        spielmanECCFamily.distance * (eccBlockLength a : ℝ) := by
    have htri := hammingDistance_triangle
      (spielmanECCFamily.encode a (nearestSpielmanMessage a w)) w
      (spielmanECCFamily.encode a π)
    have htri' :
        (RobustLTC.hammingDistance
          (spielmanECCFamily.encode a (nearestSpielmanMessage a w))
          (spielmanECCFamily.encode a π) : ℝ) ≤
          (RobustLTC.hammingDistance
            (spielmanECCFamily.encode a (nearestSpielmanMessage a w)) w : ℝ) +
            (RobustLTC.hammingDistance w (spielmanECCFamily.encode a π) : ℝ) := by
      exact_mod_cast htri
    have hsymm :
        RobustLTC.hammingDistance
          (spielmanECCFamily.encode a (nearestSpielmanMessage a w)) w =
          RobustLTC.hammingDistance w
            (spielmanECCFamily.encode a (nearestSpielmanMessage a w)) := by
      unfold RobustLTC.hammingDistance
      simp [ne_comm]
    rw [hsymm] at htri'
    have hcast := nearestSpielmanMessage_distance_le a w π
    have hcast' :
        (RobustLTC.hammingDistance w
          (spielmanECCFamily.encode a (nearestSpielmanMessage a w)) : ℝ) ≤
          RobustLTC.hammingDistance w (spielmanECCFamily.encode a π) := by
      exact_mod_cast hcast
    nlinarith [htri', hcast', hclose]
  have hmin_le :
      spielmanECCFamily.distance * (eccBlockLength a : ℝ) ≤
        (RobustLTC.hammingDistance
          (spielmanECCFamily.encode a (nearestSpielmanMessage a w))
          (spielmanECCFamily.encode a π) : ℝ) := hmin'
  exact (not_lt_of_ge hmin_le hdist)

/-- The proof decoded from a binary oracle: each block's codeword part decoded to the nearest
Spielman message. -/
def binaryDecodedProofNearest {K proofLen a : ℕ}
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) :
    Fin proofLen → Fin a → Bool :=
  fun i => nearestSpielmanMessage a (fun j =>
    eccFinTwoToBool (z (Fin.natAdd K (encodedBitPosition a proofLen i j))))

/-- The mixed answer to query `j` decoded from the binary oracle `z`: the bit in slot `0` for an
input query, the nearest-codeword decoding of the queried block for a proof query. -/
def binaryDecodedAnswerNearest {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (R : Rand) (j : Fin queryCount) : MixedQueryAnswer a :=
  match V.query x R j with
  | Sum.inl _ =>
      Sum.inl (eccFinTwoToBool (z (binaryQueryPosition V x R j
        (binaryFirstSlot a hA))))
  | Sum.inr i => Sum.inr (binaryDecodedProofNearest z i)

/-- The local view of `V` decoded from the binary oracle `z` at `(x, R)`. -/
def binaryDecodedLocalViewNearest {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (R : Rand) : Fin queryCount → MixedQueryAnswer a :=
  binaryDecodedAnswerNearest V hA x z R

/-- The relative distance of the binary verifier's local view of `z` to the set of answers it
accepts at `(x, R)`. -/
def binaryLocalDistToAccept {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (R : Rand) : ℝ :=
  RobustLTC.distanceToCode
    {w | binaryAcceptLocal V hA x R w}
    ((binaryProofQueryVerifier V hA).localView x z R)

/-- The binary answers encoding a mixed view: an input answer `b` is repeated across the block,
and a proof answer `π` is written as `π` followed by its Spielman codeword. Answers of the wrong
kind are written as zeros. -/
def binaryLiftMixedView {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (view : Fin queryCount → MixedQueryAnswer a) :
    Fin (binaryQueryCount a queryCount) → Fin 2 :=
  fun p =>
    let js : Fin queryCount × Fin (a + eccBlockLength a) := finProdFinEquiv.symm p
    match V.query x R js.1 with
    | Sum.inl _ =>
        match view js.1 with
        | Sum.inl b => eccBoolToFinTwo b
        | Sum.inr _ => 0
    | Sum.inr _ =>
        match view js.1 with
        | Sum.inl _ => 0
        | Sum.inr π =>
            Fin.addCases
              (fun bit => eccBoolToFinTwo (π bit))
              (fun bit => eccBoolToFinTwo (spielmanECCFamily.encode a π bit)) js.2

theorem binaryMixedAnswer_liftMixedView
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (view : Fin queryCount → MixedQueryAnswer a)
    (hcompat : V.queryCompatible x R view) :
    (fun j => binaryMixedAnswer V hA x R
      (binaryLiftMixedView V x R view) j) = view := by
  funext j
  cases hq : V.query x R j with
  | inl k =>
      have hj : ∃ b, view j = Sum.inl b := by
        simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hcompat j
      rcases hj with ⟨b, hb⟩
      have hsymm : finProdFinEquiv.symm (finProdFinEquiv
          (j, binaryFirstSlot a hA)) = (j, binaryFirstSlot a hA) :=
        finProdFinEquiv.symm_apply_apply _
      have hdiv : (finProdFinEquiv (j, binaryFirstSlot a hA)).divNat = j := by
        exact congrArg Prod.fst hsymm
      have hmod : (finProdFinEquiv (j, binaryFirstSlot a hA)).modNat =
          binaryFirstSlot a hA := by
        exact congrArg Prod.snd hsymm
      simp [binaryMixedAnswer, binaryLiftMixedView, hq, hb,
           binaryFirstSlot]
  | inr i =>
      have hj : ∃ π, view j = Sum.inr π := by
        simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hcompat j
      rcases hj with ⟨π, hπ⟩
      simp [binaryMixedAnswer, binaryLiftMixedView, hq, hπ]

theorem binaryInputCheck_liftMixedView
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (view : Fin queryCount → MixedQueryAnswer a) :
    ∀ j, binaryInputCheck V hA x R (binaryLiftMixedView V x R view) j := by
  intro j
  cases hq : V.query x R j with
  | inl k =>
      simp only [binaryInputCheck, hq]
      intro s
      have hsymm : finProdFinEquiv.symm (finProdFinEquiv (j, s)) = (j, s) :=
        finProdFinEquiv.symm_apply_apply _
      have hdiv : (finProdFinEquiv (j, s)).divNat = j := by
        exact congrArg Prod.fst hsymm
      have hmod : (finProdFinEquiv (j, s)).modNat = s := by
        exact congrArg Prod.snd hsymm
      simp [ binaryLiftMixedView, hq,
           binaryFirstSlot]
  | inr i => simp only [binaryInputCheck, hq]

theorem binaryCodeCheck_liftMixedView
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (view : Fin queryCount → MixedQueryAnswer a)
    (hcompat : V.queryCompatible x R view) :
    ∀ j, binaryCodeCheck V x R (binaryLiftMixedView V x R view) j := by
  intro j
  cases hq : V.query x R j with
  | inl k => simp [binaryCodeCheck, hq]
  | inr i =>
      have hj : ∃ π, view j = Sum.inr π := by
        simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hcompat j
      rcases hj with ⟨π, hπ⟩
      simp only [binaryCodeCheck, hq]
      intro bit
      have hsymm : finProdFinEquiv.symm (finProdFinEquiv (j, Fin.natAdd a bit)) =
          (j, Fin.natAdd a bit) := finProdFinEquiv.symm_apply_apply _
      have hdiv : (finProdFinEquiv (j, Fin.natAdd a bit)).divNat = j := by
        exact congrArg Prod.fst hsymm
      have hmod : (finProdFinEquiv (j, Fin.natAdd a bit)).modNat = Fin.natAdd a bit := by
        exact congrArg Prod.snd hsymm
      simp [ binaryLiftMixedView, hq, hπ,
         ]

theorem binaryAcceptLocal_liftMixedView
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (view : Fin queryCount → MixedQueryAnswer a)
    (hcompat : V.queryCompatible x R view)
    (haccept : V.acceptLocal x R view) :
    binaryAcceptLocal V hA x R (binaryLiftMixedView V x R view) := by
  refine ⟨?_, binaryInputCheck_liftMixedView V hA x R view,
    binaryCodeCheck_liftMixedView V x R view hcompat⟩
  rw [binaryMixedAnswer_liftMixedView V hA x R view hcompat]
  exact haccept

theorem binaryAcceptLocal_nonempty_of_mixed_nonempty
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (h : Set.Nonempty {w | V.acceptLocal x R w ∧ V.queryCompatible x R w}) :
    Set.Nonempty {c | binaryAcceptLocal V hA x R c} := by
  rcases h with ⟨view, hview⟩
  exact ⟨binaryLiftMixedView V x R view,
    binaryAcceptLocal_liftMixedView V hA x R view hview.2 hview.1⟩

theorem factor_mul_distanceToCode_le
    {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
    {C : Set (I → A)} {D : Set (J → B)}
    {r : I → A} {q : J → B} {β : ℝ} (hβ : 0 ≤ β)
    (hD_to_C : D.Nonempty → C.Nonempty)
    (hpoint : ∀ c ∈ C, ∃ d ∈ D,
      β * RobustLTC.relativeDistance q d ≤ RobustLTC.relativeDistance r c) :
    β * RobustLTC.distanceToCode D q ≤ RobustLTC.distanceToCode C r := by
  classical
  by_cases hD : D.Nonempty
  · have hC : C.Nonempty := hD_to_C hD
    obtain ⟨c, hc, hclosest⟩ := RobustLTC.Proximity.exists_closest_word hC
    rcases hpoint c hc with ⟨d, hd, hbound⟩
    calc
      β * RobustLTC.distanceToCode D q ≤
          β * RobustLTC.relativeDistance q d :=
        mul_le_mul_of_nonneg_left (RobustLTC.distanceToCode_le hd) hβ
      _ ≤ RobustLTC.relativeDistance r c := hbound
      _ = RobustLTC.distanceToCode C r := hclosest.symm
  · have hC : ¬ C.Nonempty := by
      intro hC
      obtain ⟨c, hc⟩ := hC
      obtain ⟨d, hd, _⟩ := hpoint c hc
      exact hD ⟨d, hd⟩
    have hCzero : RobustLTC.distanceToCode C r = 0 := by
      unfold RobustLTC.distanceToCode
      dsimp
      split
      · next hC' =>
          exact (hC (by
            rcases hC' with ⟨c, hc⟩
            exact ⟨c, (Finset.mem_filter.mp hc).2⟩)).elim
      · next _ => rfl
    have hDzero : RobustLTC.distanceToCode D q = 0 := by
      unfold RobustLTC.distanceToCode
      dsimp
      split
      · next hD' =>
          exact (hD (by
            rcases hD' with ⟨d, hd⟩
            exact ⟨d, (Finset.mem_filter.mp hd).2⟩)).elim
      · next _ => rfl
    rw [hCzero, hDzero]
    simp

theorem binaryDecodedLocalViewNearest_eq_localView_extracted
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand) :
    binaryDecodedLocalViewNearest V hA x z R =
      V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R := by
  funext j
  cases hq : V.query x R j with
  | inl k =>
      simp [binaryDecodedLocalViewNearest, binaryDecodedAnswerNearest,
        MixedQueryPCPVerifier.localView, binaryExtractInput,
        binaryQueryPosition, hq]
  | inr i =>
      simp [binaryDecodedLocalViewNearest, binaryDecodedAnswerNearest,
        MixedQueryPCPVerifier.localView, binaryDecodedProofNearest, hq]

/-- The block of the binary local view of `z` belonging to original query `j`. -/
def binaryLocalBlockView {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (R : Rand) (j : Fin queryCount) : Fin (a + eccBlockLength a) → Fin 2 :=
  fun s => (binaryProofQueryVerifier V hA).localView x z R
    (finProdFinEquiv (j, s))

/-- The block of a binary answer vector belonging to original query `j`. -/
def binaryAcceptedBlockView {a queryCount : ℕ}
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2)
    (j : Fin queryCount) : Fin (a + eccBlockLength a) → Fin 2 :=
  fun s => answers (finProdFinEquiv (j, s))

theorem encodedBlock_hammingDistance_le
    {a b : ℕ} (w c : Fin (a + b) → Fin 2) :
    RobustLTC.hammingDistance
        (fun j : Fin b => eccFinTwoToBool (w (Fin.natAdd a j)))
        (fun j : Fin b => eccFinTwoToBool (c (Fin.natAdd a j))) ≤
      RobustLTC.hammingDistance w c := by
  classical
  let S : Finset (Fin b) :=
    (Finset.univ : Finset (Fin b)).filter (fun j =>
      eccFinTwoToBool (w (Fin.natAdd a j)) ≠
        eccFinTwoToBool (c (Fin.natAdd a j)))
  let T : Finset (Fin (a + b)) :=
    (Finset.univ : Finset (Fin (a + b))).filter (fun s => w s ≠ c s)
  change S.card ≤ T.card
  apply Finset.card_le_card_of_injOn (Fin.natAdd a)
  · intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h
    apply (Finset.mem_filter.mp hj).2
    rw [h]
  · intro i hi j hj hij
    exact Fin.natAdd_injective b a hij

theorem relativeDistance_finProdFinEquiv_eq_avg_block
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (w c : Fin (q * m) → Fin 2) :
    RobustLTC.relativeDistance w c =
      (1 / (q : ℝ)) * ∑ j : Fin q,
        RobustLTC.relativeDistance
          (fun s : Fin m => w (finProdFinEquiv (j, s)))
          (fun s : Fin m => c (finProdFinEquiv (j, s))) := by
  classical
  have hham : RobustLTC.hammingDistance w c =
      ∑ j : Fin q, RobustLTC.hammingDistance
        (fun s : Fin m => w (finProdFinEquiv (j, s)))
        (fun s : Fin m => c (finProdFinEquiv (j, s))) := by
    have hreindex := RobustLTC.Proximity.hammingDistance_comp_equiv
      (α := Fin q × Fin m) (β := Fin (q * m)) finProdFinEquiv w c
    rw [← hreindex]
    unfold RobustLTC.hammingDistance
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [Finset.card_filter]
  unfold RobustLTC.relativeDistance at ⊢
  rw [hham, Fintype.card_fin, Nat.cast_mul, Nat.cast_sum]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    (∑ j : Fin q, (RobustLTC.hammingDistance
        (fun s : Fin m => w (finProdFinEquiv (j, s)))
        (fun s : Fin m => c (finProdFinEquiv (j, s))) : ℝ)) /
        ((q : ℝ) * (m : ℝ)) =
        (1 / (q : ℝ)) * ∑ j : Fin q,
          ((RobustLTC.hammingDistance
            (fun s : Fin m => w (finProdFinEquiv (j, s)))
            (fun s : Fin m => c (finProdFinEquiv (j, s))) : ℝ) /
            (m : ℝ)) := by
              rw [Finset.sum_div]
              field_simp [hqR.ne', hmR.ne']
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _hj
              field_simp [hmR.ne']
    _ = (1 / (q : ℝ)) * ∑ j : Fin q,
        RobustLTC.relativeDistance
          (fun s : Fin m => w (finProdFinEquiv (j, s)))
          (fun s : Fin m => c (finProdFinEquiv (j, s))) := by
            simp [RobustLTC.relativeDistance]

/-- **The input case of the block bound, undiluted.**

When the queried slot is an *input* slot, every one of the `a + eccBlockLength a` binary
positions of the block carries the same input bit, so a mismatched decoded answer forces the
whole block to change: the relative block distance is `1`, not merely `spielmanRobustFactor a`.
This is why the paper's Lemma 8.11 keeps `Δ_inp ≥ δ - δ'/2` while only the *proof*-side
robustness is a constant factor smaller (its input oracle is already binary). -/
theorem binaryBlockDistance_eq_one_of_input_mixed_ne
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (R : Rand) (c : Fin (binaryQueryCount a queryCount) → Fin 2)
    (hc : binaryAcceptLocal V hA x R c) (j : Fin queryCount) {k : Fin K}
    (hq : V.query x R j = Sum.inl k)
    (hneq : binaryDecodedAnswerNearest V hA x z R j ≠
      binaryMixedAnswer V hA x R c j) :
    (1 : ℝ) ≤
      RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
        (binaryAcceptedBlockView c j) := by
  have hbool :
      eccFinTwoToBool (z (binaryQueryPosition V x R j
        (binaryFirstSlot a hA))) ≠
        eccFinTwoToBool (c (finProdFinEquiv
          (j, binaryFirstSlot a hA))) := by
    intro heq
    apply hneq
    simp [binaryDecodedAnswerNearest, binaryMixedAnswer, hq, heq]
  have hdiff : ∀ s : Fin (a + eccBlockLength a),
      (binaryLocalBlockView V hA x z R j) s ≠
        (binaryAcceptedBlockView c j) s := by
    intro s heq
    apply hbool
    have hcst : ∀ s : Fin (a + eccBlockLength a),
        c (finProdFinEquiv (j, s)) =
          c (finProdFinEquiv (j, binaryFirstSlot a hA)) := by
      simpa [binaryInputCheck, hq] using hc.2.1 j
    have hcst := hcst s
    have hsymm : finProdFinEquiv.symm (finProdFinEquiv (j, s)) = (j, s) :=
      finProdFinEquiv.symm_apply_apply _
    have hdiv : (finProdFinEquiv (j, s)).divNat = j := by
      exact congrArg Prod.fst hsymm
    have hmod : (finProdFinEquiv (j, s)).modNat = s := by
      exact congrArg Prod.snd hsymm
    have heq' :
        (binaryProofQueryVerifier V hA).localView x z R
            (finProdFinEquiv (j, s)) = c (finProdFinEquiv (j, s)) := by
      simpa [binaryLocalBlockView, binaryAcceptedBlockView,
        binaryProofQueryVerifier, binaryQueryPosition, hq,
        finProdFinEquiv_symm_apply, hdiv, hmod] using heq
    have hcs := heq'.trans hcst
    simpa [binaryLocalBlockView, binaryAcceptedBlockView,
      binaryProofQueryVerifier, binaryQueryPosition, hq,
      PCP.QueryPCPVerifier.localView,
      finProdFinEquiv_symm_apply, hdiv, hmod] using
      congrArg eccFinTwoToBool hcs
  have hham :
      RobustLTC.hammingDistance (binaryLocalBlockView V hA x z R j)
        (binaryAcceptedBlockView c j) =
        a + eccBlockLength a := by
    unfold RobustLTC.hammingDistance
    have hfilter :
        (Finset.univ : Finset (Fin (a + eccBlockLength a))).filter
            (fun s => binaryLocalBlockView V hA x z R j s ≠
              binaryAcceptedBlockView c j s) = Finset.univ :=
      Finset.filter_eq_self.mpr (by
        intro s hs
        exact hdiff s)
    rw [hfilter, Finset.card_univ, Fintype.card_fin]
  unfold RobustLTC.relativeDistance
  rw [hham, Fintype.card_fin]
  have htotal : 0 < (a + eccBlockLength a : ℝ) := by
    exact_mod_cast (Nat.add_pos_left hA _)
  have hratio :
      (a + eccBlockLength a : ℝ) /
          (a + eccBlockLength a : ℝ) = 1 := by
    exact div_self (ne_of_gt htotal)
  simpa [Nat.cast_add] using hratio.ge


theorem binaryBlockDistance_ge_factor_of_mixed_ne
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (R : Rand) (c : Fin (binaryQueryCount a queryCount) → Fin 2)
    (hc : binaryAcceptLocal V hA x R c) (j : Fin queryCount)
    (hneq : binaryDecodedAnswerNearest V hA x z R j ≠
      binaryMixedAnswer V hA x R c j) :
    spielmanRobustFactor a ≤
      RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
        (binaryAcceptedBlockView c j) := by
  cases hq : V.query x R j with
  | inl k =>
      exact le_trans spielmanRobustFactor_le_one
        (binaryBlockDistance_eq_one_of_input_mixed_ne V hA x z R c hc j hq hneq)
  | inr i =>
      let hπ : Fin a → Bool := fun bit =>
        eccFinTwoToBool (c (finProdFinEquiv
          (j, Fin.castAdd (eccBlockLength a) bit)))
      have hneqπ : nearestSpielmanMessage a
          (fun bit => eccFinTwoToBool
            (z (Fin.natAdd K (encodedBitPosition a proofLen i bit)))) ≠ hπ := by
        intro heq
        apply hneq
        simp only [binaryDecodedAnswerNearest, binaryMixedAnswer, hq]
        congr 1
      by_contra hclose
      have hclose' :
          RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
            (binaryAcceptedBlockView c j) <
            spielmanRobustFactor a := lt_of_not_ge hclose
      have htotal : 0 < (a + eccBlockLength a : ℝ) := by
        exact_mod_cast (Nat.add_pos_left hA _)
      have hham_lt :
          (RobustLTC.hammingDistance (binaryLocalBlockView V hA x z R j)
            (binaryAcceptedBlockView c j) : ℝ) <
            spielmanRobustFactor a * (a + eccBlockLength a : ℝ) := by
        unfold RobustLTC.relativeDistance at hclose'
        rw [Fintype.card_fin] at hclose'
        have hscaled := (div_lt_iff₀ htotal).mp (by
          simpa [Nat.cast_add] using hclose')
        simpa [Nat.cast_add] using hscaled
      have henc_le :
          RobustLTC.hammingDistance
            (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
              ((binaryLocalBlockView V hA x z R j) (Fin.natAdd a bit)))
            (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
              ((binaryAcceptedBlockView c j) (Fin.natAdd a bit))) ≤
          RobustLTC.hammingDistance (binaryLocalBlockView V hA x z R j)
            (binaryAcceptedBlockView c j) := by
        exact encodedBlock_hammingDistance_le
          (binaryLocalBlockView V hA x z R j)
          (binaryAcceptedBlockView c j)
      have henc_close :
          (RobustLTC.hammingDistance
            (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
              (z (Fin.natAdd K (encodedBitPosition a proofLen i bit))))
            (spielmanECCFamily.encode a hπ) : ℝ) <
            spielmanECCFamily.distance * (eccBlockLength a : ℝ) / 2 := by
        have hcode : ∀ bit : Fin (eccBlockLength a),
            eccFinTwoToBool (c (finProdFinEquiv (j, Fin.natAdd a bit))) =
              spielmanECCFamily.encode a hπ bit := by
          simpa [binaryCodeCheck, hq, hπ] using hc.2.2 j
        have henc_eq :
            (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
              ((binaryAcceptedBlockView c j) (Fin.natAdd a bit))) =
            spielmanECCFamily.encode a hπ := by
          funext bit
          simpa [binaryAcceptedBlockView, binaryProofQueryVerifier,
            binaryQueryPosition, hq] using hcode bit
        rw [← henc_eq]
        have hle := henc_le
        have hfactor := spielmanRobustFactor_mul_block_le hA
        have hlocal_eq :
            (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
              ((binaryLocalBlockView V hA x z R j) (Fin.natAdd a bit))) =
              (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
                (z (Fin.natAdd K (encodedBitPosition a proofLen i bit)))) := by
          funext bit
          have hsymm : finProdFinEquiv.symm (finProdFinEquiv
              (j, Fin.natAdd a bit)) = (j, Fin.natAdd a bit) :=
            finProdFinEquiv.symm_apply_apply _
          have hdiv : (finProdFinEquiv (j, Fin.natAdd a bit)).divNat = j := by
            exact congrArg Prod.fst hsymm
          have hmod : (finProdFinEquiv (j, Fin.natAdd a bit)).modNat =
              Fin.natAdd a bit := by
            exact congrArg Prod.snd hsymm
          simp [binaryLocalBlockView, binaryProofQueryVerifier,
            binaryQueryPosition, hq, PCP.QueryPCPVerifier.localView,
             ]
        have hleR :
            (RobustLTC.hammingDistance
              (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
                (z (Fin.natAdd K (encodedBitPosition a proofLen i bit))))
              (fun bit : Fin (eccBlockLength a) => eccFinTwoToBool
                ((binaryAcceptedBlockView c j) (Fin.natAdd a bit))) : ℝ) ≤
              RobustLTC.hammingDistance (binaryLocalBlockView V hA x z R j)
                (binaryAcceptedBlockView c j) := by
          rw [← hlocal_eq]
          exact_mod_cast hle
        exact lt_of_le_of_lt hleR (lt_of_lt_of_le hham_lt hfactor)
      exact hneqπ (nearestSpielmanMessage_eq_of_close hA _ _ henc_close)

theorem binaryLocalRelativeDistance_ge_factor_mul_mixed
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (c : Fin (binaryQueryCount a queryCount) → Fin 2)
    (hc : binaryAcceptLocal V hA x R c) :
    spielmanRobustFactor a *
        RobustLTC.relativeDistance (binaryDecodedLocalViewNearest V hA x z R)
          (fun j => binaryMixedAnswer V hA x R c j) ≤
      RobustLTC.relativeDistance
        ((binaryProofQueryVerifier V hA).localView x z R) c := by
  let mixedView := binaryDecodedLocalViewNearest V hA x z R
  let mixedAccepted := fun j => binaryMixedAnswer V hA x R c j
  have hblock : ∀ j : Fin queryCount,
      spielmanRobustFactor a * (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0) ≤
        RobustLTC.relativeDistance
          (binaryLocalBlockView V hA x z R j)
          (binaryAcceptedBlockView c j) := by
    intro j
    by_cases h : mixedView j = mixedAccepted j
    · simp [h]
      exact RobustLTC.relativeDistance_nonneg _ _
    · have hpoint := binaryBlockDistance_ge_factor_of_mixed_ne
        V hA x z R c hc j
          (by simpa [mixedView, mixedAccepted, binaryDecodedLocalViewNearest] using h)
      simpa [h] using hpoint
  have hham : RobustLTC.hammingDistance mixedView mixedAccepted =
      ∑ j : Fin queryCount, if mixedView j ≠ mixedAccepted j then 1 else 0 := by
    unfold RobustLTC.hammingDistance
    rw [Finset.card_filter]
  have hmixed :
      RobustLTC.relativeDistance mixedView mixedAccepted =
        (1 / (queryCount : ℝ)) * ∑ j : Fin queryCount,
          (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0) := by
    unfold RobustLTC.relativeDistance
    rw [hham, Fintype.card_fin, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    ring
  have hprod := relativeDistance_finProdFinEquiv_eq_avg_block hQ
    (Nat.add_pos_left hA (eccBlockLength a))
    ((binaryProofQueryVerifier V hA).localView x z R) c
  have hblocksum :
      (∑ j : Fin queryCount,
        RobustLTC.relativeDistance
          (binaryLocalBlockView V hA x z R j)
          (binaryAcceptedBlockView c j)) =
        ∑ j : Fin queryCount,
          RobustLTC.relativeDistance
            (fun s : Fin (a + eccBlockLength a) =>
              ((binaryProofQueryVerifier V hA).localView x z R)
                (finProdFinEquiv (j, s)))
            (fun s : Fin (a + eccBlockLength a) =>
              c (finProdFinEquiv (j, s))) := by
    rfl
  have hsum :
      (∑ j : Fin queryCount,
        spielmanRobustFactor a *
          (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0)) ≤
        ∑ j : Fin queryCount,
          RobustLTC.relativeDistance
            (binaryLocalBlockView V hA x z R j)
            (binaryAcceptedBlockView c j) :=
    Finset.sum_le_sum (fun j _hj => hblock j)
  rw [hmixed]
  calc
    spielmanRobustFactor a *
          (1 / (queryCount : ℝ) *
            ∑ j : Fin queryCount,
              (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0)) =
        1 / (queryCount : ℝ) *
          (∑ j : Fin queryCount,
            spielmanRobustFactor a *
              (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0)) := by
      calc
        spielmanRobustFactor a *
              (1 / (queryCount : ℝ) *
                ∑ j : Fin queryCount,
                  (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0)) =
            1 / (queryCount : ℝ) *
              (spielmanRobustFactor a *
                ∑ j : Fin queryCount,
                  (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0)) := by
          ring
        _ = 1 / (queryCount : ℝ) *
              ∑ j : Fin queryCount,
                spielmanRobustFactor a *
                  (if mixedView j ≠ mixedAccepted j then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
    _ ≤ 1 / (queryCount : ℝ) *
          ∑ j : Fin queryCount,
            RobustLTC.relativeDistance
              (binaryLocalBlockView V hA x z R j)
              (binaryAcceptedBlockView c j) := by
      gcongr
    _ = 1 / (queryCount : ℝ) *
          ∑ j : Fin queryCount,
            RobustLTC.relativeDistance
              (fun s : Fin (a + eccBlockLength a) =>
                ((binaryProofQueryVerifier V hA).localView x z R)
                  (finProdFinEquiv (j, s)))
              (fun s : Fin (a + eccBlockLength a) => c (finProdFinEquiv (j, s))) := by
      rw [hblocksum]
    _ = RobustLTC.relativeDistance
          ((binaryProofQueryVerifier V hA).localView x z R) c := by
      simpa [binaryQueryCount] using hprod.symm

/-- Local distance transfer for one random string: `spielmanRobustFactor a` times the distance of
the decoded mixed view to the accepted compatible views is at most the binary local distance. -/
theorem binaryLocalDistToAccept_ge_factor_mul_mixed
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand) :
    spielmanRobustFactor a *
        MixedQueryPCPVerifier.localDistToAccept V x
          (binaryDecodedLocalViewNearest V hA x z R) R ≤
      binaryLocalDistToAccept V hA x z R := by
  unfold MixedQueryPCPVerifier.localDistToAccept binaryLocalDistToAccept
  apply factor_mul_distanceToCode_le (β := spielmanRobustFactor a)
    (C := {c | binaryAcceptLocal V hA x R c})
    (D := {w | V.acceptLocal x R w ∧ V.queryCompatible x R w})
    (r := (binaryProofQueryVerifier V hA).localView x z R)
    (q := binaryDecodedLocalViewNearest V hA x z R)
  · exact spielmanRobustFactor_nonneg
  · intro hD
    exact binaryAcceptLocal_nonempty_of_mixed_nonempty V hA x R hD
  · intro c hc
    refine ⟨fun j => binaryMixedAnswer V hA x R c j, ?_, ?_⟩
    · have hc' : V.acceptLocal x R (fun j => binaryMixedAnswer V hA x R c j) :=
        (show binaryAcceptLocal V hA x R c from hc).1
      exact ⟨hc', MixedQueryPCPVerifier.binaryMixedAnswer_queryCompatible V hA x R c⟩
    · exact binaryLocalRelativeDistance_ge_factor_mul_mixed
        V hA hQ x z R c hc

/-! ### The input part of the local view carries no ECC dilution

`binaryLocalDistToAccept_ge_factor_mul_mixed` charges `spielmanRobustFactor a` to *every* queried
slot.  That is right for proof slots (their `a` bits are an ECC block that must be decoded), but
wrong for input slots: `binaryBlockDistance_eq_one_of_input_mixed_ne` shows that a mismatched
input slot forces its whole block to change.  The lemmas below turn this into a lower bound on
the binary local distance without the factor, which the §8.3 weighting needs so that the input
part of the robustness threshold does not lose the constant.  (In the paper this is the
difference between Lemma 8.11's `Δ_inp ≥ δ - δ'/2` and its proof-side `ρ'`, which alone is
"a constant factor smaller".) -/

theorem le_distanceToCode_of_forall
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (RobustLTC.Word Index Alphabet)} {r : RobustLTC.Word Index Alphabet} {t : ℝ}
    (hC : C.Nonempty)
    (hpoint : ∀ c ∈ C, t ≤ RobustLTC.relativeDistance r c) :
    t ≤ RobustLTC.distanceToCode C r := by
  obtain ⟨c, hc, hclosest⟩ := RobustLTC.Proximity.exists_closest_word (C := C) (r := r) hC
  rw [hclosest]
  exact hpoint c hc

/-- Every mismatched **input** slot contributes a full block to the binary relative distance. -/
theorem binaryLocalRelativeDistance_ge_inputMismatchCount
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (c : Fin (binaryQueryCount a queryCount) → Fin 2)
    (hc : binaryAcceptLocal V hA x R c)
    (S : Finset (Fin queryCount))
    (hS : ∀ j ∈ S, (∃ k : Fin K, V.query x R j = Sum.inl k) ∧
      binaryDecodedLocalViewNearest V hA x z R j ≠ binaryMixedAnswer V hA x R c j) :
    (S.card : ℝ) / (queryCount : ℝ) ≤
      RobustLTC.relativeDistance ((binaryProofQueryVerifier V hA).localView x z R) c := by
  classical
  have hQ' : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hQ
  have hnonneg : ∀ j : Fin queryCount, 0 ≤
      RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
        (binaryAcceptedBlockView c j) := fun j => RobustLTC.relativeDistance_nonneg _ _
  have hblock : ∀ j ∈ S, (1 : ℝ) ≤
      RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
        (binaryAcceptedBlockView c j) := by
    intro j hj
    obtain ⟨⟨k, hk⟩, hne⟩ := hS j hj
    exact binaryBlockDistance_eq_one_of_input_mixed_ne V hA x z R c hc j hk
      (by simpa [binaryDecodedLocalViewNearest] using hne)
  have hsum : (S.card : ℝ) ≤ ∑ j : Fin queryCount,
      RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
        (binaryAcceptedBlockView c j) := by
    calc
      (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ S, RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
            (binaryAcceptedBlockView c j) := Finset.sum_le_sum hblock
      _ ≤ ∑ j : Fin queryCount,
            RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
              (binaryAcceptedBlockView c j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun j _ _ => hnonneg j)
  have hprod := relativeDistance_finProdFinEquiv_eq_avg_block hQ
    (Nat.add_pos_left hA (eccBlockLength a))
    ((binaryProofQueryVerifier V hA).localView x z R) c
  have hblocksum :
      (∑ j : Fin queryCount,
        RobustLTC.relativeDistance
          (binaryLocalBlockView V hA x z R j)
          (binaryAcceptedBlockView c j)) =
        ∑ j : Fin queryCount,
          RobustLTC.relativeDistance
            (fun s : Fin (a + eccBlockLength a) =>
              ((binaryProofQueryVerifier V hA).localView x z R)
                (finProdFinEquiv (j, s)))
            (fun s : Fin (a + eccBlockLength a) =>
              c (finProdFinEquiv (j, s))) := rfl
  calc
    (S.card : ℝ) / (queryCount : ℝ) = 1 / (queryCount : ℝ) * (S.card : ℝ) := by ring
    _ ≤ 1 / (queryCount : ℝ) * ∑ j : Fin queryCount,
          RobustLTC.relativeDistance (binaryLocalBlockView V hA x z R j)
            (binaryAcceptedBlockView c j) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / (queryCount : ℝ) * ∑ j : Fin queryCount,
          RobustLTC.relativeDistance
            (fun s : Fin (a + eccBlockLength a) =>
              ((binaryProofQueryVerifier V hA).localView x z R)
                (finProdFinEquiv (j, s)))
            (fun s : Fin (a + eccBlockLength a) =>
              c (finProdFinEquiv (j, s))) := by
      rw [hblocksum]
    _ = RobustLTC.relativeDistance ((binaryProofQueryVerifier V hA).localView x z R) c := by
      simpa [binaryQueryCount] using hprod.symm

/-- Local distance transfer for the input slots: if, for every accepted compatible mixed view
`d`, the fraction of input slots where the decoded view differs from `d` is at least `t`, then
the binary local distance is at least `t`, with no factor `spielmanRobustFactor a`. -/
theorem binaryLocalDistToAccept_ge_of_inputMismatch
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    {t : ℝ}
    (hD : Set.Nonempty {w | V.acceptLocal x R w ∧ V.queryCompatible x R w})
    (hpoint : ∀ d : Fin queryCount → MixedQueryAnswer a,
      V.acceptLocal x R d → V.queryCompatible x R d →
      t ≤ (((Finset.univ : Finset (Fin queryCount)).filter (fun j =>
            (∃ k : Fin K, V.query x R j = Sum.inl k) ∧
            binaryDecodedLocalViewNearest V hA x z R j ≠ d j)).card : ℝ) /
          (queryCount : ℝ)) :
    t ≤ binaryLocalDistToAccept V hA x z R := by
  classical
  have hC : Set.Nonempty {c | binaryAcceptLocal V hA x R c} :=
    binaryAcceptLocal_nonempty_of_mixed_nonempty V hA x R hD
  unfold binaryLocalDistToAccept
  refine le_distanceToCode_of_forall hC ?_
  intro c hc
  have hcc : binaryAcceptLocal V hA x R c := hc
  have hacc : V.acceptLocal x R (fun j => binaryMixedAnswer V hA x R c j) := hcc.1
  have hcompat : V.queryCompatible x R (fun j => binaryMixedAnswer V hA x R c j) :=
    MixedQueryPCPVerifier.binaryMixedAnswer_queryCompatible V hA x R c
  refine le_trans (hpoint _ hacc hcompat) ?_
  exact binaryLocalRelativeDistance_ge_inputMismatchCount V hA hQ x z R c hcc _
    (fun j hj => by simpa using (Finset.mem_filter.mp hj).2)

/-- Robust soundness of the binary verifier (Lemma 2.13): if the mixed verifier has robust
soundness `ρ`, then for every binary oracle `z` whose input part is `δ`-far from `L x`, the
expected binary local distance is at least `spielmanRobustFactor a * ρ`. -/
theorem MixedPCPPVerifier.binary_robustSoundness
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {δ s ρ : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hA : 0 < a) (hQ : 0 < queryCount)
    (hrobust : V.RobustSoundness ρ) :
    ∀ x z, (∀ y', L x y' → δ ≤
      RobustLTC.relativeDistance (binaryExtractInput z) y') →
      spielmanRobustFactor a * ρ ≤
        Probability.avg (fun R => binaryLocalDistToAccept V.toQueryVerifier hA x z R) := by
  intro x z hfar
  have hβ : 0 ≤ spielmanRobustFactor a := spielmanRobustFactor_nonneg
  have hmixed :
      ρ ≤ Probability.avg (fun R =>
        MixedQueryPCPVerifier.localDistToAccept V.toQueryVerifier x
          (V.toQueryVerifier.localView x (binaryExtractInput z)
            (binaryDecodedProofNearest z) R) R) := by
    simpa [binaryDecodedLocalViewNearest_eq_localView_extracted
      V.toQueryVerifier hA x z] using
      hrobust x (binaryExtractInput z) hfar (binaryDecodedProofNearest z)
  have hpoint : ∀ R,
      spielmanRobustFactor a *
          MixedQueryPCPVerifier.localDistToAccept V.toQueryVerifier x
            (V.toQueryVerifier.localView x (binaryExtractInput z)
              (binaryDecodedProofNearest z) R) R ≤
        binaryLocalDistToAccept V.toQueryVerifier hA x z R := by
    intro R
    rw [← binaryDecodedLocalViewNearest_eq_localView_extracted
      V.toQueryVerifier hA x z R]
    exact binaryLocalDistToAccept_ge_factor_mul_mixed
      V.toQueryVerifier hA hQ x z R
  calc
    spielmanRobustFactor a * ρ ≤ spielmanRobustFactor a *
        Probability.avg (fun R =>
          MixedQueryPCPVerifier.localDistToAccept V.toQueryVerifier x
            (V.toQueryVerifier.localView x (binaryExtractInput z)
              (binaryDecodedProofNearest z) R) R) :=
      mul_le_mul_of_nonneg_left hmixed hβ
    _ = Probability.avg (fun R => spielmanRobustFactor a *
        MixedQueryPCPVerifier.localDistToAccept V.toQueryVerifier x
          (V.toQueryVerifier.localView x (binaryExtractInput z)
            (binaryDecodedProofNearest z) R) R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept V.toQueryVerifier hA x z R) :=
      Probability.avg_le_avg hpoint

/-- The pair of proof-oracle blocks used by the binary-alphabet transformation. -/
def spielmanAugmentedProofOracle (a K : ℕ)
    (π : Fin K → Fin a → Bool) :
    (Fin K → Fin a → Bool) ×
      (Fin K → Fin (spielmanECCFamily.blockLength a) → Bool) :=
  (π, fun i => spielmanECCFamily.encode a (π i))

/-- The encoded proof-oracle component, indexed by the original proof position. -/
def spielmanEncodedProofOracle (a K : ℕ) (π : Fin K → Fin a → Bool) :
    Fin K → Fin (spielmanECCFamily.blockLength a) → Bool :=
  (spielmanAugmentedProofOracle a K π).2

/-- The Spielman encoding circuit computes the encoded proof oracle. -/
theorem spielmanEncodedProofCircuit_eval (a K : ℕ) (π : Fin K → Fin a → Bool) (i : Fin K) :
    (spielmanECCFamily.circuit a).evalOutputs (π i) =
      spielmanEncodedProofOracle a K π i := by
  simpa [spielmanEncodedProofOracle, spielmanAugmentedProofOracle] using
    spielmanECCFamily.circuit_eval a (π i)

theorem spielmanEncodedProofCircuit_size_le (a : ℕ) :
    (spielmanECCFamily.circuit a).size ≤ spielmanECCFamily.circuitExpansion * a := by
  exact spielmanECCFamily.circuit_size_le a

/-- Distinct original proof symbols remain a constant distance apart in the encoded oracle. -/
theorem spielmanEncodedProofOracle_relativeDistance (a K : ℕ)
    (π π' : Fin K → Fin a → Bool) (i : Fin K) (h : π i ≠ π' i) :
    spielmanECCFamily.distance ≤
      RobustLTC.relativeDistance (spielmanEncodedProofOracle a K π i)
        (spielmanEncodedProofOracle a K π' i) := by
  simpa [spielmanEncodedProofOracle, spielmanAugmentedProofOracle] using
    spielmanECCFamily.minRelativeDistance a (π i) (π' i) h

end

end
end PCP.BGHSV04
