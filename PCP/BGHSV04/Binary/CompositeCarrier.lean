import PCP.BGHSV04.Binary.ExactWeightedQuery
import PCP.BGHSV04.Binary.SymbolLift
import PCP.BGHSV04.Binary.SlotDistance
import PCP.RobustLTC.MProduct

/-!
# Blockwise decomposition of the weighted binary verifier

`PCP.BGHSV04.Binary.SlotDistance` proves the abstract consequence of a blockwise
decomposition: if the accepting set of a verifier is, for each accepting base local view `lv`,
the set of words whose `j`-block lies in `E lv (σ j)`, then a uniform slot map and a balanced one
give distances within `1 / L` of each other.

This file proves the decomposition itself for the binary verifier of the dummy-padded weighted
form of the §8.3 construction,

```
binaryProofQueryVerifier ∘ exactWeightedMixedQueryVerifier ∘ symbolQueryLift
```

applied to any *slot-pullback* base verifier, i.e. one whose query is `P ∘ σ` and whose local
predicate is `∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q)`; the main result is
`binaryLocalDistToAccept_eq_distanceToCode_slotCode`.

Every clause of the composite local predicate

* `V.acceptLocal` composed with `exactWeightedBaseView`, i.e. `mixedAnswerCompatible` and
  `mixedSymbolAnswer … = lv (σ j)`,
* `exactWeightedQueryCompatible` and `exactWeightedActiveAgreement`,
* `binaryInputCheck` and `binaryCodeCheck`,

is indexed by an interface query `j`, reads only the `C = (inputRepeat + proofRepeat) *
(a + eccBlockLength a)` binary positions of the `j`-th block, and depends on `j` only through the
mixed target `symbolQueryTarget (P (σ j))` and the base answer `lv (σ j)`.  Hence the whole
predicate is `∃ lv, Acc lv ∧ ∀ j, BlockAccept (symbolQueryTarget (P (σ j))) (lv (σ j)) (block j)`,
which is `PCP.BGHSV04.BlockSlot.slotCode` after regrouping the composite index
`Fin (Q * (inputRepeat + proofRepeat) * (a + eccBlockLength a))` as `Fin Q × Fin C`.

The statements here are exact identities, with no distance bounds; they are applied in
`PCP.BGHSV04.Bundle.PCPP.BalancedRobustness`.
-/

namespace PCP.BGHSV04
section
namespace BlockComposite

open PCP
open PCP.RobustLTC
open Codes.Spielman

noncomputable section

/-! ### 1. Regrouping the composite binary index -/

/-- The composite binary interface index `Fin (Q * C₁ * C₂)`, regrouped as an interface query
together with a position inside its block of width `C₁ * C₂`. -/
def blockEquiv (Q C₁ C₂ : ℕ) : Fin (Q * C₁ * C₂) ≃ Fin Q × Fin (C₁ * C₂) :=
  (finProdFinEquiv (m := Q * C₁) (n := C₂)).symm.trans
    (((finProdFinEquiv (m := Q) (n := C₁)).symm.prodCongr (Equiv.refl (Fin C₂))).trans
      ((Equiv.prodAssoc (Fin Q) (Fin C₁) (Fin C₂)).trans
        ((Equiv.refl (Fin Q)).prodCongr (finProdFinEquiv (m := C₁) (n := C₂)))))

@[simp]
theorem blockEquiv_symm_apply (Q C₁ C₂ : ℕ) (j : Fin Q) (c : Fin C₁) (s : Fin C₂) :
    (blockEquiv Q C₁ C₂).symm (j, finProdFinEquiv (c, s)) =
      finProdFinEquiv (finProdFinEquiv (j, c), s) := by
  simp [blockEquiv]

/-- The number of binary positions attached to one interface query. -/
abbrev binaryBlockWidth (a inputRepeat proofRepeat : ℕ) : ℕ :=
  (inputRepeat + proofRepeat) * (a + eccBlockLength a)

/-- `blockEquiv` at the composite binary interface, with the index type spelled the way
`binaryLocalDistToAccept` spells it. -/
def binaryBlockEquiv (Q a inputRepeat proofRepeat : ℕ) :
    Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) ≃
      Fin Q × Fin (binaryBlockWidth a inputRepeat proofRepeat) :=
  blockEquiv Q (inputRepeat + proofRepeat) (a + eccBlockLength a)

@[simp]
theorem binaryBlockEquiv_symm_apply (Q a inputRepeat proofRepeat : ℕ) (j : Fin Q)
    (c : Fin (inputRepeat + proofRepeat)) (s : Fin (a + eccBlockLength a)) :
    (binaryBlockEquiv Q a inputRepeat proofRepeat).symm (j, finProdFinEquiv (c, s)) =
      finProdFinEquiv (finProdFinEquiv (j, c), s) :=
  blockEquiv_symm_apply Q (inputRepeat + proofRepeat) (a + eccBlockLength a) j c s

/-! ### 2. The per-block data of the weighted binary verifier -/

variable {K proofLen a : ℕ}

/-- The binary position that bit `b` of a read addresses, as a function of the mixed target
the read resolves to; this is the body of `binaryQueryPosition` as a function of the target. -/
def targetBitPosition (K proofLen a : ℕ) :
    MixedQueryTarget K proofLen → Fin (a + eccBlockLength a) →
      Fin (K + binaryProofLength a proofLen)
  | Sum.inl k, _ => Fin.castAdd (binaryProofLength a proofLen) k
  | Sum.inr i, s =>
      Fin.natAdd K
        (Fin.addCases (fun bit => originalBitPosition a proofLen i bit)
          (fun bit => encodedBitPosition a proofLen i bit) s)

theorem binaryQueryPosition_eq {X Rand : Type*} {queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (j : Fin queryCount) (s : Fin (a + eccBlockLength a)) :
    binaryQueryPosition V x R j s = targetBitPosition K proofLen a (V.query x R j) s := by
  cases hq : V.query x R j with
  | inl k => simp [binaryQueryPosition, targetBitPosition, hq]
  | inr i => simp [binaryQueryPosition, targetBitPosition, hq]

/-- The mixed target that weighting copy `c` of an interface query with target `tgt` resolves to;
this is the body of `exactWeightedQuery` as a function of the target. -/
def weightedTarget (hK : 0 < K) (hProofLen : 0 < proofLen) (inputRepeat proofRepeat : ℕ)
    (tgt : MixedQueryTarget K proofLen) (c : Fin (inputRepeat + proofRepeat)) :
    MixedQueryTarget K proofLen :=
  if (c : ℕ) < inputRepeat then
    match tgt with
    | Sum.inl k => Sum.inl k
    | Sum.inr _ => Sum.inl ⟨0, hK⟩
  else
    match tgt with
    | Sum.inl _ => Sum.inr ⟨0, hProofLen⟩
    | Sum.inr p => Sum.inr p

theorem exactWeightedQuery_eq {X Rand : Type*} {queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen) (x : X) (R : Rand)
    (q : Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :
    exactWeightedQuery V hK hProofLen x R q =
      weightedTarget hK hProofLen inputRepeat proofRepeat
        (V.query x R (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2 := rfl

/-- The copy index at which the weighting places the *active* copy of an interface query. -/
def activeCopy {inputRepeat proofRepeat : ℕ} (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat) (tgt : MixedQueryTarget K proofLen) :
    Fin (inputRepeat + proofRepeat) :=
  match tgt with
  | Sum.inl _ => weightedInputCopy inputRepeat proofRepeat hInput
  | Sum.inr _ => weightedProofCopy inputRepeat proofRepeat hInput hProof

variable {inputRepeat proofRepeat : ℕ}

/-- The mixed answer decoded from copy `c` of a block. -/
def copyAnswer (hK : 0 < K) (hProofLen : 0 < proofLen) (hA : 0 < a)
    (tgt : MixedQueryTarget K proofLen)
    (β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2)
    (c : Fin (inputRepeat + proofRepeat)) : MixedQueryAnswer a :=
  match weightedTarget hK hProofLen inputRepeat proofRepeat tgt c with
  | Sum.inl _ => Sum.inl (eccFinTwoToBool (β (finProdFinEquiv (c, binaryFirstSlot a hA))))
  | Sum.inr _ =>
      Sum.inr fun bit =>
        eccFinTwoToBool (β (finProdFinEquiv (c, Fin.castAdd (eccBlockLength a) bit)))

/-- `binaryInputCheck`, restricted to copy `c` of a block. -/
def copyInputCheck (hK : 0 < K) (hProofLen : 0 < proofLen) (hA : 0 < a)
    (tgt : MixedQueryTarget K proofLen)
    (β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2)
    (c : Fin (inputRepeat + proofRepeat)) : Prop :=
  match weightedTarget hK hProofLen inputRepeat proofRepeat tgt c with
  | Sum.inl _ =>
      ∀ s : Fin (a + eccBlockLength a),
        β (finProdFinEquiv (c, s)) = β (finProdFinEquiv (c, binaryFirstSlot a hA))
  | Sum.inr _ => True

/-- `binaryCodeCheck`, restricted to copy `c` of a block. -/
def copyCodeCheck (hK : 0 < K) (hProofLen : 0 < proofLen)
    (tgt : MixedQueryTarget K proofLen)
    (β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2)
    (c : Fin (inputRepeat + proofRepeat)) : Prop :=
  match weightedTarget hK hProofLen inputRepeat proofRepeat tgt c with
  | Sum.inl _ => True
  | Sum.inr _ =>
      ∀ bit : Fin (eccBlockLength a),
        eccFinTwoToBool (β (finProdFinEquiv (c, Fin.natAdd a bit))) =
          spielmanECCFamily.encode a
            (fun originalBit =>
              eccFinTwoToBool (β (finProdFinEquiv (c, Fin.castAdd (eccBlockLength a) originalBit))))
            bit

/-- `exactWeightedActiveAgreement`, restricted to one block. -/
def blockAgreement (hK : 0 < K) (hProofLen : 0 < proofLen) (hA : 0 < a)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (tgt : MixedQueryTarget K proofLen)
    (β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2) : Prop :=
  ∀ c : Fin (inputRepeat + proofRepeat),
    (match tgt with
      | Sum.inl _ => (c : ℕ) < inputRepeat
      | Sum.inr _ => inputRepeat ≤ (c : ℕ)) →
      copyAnswer hK hProofLen hA tgt β c =
        copyAnswer hK hProofLen hA tgt β (activeCopy hInput hProof tgt)

/-- **The per-block acceptance predicate of the weighted binary verifier.**

A binary block `β` of width `(inputRepeat + proofRepeat) * (a + eccBlockLength a)` is admissible
at an interface query whose base mixed target is `tgt` and whose base answer is `target`
exactly when it satisfies the input check, the ECC check, the weighting's active-agreement
constraint, and decodes to `target`. -/
def BlockAccept (hK : 0 < K) (hProofLen : 0 < proofLen) (hA : 0 < a)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) (hbits : 2 ≤ 2 ^ a)
    (tgt : MixedQueryTarget K proofLen) (target : Fin (2 ^ a))
    (β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2) : Prop :=
  (∀ c, copyInputCheck hK hProofLen hA tgt β c) ∧
    (∀ c, copyCodeCheck hK hProofLen tgt β c) ∧
      blockAgreement hK hProofLen hA hInput hProof tgt β ∧
        mixedSymbolAnswer hbits
          (copyAnswer hK hProofLen hA tgt β (activeCopy hInput hProof tgt)) = target

/-! ### 3. The composite local predicate, blockwise -/

variable {S Rand : Type*} [Fintype Rand] {Q : ℕ}

/-- The `j`-th binary block of a binary interface word. -/
def wordBlock (Q a inputRepeat proofRepeat : ℕ)
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2)
    (j : Fin Q) : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2 :=
  fun b => w ((binaryBlockEquiv Q a inputRepeat proofRepeat).symm (j, b))

@[simp]
theorem wordBlock_apply (Q a inputRepeat proofRepeat : ℕ)
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2)
    (j : Fin Q) (c : Fin (inputRepeat + proofRepeat)) (s : Fin (a + eccBlockLength a)) :
    wordBlock Q a inputRepeat proofRepeat w j (finProdFinEquiv (c, s)) =
      w (finProdFinEquiv (finProdFinEquiv (j, c), s)) := by
  simp [wordBlock]

/-- The query map of the weighted binary verifier, in terms of the base slot map. -/
theorem composite_query_eq
    (hbits : 2 ≤ 2 ^ a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (j' : Fin (weightedQueryCount Q inputRepeat proofRepeat)) :
    (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput
        hProof).query () r j' =
      weightedTarget hK hProofLen inputRepeat proofRepeat
        (symbolQueryTarget (P (σ (finProdFinEquiv.symm j').1))) (finProdFinEquiv.symm j').2 := by
  show exactWeightedQuery _ hK hProofLen () r j' = _
  rw [exactWeightedQuery_eq]
  congr 1
  show symbolQueryTarget (Vb.query () r _) = _
  rw [hq]

/-- The mixed answer the weighted binary verifier decodes at an interface query is `copyAnswer`
of its block. -/
theorem composite_binaryMixedAnswer_eq
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2)
    (j' : Fin (weightedQueryCount Q inputRepeat proofRepeat)) :
    binaryMixedAnswer
        (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
        hA () r w j' =
      copyAnswer hK hProofLen hA
        (symbolQueryTarget (P (σ (finProdFinEquiv.symm j').1)))
        (wordBlock Q a inputRepeat proofRepeat w (finProdFinEquiv.symm j').1)
        (finProdFinEquiv.symm j').2 := by
  have hM := composite_query_eq hbits hK hProofLen hInput hProof Vb P σ r hq j'
  have hj' : finProdFinEquiv ((finProdFinEquiv.symm j').1, (finProdFinEquiv.symm j').2) = j' :=
    finProdFinEquiv.apply_symm_apply j'
  rcases htgt : weightedTarget hK hProofLen inputRepeat proofRepeat
      (symbolQueryTarget (P (σ (finProdFinEquiv.symm j').1))) (finProdFinEquiv.symm j').2 with k | i
  · rw [htgt] at hM
    simp only [binaryMixedAnswer, hM, copyAnswer, htgt]
    rw [← hj']
    simp
  · rw [htgt] at hM
    simp only [binaryMixedAnswer, hM, copyAnswer, htgt]
    refine congrArg Sum.inr ?_
    funext bit
    rw [← hj']
    simp

/-- Interface queries of the weighted layer are indexed by a base query and a copy index. -/
theorem forall_finProd {Q C : ℕ} {p : Fin (Q * C) → Prop} :
    (∀ q, p q) ↔ ∀ (j : Fin Q) (c : Fin C), p (finProdFinEquiv (j, c)) :=
  ⟨fun h _ _ => h _, fun h q => by
    have := h (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
    rwa [finProdFinEquiv.apply_symm_apply] at this⟩

/-- `binaryInputCheck` of the weighted binary verifier, blockwise. -/
theorem composite_binaryInputCheck_iff
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2)
    (j : Fin Q) (c : Fin (inputRepeat + proofRepeat)) :
    binaryInputCheck
        (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
        hA () r w (finProdFinEquiv (j, c)) ↔
      copyInputCheck hK hProofLen hA (symbolQueryTarget (P (σ j)))
        (wordBlock Q a inputRepeat proofRepeat w j) c := by
  have hM := composite_query_eq hbits hK hProofLen hInput hProof Vb P σ r hq
    (finProdFinEquiv (j, c))
  rw [finProdFinEquiv.symm_apply_apply] at hM
  rcases htgt : weightedTarget hK hProofLen inputRepeat proofRepeat
      (symbolQueryTarget (P (σ j))) c with k | i
  · rw [htgt] at hM
    simp only [binaryInputCheck, hM, copyInputCheck, htgt, wordBlock_apply]
  · rw [htgt] at hM
    simp only [binaryInputCheck, hM, copyInputCheck, htgt]

/-- `binaryCodeCheck` of the weighted binary verifier, blockwise. -/
theorem composite_binaryCodeCheck_iff
    (hbits : 2 ≤ 2 ^ a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2)
    (j : Fin Q) (c : Fin (inputRepeat + proofRepeat)) :
    binaryCodeCheck
        (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
        () r w (finProdFinEquiv (j, c)) ↔
      copyCodeCheck hK hProofLen (symbolQueryTarget (P (σ j)))
        (wordBlock Q a inputRepeat proofRepeat w j) c := by
  have hM := composite_query_eq hbits hK hProofLen hInput hProof Vb P σ r hq
    (finProdFinEquiv (j, c))
  rw [finProdFinEquiv.symm_apply_apply] at hM
  rcases htgt : weightedTarget hK hProofLen inputRepeat proofRepeat
      (symbolQueryTarget (P (σ j))) c with k | i
  · rw [htgt] at hM
    simp only [binaryCodeCheck, hM, copyCodeCheck, htgt]
  · rw [htgt] at hM
    simp only [binaryCodeCheck, hM, copyCodeCheck, htgt, wordBlock_apply]

/-- The base mixed target of the lifted slot-pullback verifier. -/
theorem symbolQueryLift_query_eq
    (hbits : 2 ≤ 2 ^ a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q)) (j : Fin Q) :
    (symbolQueryLift Vb hbits).query () r j = symbolQueryTarget (P (σ j)) := by
  show symbolQueryTarget (Vb.query () r j) = _
  rw [hq]

/-- The weighting's base view of the weighted binary verifier, blockwise. -/
theorem composite_baseView_eq
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2)
    (j : Fin Q) :
    weightedBaseView (symbolQueryLift Vb hbits) hInput hProof () r
        (binaryMixedAnswer
          (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
          hA () r w) j =
      copyAnswer hK hProofLen hA (symbolQueryTarget (P (σ j)))
        (wordBlock Q a inputRepeat proofRepeat w j)
        (activeCopy hInput hProof (symbolQueryTarget (P (σ j)))) := by
  have hV := symbolQueryLift_query_eq hbits Vb P σ r hq j
  rcases htg : symbolQueryTarget (P (σ j)) with k | i
  · rw [htg] at hV
    simp only [weightedBaseView, hV, activeCopy]
    rw [composite_binaryMixedAnswer_eq hbits hA hK hProofLen hInput hProof Vb P σ r hq w,
      finProdFinEquiv.symm_apply_apply]
    simp only [htg]
  · rw [htg] at hV
    simp only [weightedBaseView, hV, activeCopy]
    rw [composite_binaryMixedAnswer_eq hbits hA hK hProofLen hInput hProof Vb P σ r hq w,
      finProdFinEquiv.symm_apply_apply]
    simp only [htg]

/-- The weighting's active-agreement clause of the weighted binary verifier, blockwise. -/
theorem composite_activeAgreement_iff
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2) :
    exactWeightedActiveAgreement (symbolQueryLift Vb hbits) hInput hProof () r
        (binaryMixedAnswer
          (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
          hA () r w) ↔
      ∀ j : Fin Q, blockAgreement hK hProofLen hA hInput hProof (symbolQueryTarget (P (σ j)))
        (wordBlock Q a inputRepeat proofRepeat w j) := by
  have hbase := composite_baseView_eq hbits hA hK hProofLen hInput hProof Vb P σ r hq w
  have hans : ∀ (j : Fin Q) (c : Fin (inputRepeat + proofRepeat)),
      binaryMixedAnswer
          (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
          hA () r w (finProdFinEquiv (j, c)) =
        copyAnswer hK hProofLen hA (symbolQueryTarget (P (σ j)))
          (wordBlock Q a inputRepeat proofRepeat w j) c := by
    intro j c
    rw [composite_binaryMixedAnswer_eq hbits hA hK hProofLen hInput hProof Vb P σ r hq w,
      finProdFinEquiv.symm_apply_apply]
  constructor
  · intro h j c
    have hj := h j c
    rw [symbolQueryLift_query_eq hbits Vb P σ r hq j] at hj
    have hansjc := hans j c
    have hbasej := hbase j
    rcases htg : symbolQueryTarget (P (σ j)) with k | i
    · rw [htg] at hj hansjc hbasej
      intro hc
      rw [← hansjc, ← hbasej]
      exact hj hc
    · rw [htg] at hj hansjc hbasej
      intro hc
      rw [← hansjc, ← hbasej]
      exact hj hc
  · intro h j c
    have hj := h j c
    rw [symbolQueryLift_query_eq hbits Vb P σ r hq j]
    have hansjc := hans j c
    have hbasej := hbase j
    rcases htg : symbolQueryTarget (P (σ j)) with k | i
    · rw [htg] at hj hansjc hbasej
      intro hc
      rw [hansjc, hbasej]
      exact hj hc
    · rw [htg] at hj hansjc hbasej
      intro hc
      rw [hansjc, hbasej]
      exact hj hc

/-- The active copy always decodes to an answer of the tag the base query demands, so the
`mixedAnswerCompatible` clause of `symbolQueryLift` holds automatically. -/
theorem mixedAnswerCompatible_copyAnswer_activeCopy
    (hK : 0 < K) (hProofLen : 0 < proofLen) (hA : 0 < a)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (tgt : MixedQueryTarget K proofLen)
    (β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2) :
    mixedAnswerCompatible tgt
      (copyAnswer hK hProofLen hA tgt β (activeCopy hInput hProof tgt)) := by
  rcases tgt with k | i
  · simp [copyAnswer, activeCopy, weightedTarget, weightedInputCopy, mixedAnswerCompatible,
      hInput]
  · simp [copyAnswer, activeCopy, weightedTarget, weightedProofCopy, mixedAnswerCompatible]

/-- **The composite local predicate decomposes blockwise along the slot map.**

For a base verifier that is a slot pullback (query `P ∘ σ`, local predicate
`∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q)`), the accepting binary words of
`binaryProofQueryVerifier ∘ exactWeightedMixedQueryVerifier ∘ symbolQueryLift` are exactly those
whose `j`-block is admissible at the base slot `σ j`, for one common accepting `lv`. -/
theorem binaryAcceptLocal_iff
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (hacc : ∀ view, Vb.acceptLocal () r view ↔ ∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q))
    (w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2) :
    binaryAcceptLocal
        (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
        hA () r w ↔
      ∃ lv, Acc lv ∧ ∀ j : Fin Q,
        BlockAccept hK hProofLen hA hInput hProof hbits (symbolQueryTarget (P (σ j))) (lv (σ j))
          (wordBlock Q a inputRepeat proofRepeat w j) := by
  have hbase := composite_baseView_eq hbits hA hK hProofLen hInput hProof Vb P σ r hq w
  have hagree := composite_activeAgreement_iff hbits hA hK hProofLen hInput hProof Vb P σ r hq w
  constructor
  · rintro ⟨⟨⟨-, hVb⟩, -, hagr⟩, hin, hcode⟩
    obtain ⟨lv, hlv, hview⟩ := (hacc _).mp hVb
    refine ⟨lv, hlv, fun j => ⟨fun c => ?_, fun c => ?_, hagree.mp hagr j, ?_⟩⟩
    · exact (composite_binaryInputCheck_iff hbits hA hK hProofLen hInput hProof Vb P σ r hq w
        j c).mp (hin _)
    · exact (composite_binaryCodeCheck_iff hbits hK hProofLen hInput hProof Vb P σ r hq w
        j c).mp (hcode _)
    · rw [← hbase j]
      exact hview j
  · rintro ⟨lv, hlv, hblk⟩
    refine ⟨⟨⟨fun j => ?_, ?_⟩, ?_, hagree.mpr fun j => (hblk j).2.2.1⟩, ?_, ?_⟩
    · rw [hq j]
      show mixedAnswerCompatible (symbolQueryTarget (P (σ j)))
        (weightedBaseView (symbolQueryLift Vb hbits) hInput hProof () r _ j)
      rw [hbase j]
      exact mixedAnswerCompatible_copyAnswer_activeCopy hK hProofLen hA hInput hProof _ _
    · refine (hacc _).mpr ⟨lv, hlv, fun j => ?_⟩
      show mixedSymbolAnswer hbits
        (weightedBaseView (symbolQueryLift Vb hbits) hInput hProof () r _ j) = lv (σ j)
      rw [hbase j]
      exact (hblk j).2.2.2
    · exact MixedQueryPCPVerifier.binaryMixedAnswer_queryCompatible
        (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
        hA () r w
    · exact forall_finProd.mpr fun j c =>
        (composite_binaryInputCheck_iff hbits hA hK hProofLen hInput hProof Vb P σ r hq w
          j c).mpr ((hblk j).1 c)
    · exact forall_finProd.mpr fun j c =>
        (composite_binaryCodeCheck_iff hbits hK hProofLen hInput hProof Vb P σ r hq w
          j c).mpr ((hblk j).2.1 c)

/-! ### 4. The blockwise `distanceToCode` identity -/

/-- The admissible blocks at a base slot `s`, for one accepting base local view `lv`. -/
def blockSet (hK : 0 < K) (hProofLen : 0 < proofLen) (hA : 0 < a)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) (hbits : 2 ≤ 2 ^ a)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop)
    (lv : {lv : S → Fin (2 ^ a) // Acc lv}) (s : S) :
    Finset (Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2) :=
  letI := Classical.decPred fun β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2 =>
    BlockAccept hK hProofLen hA hInput hProof hbits (symbolQueryTarget (P s)) (lv.1 s) β
  Finset.univ.filter fun β =>
    BlockAccept hK hProofLen hA hInput hProof hbits (symbolQueryTarget (P s)) (lv.1 s) β

theorem mem_blockSet (hK : 0 < K) (hProofLen : 0 < proofLen) (hA : 0 < a)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) (hbits : 2 ≤ 2 ^ a)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop)
    (lv : {lv : S → Fin (2 ^ a) // Acc lv}) (s : S)
    (β : Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2) :
    β ∈ blockSet hK hProofLen hA hInput hProof hbits P Acc lv s ↔
      BlockAccept hK hProofLen hA hInput hProof hbits (symbolQueryTarget (P s)) (lv.1 s) β := by
  classical
  simp [blockSet]

/-- The block of binary positions of the oracle `z` that a base slot `s` contributes to the
observed local view. -/
def observedBlock (hK : 0 < K) (hProofLen : 0 < proofLen)
    (P : S → Fin (K + proofLen)) (inputRepeat proofRepeat : ℕ)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (s : S) :
    Fin (binaryBlockWidth a inputRepeat proofRepeat) → Fin 2 := fun b =>
  z (targetBitPosition K proofLen a
    (weightedTarget hK hProofLen inputRepeat proofRepeat (symbolQueryTarget (P s))
      (finProdFinEquiv.symm b).1) (finProdFinEquiv.symm b).2)

/-- The observed local view of the weighted binary verifier, at position `(j, b)`, is bit `b` of
the observed block of slot `σ j`. -/
theorem composite_localView_eq
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (j : Fin Q) (b : Fin (binaryBlockWidth a inputRepeat proofRepeat)) :
    (binaryProofQueryVerifier
        (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
        hA).localView () z r
        ((binaryBlockEquiv Q a inputRepeat proofRepeat).symm (j, b)) =
      observedBlock hK hProofLen P inputRepeat proofRepeat z (σ j) b := by
  have hb : finProdFinEquiv ((finProdFinEquiv.symm b).1, (finProdFinEquiv.symm b).2) = b :=
    finProdFinEquiv.apply_symm_apply b
  rw [← hb, binaryBlockEquiv_symm_apply]
  show z (binaryQueryPosition _ () r
    (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv (j, (finProdFinEquiv.symm b).1),
      (finProdFinEquiv.symm b).2))).1
    (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv (j, (finProdFinEquiv.symm b).1),
      (finProdFinEquiv.symm b).2))).2) = _
  rw [finProdFinEquiv.symm_apply_apply, binaryQueryPosition_eq,
    composite_query_eq hbits hK hProofLen hInput hProof Vb P σ r hq,
    finProdFinEquiv.symm_apply_apply]
  simp only [observedBlock, finProdFinEquiv.symm_apply_apply]

/-- Reindexing a code and a word along an equivalence does not change the distance; the empty
code is covered by `distanceToCode`'s totality convention. -/
theorem distanceToCode_reindex_eq' {A B Alph : Type*} [Fintype A] [Fintype B] [Fintype Alph]
    [DecidableEq A] [DecidableEq B] [DecidableEq Alph]
    (e : A ≃ B) (C : Set (B → Alph)) (x : A → Alph) :
    distanceToCode {y : A → Alph | MProduct.reindexWord e y ∈ C} x =
      distanceToCode C (MProduct.reindexWord e x) := by
  by_cases hC : C.Nonempty
  · exact MProduct.distanceToCode_reindex_eq e C hC x
  · have hpre : ¬ ({y : A → Alph | MProduct.reindexWord e y ∈ C}).Nonempty := by
      rintro ⟨y, hy⟩
      exact hC ⟨MProduct.reindexWord e y, hy⟩
    rw [BlockSlot.distanceToCode_of_not_nonempty hpre,
      BlockSlot.distanceToCode_of_not_nonempty hC]

/-- **The local distance to acceptance of the weighted binary verifier is a blockwise slot
distance**: for a slot-pullback base verifier it equals the distance of the slot word of
observed blocks to the slot code of admissible blocks (`BlockSlot.slotCode`). -/
theorem binaryLocalDistToAccept_eq_distanceToCode_slotCode
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (hacc : ∀ view, Vb.acceptLocal () r view ↔ ∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q))
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) :
    binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
        hA () z r =
      distanceToCode
        (BlockSlot.slotCode (blockSet hK hProofLen hA hInput hProof hbits P Acc) σ)
        (BlockSlot.slotWord (observedBlock hK hProofLen P inputRepeat proofRepeat z) σ) := by
  classical
  set e := binaryBlockEquiv Q a inputRepeat proofRepeat with he
  have hword :
      MProduct.reindexWord e
          ((binaryProofQueryVerifier
            (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
            hA).localView () z r) =
        BlockSlot.slotWord (observedBlock hK hProofLen P inputRepeat proofRepeat z) σ := by
    funext p
    obtain ⟨j, b⟩ := p
    exact composite_localView_eq hbits hA hK hProofLen hInput hProof Vb P σ r hq z j b
  have hset :
      {w : Fin (binaryQueryCount a (weightedQueryCount Q inputRepeat proofRepeat)) → Fin 2 |
          binaryAcceptLocal
            (exactWeightedMixedQueryVerifier (symbolQueryLift Vb hbits) hK hProofLen hInput hProof)
            hA () r w} =
        {w | MProduct.reindexWord e w ∈
          BlockSlot.slotCode (blockSet hK hProofLen hA hInput hProof hbits P Acc) σ} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      binaryAcceptLocal_iff hbits hA hK hProofLen hInput hProof Vb P Acc σ r hq hacc w]
    constructor
    · rintro ⟨lv, hlv, hblk⟩
      refine ⟨⟨lv, hlv⟩, fun j => ?_⟩
      rw [mem_blockSet]
      exact hblk j
    · rintro ⟨lv, hlv⟩
      refine ⟨lv.1, lv.2, fun j => ?_⟩
      have := (mem_blockSet hK hProofLen hA hInput hProof hbits P Acc lv (σ j) _).mp (hlv j)
      exact this
  unfold binaryLocalDistToAccept
  rw [hset, distanceToCode_reindex_eq', hword]

end

end BlockComposite
end
end PCP.BGHSV04
