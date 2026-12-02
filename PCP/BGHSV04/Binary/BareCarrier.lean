import PCP.BGHSV04.Binary.CompositeCarrier

/-!
# Blockwise decomposition of the dummy-free binary verifier

This file shows that the binary verifier

```
binaryProofQueryVerifier ∘ symbolQueryLift
```

of the dummy-free (unweighted) form of the §8.3 construction decomposes blockwise along a slot
map: when the base verifier queries `P ∘ σ` and accepts exactly the views of one accepting
local view `lv`, the binary verifier's distance to acceptance is the distance of a slot word to
a slot code (`bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode`). It is used in
`PCP.BGHSV04.General.DummyFree.BalancedRobustness`.

`PCP.BGHSV04.Binary.CompositeCarrier` proves the same decomposition for the dummy-padded
weighted verifier

```
binaryProofQueryVerifier ∘ exactWeightedMixedQueryVerifier ∘ symbolQueryLift
```

Without the weighting, an interface query `j` owns exactly the `a + eccBlockLength a` binary
positions `finProdFinEquiv (j, ·)`, with no copy index and no active-agreement clause, and
`binaryMixedAnswer` / `binaryInputCheck` / `binaryCodeCheck` (`PCP.BGHSV04.Binary.ECC`) read
only those positions. So every clause below is the corresponding `BlockComposite` clause with
the copy index erased, and the per-block predicate `BareAccept` has three conjuncts instead of
four.

The quantitative bound `blockwise_factorial_sub_le_balanced` (`PCP.BGHSV04.Binary.SlotDistance`)
is stated for an arbitrary block width `Bidx`, and applies here with
`Bidx = Fin (a + eccBlockLength a)`.
-/

namespace PCP.BGHSV04
section
namespace BareBlock

open PCP
open PCP.RobustLTC
open Codes.Spielman

noncomputable section

/-! ### 1. Regrouping the bare binary index -/

/-- The bare binary interface index `Fin (Q * (a + eccBlockLength a))`, regrouped as an interface
query together with a position inside its block. -/
def blockEquiv (Q a : ℕ) :
    Fin (binaryQueryCount a Q) ≃ Fin Q × Fin (a + eccBlockLength a) :=
  (finProdFinEquiv (m := Q) (n := a + eccBlockLength a)).symm

@[simp]
theorem blockEquiv_symm_apply (Q a : ℕ) (j : Fin Q) (s : Fin (a + eccBlockLength a)) :
    (blockEquiv Q a).symm (j, s) = finProdFinEquiv (j, s) := rfl

/-! ### 2. The per-block data of the bare carrier -/

variable {K proofLen a : ℕ}

/-- The mixed answer the dummy-free binary verifier decodes from a block. -/
def bareAnswer (hA : 0 < a) (tgt : MixedQueryTarget K proofLen)
    (β : Fin (a + eccBlockLength a) → Fin 2) : MixedQueryAnswer a :=
  match tgt with
  | Sum.inl _ => Sum.inl (eccFinTwoToBool (β (binaryFirstSlot a hA)))
  | Sum.inr _ =>
      Sum.inr fun bit => eccFinTwoToBool (β (Fin.castAdd (eccBlockLength a) bit))

/-- `binaryInputCheck`, restricted to one block. -/
def bareInputCheck (hA : 0 < a) (tgt : MixedQueryTarget K proofLen)
    (β : Fin (a + eccBlockLength a) → Fin 2) : Prop :=
  match tgt with
  | Sum.inl _ => ∀ s : Fin (a + eccBlockLength a), β s = β (binaryFirstSlot a hA)
  | Sum.inr _ => True

/-- `binaryCodeCheck`, restricted to one block. -/
def bareCodeCheck (tgt : MixedQueryTarget K proofLen)
    (β : Fin (a + eccBlockLength a) → Fin 2) : Prop :=
  match tgt with
  | Sum.inl _ => True
  | Sum.inr _ =>
      ∀ bit : Fin (eccBlockLength a),
        eccFinTwoToBool (β (Fin.natAdd a bit)) =
          spielmanECCFamily.encode a
            (fun originalBit => eccFinTwoToBool (β (Fin.castAdd (eccBlockLength a) originalBit)))
            bit

/-- **The per-block acceptance predicate of the dummy-free binary verifier.**

A binary block `β` of width `a + eccBlockLength a` is admissible at an interface query whose mixed
target is `tgt` and whose base-verifier answer is `target` exactly when it satisfies the input
check, the ECC check, and decodes to `target`.  Compare `BlockComposite.BlockAccept`, which has
the weighting's extra active-agreement conjunct. -/
def BareAccept (hA : 0 < a) (hbits : 2 ≤ 2 ^ a) (tgt : MixedQueryTarget K proofLen)
    (target : Fin (2 ^ a)) (β : Fin (a + eccBlockLength a) → Fin 2) : Prop :=
  bareInputCheck hA tgt β ∧ bareCodeCheck tgt β ∧
    mixedSymbolAnswer hbits (bareAnswer hA tgt β) = target

/-- The decoded answer always has the tag its target demands, so `symbolQueryLift`'s
compatibility clause holds automatically. -/
theorem mixedAnswerCompatible_bareAnswer (hA : 0 < a) (tgt : MixedQueryTarget K proofLen)
    (β : Fin (a + eccBlockLength a) → Fin 2) :
    mixedAnswerCompatible tgt (bareAnswer hA tgt β) := by
  rcases tgt with k | i
  · simp [bareAnswer, mixedAnswerCompatible]
  · simp [bareAnswer, mixedAnswerCompatible]

/-! ### 3. The bare local predicate, blockwise -/

variable {S Rand : Type*} [Fintype Rand] {Q : ℕ}

/-- The `j`-th binary block of a bare interface word. -/
def wordBlock (Q a : ℕ) (w : Fin (binaryQueryCount a Q) → Fin 2) (j : Fin Q) :
    Fin (a + eccBlockLength a) → Fin 2 :=
  fun s => w (finProdFinEquiv (j, s))

/-- The mixed target of the lifted slot-pullback verifier. -/
theorem lift_query_eq (hbits : 2 ≤ 2 ^ a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q)) (j : Fin Q) :
    (symbolQueryLift Vb hbits).query () r j = symbolQueryTarget (P (σ j)) := by
  show symbolQueryTarget (Vb.query () r j) = _
  rw [hq]

/-- The mixed answer the dummy-free binary verifier decodes at interface query `j` is
`bareAnswer` of the `j`-th block. -/
theorem bare_binaryMixedAnswer_eq (hbits : 2 ≤ 2 ^ a) (hA : 0 < a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a Q) → Fin 2) (j : Fin Q) :
    binaryMixedAnswer (symbolQueryLift Vb hbits) hA () r w j =
      bareAnswer hA (symbolQueryTarget (P (σ j))) (wordBlock Q a w j) := by
  have hV := lift_query_eq hbits Vb P σ r hq j
  rcases htg : symbolQueryTarget (P (σ j)) with k | i
  · rw [htg] at hV
    simp only [binaryMixedAnswer, hV, bareAnswer, wordBlock]
  · rw [htg] at hV
    simp only [binaryMixedAnswer, hV, bareAnswer, wordBlock]

/-- `binaryInputCheck` of the bare carrier, blockwise. -/
theorem bare_binaryInputCheck_iff (hbits : 2 ≤ 2 ^ a) (hA : 0 < a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a Q) → Fin 2) (j : Fin Q) :
    binaryInputCheck (symbolQueryLift Vb hbits) hA () r w j ↔
      bareInputCheck hA (symbolQueryTarget (P (σ j))) (wordBlock Q a w j) := by
  have hV := lift_query_eq hbits Vb P σ r hq j
  rcases htg : symbolQueryTarget (P (σ j)) with k | i
  · rw [htg] at hV
    simp only [binaryInputCheck, hV, bareInputCheck, wordBlock]
  · rw [htg] at hV
    simp only [binaryInputCheck, hV, bareInputCheck]

/-- `binaryCodeCheck` of the bare carrier, blockwise. -/
theorem bare_binaryCodeCheck_iff (hbits : 2 ≤ 2 ^ a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (w : Fin (binaryQueryCount a Q) → Fin 2) (j : Fin Q) :
    binaryCodeCheck (symbolQueryLift Vb hbits) () r w j ↔
      bareCodeCheck (symbolQueryTarget (P (σ j))) (wordBlock Q a w j) := by
  have hV := lift_query_eq hbits Vb P σ r hq j
  rcases htg : symbolQueryTarget (P (σ j)) with k | i
  · rw [htg] at hV
    simp only [binaryCodeCheck, hV, bareCodeCheck]
  · rw [htg] at hV
    simp only [binaryCodeCheck, hV, bareCodeCheck, wordBlock]

/-- **The dummy-free local predicate decomposes blockwise along the slot map.**

For a base verifier that is a slot pullback (query `P ∘ σ`, local predicate
`∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q)`), the accepting binary words of
`binaryProofQueryVerifier ∘ symbolQueryLift` are exactly those whose `j`-block is admissible at
the base slot `σ j`, for one common accepting `lv`. -/
theorem bare_binaryAcceptLocal_iff (hbits : 2 ≤ 2 ^ a) (hA : 0 < a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (hacc : ∀ view, Vb.acceptLocal () r view ↔ ∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q))
    (w : Fin (binaryQueryCount a Q) → Fin 2) :
    binaryAcceptLocal (symbolQueryLift Vb hbits) hA () r w ↔
      ∃ lv, Acc lv ∧ ∀ j : Fin Q,
        BareAccept hA hbits (symbolQueryTarget (P (σ j))) (lv (σ j)) (wordBlock Q a w j) := by
  have hans := bare_binaryMixedAnswer_eq hbits hA Vb P σ r hq w
  constructor
  · rintro ⟨⟨-, hVb⟩, hin, hcode⟩
    obtain ⟨lv, hlv, hview⟩ := (hacc _).mp hVb
    refine ⟨lv, hlv, fun j => ⟨?_, ?_, ?_⟩⟩
    · exact (bare_binaryInputCheck_iff hbits hA Vb P σ r hq w j).mp (hin j)
    · exact (bare_binaryCodeCheck_iff hbits Vb P σ r hq w j).mp (hcode j)
    · rw [← hans j]
      exact hview j
  · rintro ⟨lv, hlv, hblk⟩
    refine ⟨⟨fun j => ?_, ?_⟩, fun j => ?_, fun j => ?_⟩
    · have hcompat : mixedAnswerCompatible (symbolQueryTarget (P (σ j)))
          (binaryMixedAnswer (symbolQueryLift Vb hbits) hA () r w j) := by
        rw [hans j]
        exact mixedAnswerCompatible_bareAnswer hA _ _
      rw [hq j]
      exact hcompat
    · refine (hacc _).mpr ⟨lv, hlv, fun j => ?_⟩
      show mixedSymbolAnswer hbits (binaryMixedAnswer (symbolQueryLift Vb hbits) hA () r w j) =
        lv (σ j)
      rw [hans j]
      exact (hblk j).2.2
    · exact (bare_binaryInputCheck_iff hbits hA Vb P σ r hq w j).mpr (hblk j).1
    · exact (bare_binaryCodeCheck_iff hbits Vb P σ r hq w j).mpr (hblk j).2.1

/-! ### 4. The blockwise `distanceToCode` identity -/

/-- The admissible blocks at a base slot `s`, for one accepting base local view `lv`. -/
def blockSet (hA : 0 < a) (hbits : 2 ≤ 2 ^ a)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop)
    (lv : {lv : S → Fin (2 ^ a) // Acc lv}) (s : S) :
    Finset (Fin (a + eccBlockLength a) → Fin 2) :=
  letI := Classical.decPred fun β : Fin (a + eccBlockLength a) → Fin 2 =>
    BareAccept hA hbits (symbolQueryTarget (P s)) (lv.1 s) β
  Finset.univ.filter fun β => BareAccept hA hbits (symbolQueryTarget (P s)) (lv.1 s) β

theorem mem_blockSet (hA : 0 < a) (hbits : 2 ≤ 2 ^ a)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop)
    (lv : {lv : S → Fin (2 ^ a) // Acc lv}) (s : S)
    (β : Fin (a + eccBlockLength a) → Fin 2) :
    β ∈ blockSet hA hbits P Acc lv s ↔
      BareAccept hA hbits (symbolQueryTarget (P s)) (lv.1 s) β := by
  classical
  simp [blockSet]

/-- The block of binary positions of the oracle `z` that a base slot `s` contributes to the
observed local view. -/
def observedBlock (P : S → Fin (K + proofLen))
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (s : S) :
    Fin (a + eccBlockLength a) → Fin 2 := fun b =>
  z (BlockComposite.targetBitPosition K proofLen a (symbolQueryTarget (P s)) b)

/-- The observed local view of the dummy-free binary verifier, at position `(j, b)`, is bit `b`
of the observed block of slot `σ j`. -/
theorem bare_localView_eq (hbits : 2 ≤ 2 ^ a) (hA : 0 < a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2)
    (j : Fin Q) (b : Fin (a + eccBlockLength a)) :
    (binaryProofQueryVerifier (symbolQueryLift Vb hbits) hA).localView () z r
        ((blockEquiv Q a).symm (j, b)) =
      observedBlock P z (σ j) b := by
  show z (binaryQueryPosition (symbolQueryLift Vb hbits) () r
    (finProdFinEquiv.symm (finProdFinEquiv (j, b))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j, b))).2) = _
  rw [finProdFinEquiv.symm_apply_apply, BlockComposite.binaryQueryPosition_eq,
    lift_query_eq hbits Vb P σ r hq]
  rfl

/-- **The local distance to acceptance of the dummy-free binary verifier is a blockwise slot
distance**: for a slot-pullback base verifier it equals the distance of the slot word of
observed blocks to the slot code of admissible blocks (`BlockSlot.slotCode`). -/
theorem bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode
    (hbits : 2 ≤ 2 ^ a) (hA : 0 < a)
    (Vb : QueryPCPVerifier Unit (K + proofLen) a Q Rand)
    (P : S → Fin (K + proofLen)) (Acc : (S → Fin (2 ^ a)) → Prop) (σ : Fin Q → S) (r : Rand)
    (hq : ∀ q, Vb.query () r q = P (σ q))
    (hacc : ∀ view, Vb.acceptLocal () r view ↔ ∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q))
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) :
    binaryLocalDistToAccept (symbolQueryLift Vb hbits) hA () z r =
      distanceToCode
        (BlockSlot.slotCode (blockSet hA hbits P Acc) σ)
        (BlockSlot.slotWord (observedBlock P z) σ) := by
  classical
  set e := blockEquiv Q a with he
  have hword :
      MProduct.reindexWord e
          ((binaryProofQueryVerifier (symbolQueryLift Vb hbits) hA).localView () z r) =
        BlockSlot.slotWord (observedBlock P z) σ := by
    funext p
    obtain ⟨j, b⟩ := p
    exact bare_localView_eq hbits hA Vb P σ r hq z j b
  have hset :
      {w : Fin (binaryQueryCount a Q) → Fin 2 |
          binaryAcceptLocal (symbolQueryLift Vb hbits) hA () r w} =
        {w | MProduct.reindexWord e w ∈ BlockSlot.slotCode (blockSet hA hbits P Acc) σ} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      bare_binaryAcceptLocal_iff hbits hA Vb P Acc σ r hq hacc w]
    constructor
    · rintro ⟨lv, hlv, hblk⟩
      refine ⟨⟨lv, hlv⟩, fun j => ?_⟩
      rw [mem_blockSet]
      exact hblk j
    · rintro ⟨lv, hlv⟩
      refine ⟨lv.1, lv.2, fun j => ?_⟩
      exact (mem_blockSet hA hbits P Acc lv (σ j) _).mp (hlv j)
  unfold binaryLocalDistToAccept
  rw [hset, BlockComposite.distanceToCode_reindex_eq', hword]

end

end BareBlock
end
end PCP.BGHSV04
