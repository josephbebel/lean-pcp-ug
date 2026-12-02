import PCP.HarshaSudan.Encoded.CNF.BlockAllocation
import PCP.HarshaSudan.Encoded.CNF.FrontierAllocation

/-!
# Block allocation positions

The source formula of the Harsha–Sudan reduction (Proposition 23 of *Small PCPs with low query
complexity*) is the Frontier CNF of the decoded 3SAT instance, laid out as in the Ben-Sasson–Sudan
CNF layout: its variable and clause blocks are placed left to right, each starting at the next
multiple of its own size (`PCP.BenSassonSudan.apos`). `sourceAllocationPosition` computes the
starting position of each block in unary. It is in `FP`, and `sourceAllocationPosition_reflect`
identifies it with `PCP.BenSassonSudan.apos`.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

theorem alignedBlockRuler_length_le (z : List Bool) :
    (alignedBlockRuler z).length ≤ (wirePairPrefix z).length + (wirePairSuffix z).length := by
  simp only [alignedBlockRuler]
  split <;> simp [List.length_append, List.length_drop]

/-- One step of the left-to-right allocation. The state is `wirePair (wirePair (1^i) (1^p)) source`, where
`p` is the start of block `i`. The step moves to block `i + 1`, whose start is `p` plus the size
of block `i`, rounded up to a multiple of the size of block `i + 1`. -/
noncomputable def sourceAllocationStep (z : List Bool) : List Bool :=
  let index := wirePairPrefix (wirePairPrefix z)
  let position := wirePairSuffix (wirePairPrefix z)
  let source := wirePairSuffix z
  let next := index ++ [true]
  let currentBlock := sourceBlockDemand (wirePair source index)
  let nextBlock := sourceBlockDemand (wirePair source next)
  wirePair (wirePair next (alignedBlockRuler (wirePair (position ++ currentBlock) nextBlock))) source

attribute [local irreducible] sourceBlockDemand alignedBlockRuler

theorem sourceAllocationStep_state (index position source : List Bool) :
    sourceAllocationStep (wirePair (wirePair index position) source) =
      wirePair (wirePair (index ++ [true])
        (alignedBlockRuler (wirePair
          (position ++ sourceBlockDemand (wirePair source index))
          (sourceBlockDemand (wirePair source (index ++ [true])))))) source := by
  simp [sourceAllocationStep]

theorem sourceAllocationIter_parts (source : List Bool) (m fuel : ℕ)
    (hs : source.length ≤ m) (hf : fuel ≤ m) (q : Polynomial ℕ)
    (hq : ∀ z, (sourceBlockDemand z).length ≤ q.eval z.length) :
    ∀ i ≤ fuel, ∃ index position,
      (sourceAllocationStep^[i]) (wirePair (wirePair [] []) source) =
        wirePair (wirePair index position) source ∧ index.length = i ∧
      position.length ≤ 2 * i * q.eval (3 * m + 4) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨[], [], rfl, rfl, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨index, position, he, hind, hp⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', he, sourceAllocationStep_state]
    refine ⟨index ++ [true], alignedBlockRuler (wirePair
      (position ++ sourceBlockDemand (wirePair source index))
      (sourceBlockDemand (wirePair source (index ++ [true])))), rfl, ?_, ?_⟩
    · simp [hind]
    · have harg : (wirePair source index).length ≤ 3 * m + 4 := by
        rw [wirePair_length]; omega
      have hnarg : (wirePair source (index ++ [true])).length ≤ 3 * m + 4 := by
        simp only [wirePair_length, List.length_append, List.length_singleton]
        omega
      have hmono : Monotone q.eval := by
        intro x y hxy
        change q.eval x ≤ q.eval y
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        gcongr
      have hb := (hq (wirePair source index)).trans (hmono harg)
      have hnb := (hq (wirePair source (index ++ [true]))).trans
        (hmono hnarg)
      change (sourceBlockDemand (wirePair source index)).length ≤ q.eval (3 * m + 4) at hb
      change (sourceBlockDemand (wirePair source (index ++ [true]))).length ≤
        q.eval (3 * m + 4) at hnb
      have ha := alignedBlockRuler_length_le (wirePair
        (position ++ sourceBlockDemand (wirePair source index))
        (sourceBlockDemand (wirePair source (index ++ [true]))))
      simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_append] at ha
      calc
        _ ≤ position.length + 2 * q.eval (3 * m + 4) := by omega
        _ ≤ 2 * i * q.eval (3 * m + 4) + 2 * q.eval (3 * m + 4) := by omega
        _ = 2 * (i + 1) * q.eval (3 * m + 4) := by ring

/-- The start of block `i` of the source layout, in unary. The input is `wirePair source (1^i)`; the
program runs `i` allocation steps from position `0`. -/
noncomputable def sourceAllocationPosition (z : List Bool) : List Bool :=
  wirePairSuffix (wirePairPrefix ((sourceAllocationStep^[(wirePairSuffix z).length])
    (wirePair (wirePair [] []) (wirePairPrefix z))))

theorem sourceAllocationIter_reflect (source : List Bool) (i : ℕ) :
    (sourceAllocationStep^[i]) (wirePair (wirePair [] []) source) =
      wirePair (wirePair (List.replicate i true)
        (List.replicate (PCP.BenSassonSudan.apos
          (PCP.BenSassonSudan.CnfAlloc.bexpFun
            (frontierLayoutCNF source)) i) true)) source := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, sourceAllocationStep_state]
    rw [← List.replicate_one (a := true), List.replicate_append_replicate]
    rw [sourceBlockDemand_reflect, sourceBlockDemand_reflect,
      List.replicate_append_replicate, alignedBlockRuler_reflect]
    rfl

/-- The program computes `apos (bexpFun φ) i` in unary, where `φ` is the Frontier source layout. -/
theorem sourceAllocationPosition_reflect (source : List Bool) (i : ℕ) :
    sourceAllocationPosition (wirePair source (List.replicate i true)) =
      List.replicate (PCP.BenSassonSudan.apos
        (PCP.BenSassonSudan.CnfAlloc.bexpFun
          (frontierLayoutCNF source)) i) true := by
  simp only [sourceAllocationPosition, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  rw [sourceAllocationIter_reflect]
  simp

end
end PCP.HarshaSudan
