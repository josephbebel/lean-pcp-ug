import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit
import UniqueGames.DKKMS.WirePairReader

/-!
# The terminal node check

`queryTerminalProgram` tests the terminal equation `p_{n+1}(x) = 0` of the constraint `C_x` (see
`ConstraintHolds`) on the full answer stream: the answer to the last node question
`Sum.inl (Fin.last (n + 1))` is zero.
`queryTerminalProgram_reflect` states its correctness.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS

/-- Outputs `[true]` when the answer to node question `n + 1` vanishes modulo the field modulus.
The input is `pair lower (pair unaryN allAnswers)`. -/
def queryTerminalProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let rest := wirePairSuffix z
  [frontierTerminalCheck lower (wirePairSuffix rest) (wirePairPrefix rest).length]

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem queryTerminalProgram_computableInPolyTime :
    ComputableInPolyTime queryTerminalProgram encBits encBits := by
  have readPrefix := wirePairPrefix_computableInPolyTime
  have readSuffix := wirePairSuffix_computableInPolyTime
  have answers := readSuffix.comp readSuffix
  have dimension := length_bits.comp (readPrefix.comp readSuffix)
  have terminal := frontierTerminalCheck_computableInPolyTime.comp
    (readPrefix.prod (answers.prod dimension))
  apply (ComputableInPolyTime.ite terminal (const (encOut := encBits) [true])
    (const [false])).of_enc_eq
  intro z
  simp only [queryTerminalProgram, Function.comp_def]
  split <;> rename_i h
  · rw [h]
  · rw [Bool.eq_false_of_not_eq_true h]

theorem frontierTerminalCheck_eq_program (lower answers dim : List Bool) :
    [frontierTerminalCheck lower answers dim.length] =
      queryTerminalProgram (wirePair lower (wirePair dim answers)) := by
  simp only [queryTerminalProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem frontierTerminalCheck_reflect (lower : List Bool) (n h : ℕ)
    (answers : RandTape (lower.length * gapPCSQueryCount n h)) :
    frontierTerminalCheck lower (List.ofFn answers) n = true ↔
      AdjoinRoot.mk (modulus lower) (decode (List.ofFn
        (mipTapeSlots lower.length (gapPCSQueryCount n h) answers
          (queryIdxEquiv n h (Sum.inl (Fin.last (n + 1))))))) = 0 := by
  unfold frontierTerminalCheck
  rw [frontierQuotientZero_reflect]
  have ht := frontierFieldSlot_reflect answers
    (queryIdxEquiv n h (Sum.inl (Fin.last (n + 1))))
  simp only [queryIdxEquiv_node, Fin.val_last] at ht
  rw [ht]

/-- `queryTerminalProgram` accepts exactly when the decoded answer to the last node question
`Sum.inl (Fin.last (n + 1))` is zero. -/
theorem queryTerminalProgram_reflect (lower : List Bool) (n h : ℕ)
    (answers : RandTape (lower.length * gapPCSQueryCount n h)) :
    queryTerminalProgram (wirePair lower
      (wirePair (List.replicate n false) (List.ofFn answers))) = [true] ↔
      AdjoinRoot.mk (modulus lower) (decode (List.ofFn
        (mipTapeSlots lower.length (gapPCSQueryCount n h) answers
          (queryIdxEquiv n h (Sum.inl (Fin.last (n + 1))))))) = 0 := by
  rw [← frontierTerminalCheck_eq_program]
  simpa only [List.length_replicate, List.cons.injEq, and_true] using
    frontierTerminalCheck_reflect lower n h answers

end BinaryPolynomial
end
end PCP.HarshaSudan
