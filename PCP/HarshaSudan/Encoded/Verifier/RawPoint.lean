import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.Encoded.Verifier.FrontierConsistency
import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv

/-!
# Reading the point value from a raw answer

The first answer of the Harsha–Sudan verifier (TR00-061, steps (a) and (b)) is a raw word whose two
leading tag bits say which kind of answer it is. `decodeHSPointValueRaw` reads it as a field
element: tag `00` selects the first coefficient word, and every other tag gives zero.
`hsRawPointValueProgram` computes the same value on encoded words: it reads the two tag bits,
takes the first coefficient word, and outputs the zero word on a wrong tag. It is in `FP`, and
`hsRawPointValueProgram_reflect` shows that it decodes to `decodeHSPointValueRaw`.
-/

namespace PCP.HarshaSudan
section

/-- The coefficient word in slot `slot` of a raw answer `2 + count * f` bits long is the
corresponding `f`-bit block after the two tag bits. -/
theorem hsRawCoefficientChunk (count f : ℕ)
    (bits : Answer (2 + count * f)) (slot : Fin count) :
    ((List.ofFn bits).drop (2 + slot.val * f)).take f =
      List.ofFn ((answerFlatten count f).symm
        (splitTape 2 (count * f) bits).2 slot) := by
  have hbound : 2 + slot.val * f + f ≤ 2 + count * f := by
    have h := Nat.mul_le_mul_right f (Nat.succ_le_of_lt slot.isLt)
    rw [Nat.succ_mul] at h
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i hi hi'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      answerFlatten_symm_apply, splitTape_snd_apply]
    congr 1
    apply Fin.ext
    change 2 + slot.val * f + i = 2 + (i + f * slot.val)
    ring

/-- The first two bits of a raw answer are its tag bits. -/
theorem hsRawTag (count f : ℕ)
    (bits : Answer (2 + count * f)) (j : Fin 2) :
    (List.ofFn bits).getD j.val false = (splitTape 2 (count * f) bits).1 j := by
  have hj : j.val < (List.ofFn bits).length := by simp; omega
  simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [List.getElem_ofFn, splitTape_fst_apply]
  congr 1

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan

/-- The point value of a raw answer: on input `UniqueGames.DKKMS.wirePair lower raw`, the first `lower.length` bits
after the two tag bits when both tag bits are `false`, and the zero word of length
`lower.length` otherwise. -/
def hsRawPointValueProgram (z : List Bool) : List Bool :=
  frontierHSRawPointValue (UniqueGames.DKKMS.wirePairPrefix z)
    (UniqueGames.DKKMS.wirePairSuffix z)

theorem hsRawPointValueProgram_eq (lower raw : List Bool) :
    hsRawPointValueProgram (UniqueGames.DKKMS.wirePair lower raw) =
      if (!raw.headD false && !(raw.drop 1).headD false)
      then (((raw.drop 1).drop 1).take lower.length)
      else List.replicate lower.length false := by
  simp only [hsRawPointValueProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]
  cases raw with
  | nil => simp [frontierHSRawPointValue, List.getD]
  | cons b bs =>
    cases bs with
    | nil => cases b <;> simp [frontierHSRawPointValue, List.getD]
    | cons c cs => cases b <;> cases c <;>
      simp [frontierHSRawPointValue, List.getD]

/-- Correctness of `hsRawPointValueProgram`: it decodes to `decodeHSPointValueRaw` of the same
answer. -/
theorem frontierHSRawPointValue_eq_legacy (lower raw : List Bool) :
    frontierHSRawPointValue lower raw = hsRawPointValueProgram (UniqueGames.DKKMS.wirePair lower raw) := by
  simp only [hsRawPointValueProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]

theorem hsRawPointValueProgram_reflect (lower : List Bool) (r d gridSize : ℕ)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (bits : Answer (hsAnswerBitBudget lower.length r d gridSize)) :
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    AdjoinRoot.mk (modulus lower)
      (decode (hsRawPointValueProgram (UniqueGames.DKKMS.wirePair lower (List.ofFn bits)))) =
      decodeHSPointValueRaw (AdjoinRoot (modulus lower))
        fieldBits r d gridSize bits := by
  classical
  let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  dsimp only
  have htag :
      (! (List.ofFn bits).headD false &&
        ! ((List.ofFn bits).drop 1).headD false) =
        hsFieldAnswerGuard
          (splitTape 2 (hsAnswerCoeffCount r d gridSize * lower.length) bits).1 := by
    have h0 := hsRawTag (hsAnswerCoeffCount r d gridSize) lower.length bits 0
    have h1 := hsRawTag (hsAnswerCoeffCount r d gridSize) lower.length bits 1
    have hhead0 (raw : List Bool) :
        raw.headD false = raw.getD 0 false := by
      cases raw <;> rfl
    have hhead1 (raw : List Bool) :
        (raw.drop 1).headD false = raw.getD 1 false := by
      cases raw with
      | nil => rfl
      | cons _ tail =>
          cases tail <;> rfl
    simp only [hsFieldAnswerGuard]
    rw [hhead0, hhead1]
    have h0' : (List.ofFn bits).getD 0 false =
        (splitTape 2 (hsAnswerCoeffCount r d gridSize * lower.length) bits).1 0 := by
      exact h0
    have h1' : (List.ofFn bits).getD 1 false =
        (splitTape 2 (hsAnswerCoeffCount r d gridSize * lower.length) bits).1 1 := by
      exact h1
    rw [h0', h1']
  have hslot :
      (((List.ofFn bits).drop 1).drop 1).take lower.length =
        List.ofFn ((answerFlatten (hsAnswerCoeffCount r d gridSize) lower.length).symm
          (splitTape 2 (hsAnswerCoeffCount r d gridSize * lower.length) bits).2
          (hsFieldAnswerSlot r d gridSize)) := by
    have hchunk := hsRawCoefficientChunk (hsAnswerCoeffCount r d gridSize)
      lower.length bits (hsFieldAnswerSlot r d gridSize)
    have hslotVal : (hsFieldAnswerSlot r d gridSize).val = 0 := rfl
    rw [hslotVal, zero_mul, Nat.add_zero] at hchunk
    simp only [List.drop_drop, Nat.reduceAdd]
    exact hchunk
  rw [hsRawPointValueProgram_eq, decodeHSPointValueRaw_eq, htag]
  split_ifs with hg
  · rw [hslot]
    rfl
  · rw [decode_zeroReplicate]
    simp

end BinaryPolynomial
end
end PCP.HarshaSudan
