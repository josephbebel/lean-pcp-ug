import PCP.HarshaSudan.Encoded.Graph.EmbeddedImage
import PCP.HarshaSudan.Encoded.Graph.FrontierAdvance
import PCP.HarshaSudan.BinaryField.ModulusCounter
import PCP.BenSassonSudan.Theorem9.CnfLayout
import UniqueGames.DKKMS.WirePair

/-!
# Advancing a graph candidate

`graphCandidateAdvanceProgram` moves a candidate vertex word of the Galois graph search to the
next one. The theorem `graphCandidateAdvanceProgram_reflect` shows that it encodes the
successor vertex.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS

/-- One step of the enumeration of candidate vertices `(w, j)` of the extended de Bruijn graph.
On `pair w (pair 0^j limit)` it increments the unary layer counter `j`; when `j + 1` reaches
`|limit|` it resets the layer to `[]` and replaces `w` by the next word of the binary counter
`primitiveModulusCounterNextWord`. -/
def graphCandidateAdvanceProgram (z : List Bool) : List Bool :=
  let word := wirePairPrefix z
  let layer := wirePairPrefix (wirePairSuffix z)
  let limit := wirePairSuffix (wirePairSuffix z)
  let nextLayer := false :: layer
  if limit.length ≤ nextLayer.length then
    wirePair (frontierCandidateNextWord word) []
  else
    wirePair word nextLayer

theorem frontierGraphCandidateAdvance_eq_legacy (word : List Bool) (j limit : ℕ) :
    let next := frontierGraphCandidateAdvance word j limit
    wirePair next.1 (List.replicate next.2 false) =
      graphCandidateAdvanceProgram (wirePair word (wirePair (List.replicate j false) (List.replicate limit false))) := by
  simp only [frontierGraphCandidateAdvance, graphCandidateAdvanceProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_cons,
    List.length_replicate]
  split
  · simp_all only [List.replicate_zero]
  · simp_all only [List.replicate_succ]


theorem wordOfNat_lowBits (n v : ℕ) :
    List.ofFn (PCP.BenSassonSudan.wordOfNat n v) =
      (Cslib.BitString.lowBits n v).reverse := by
  apply List.ext_getElem
  · simp [Cslib.BitString.lowBits]
  · intro j hj hk
    simp [PCP.BenSassonSudan.wordOfNat, Cslib.BitString.lowBits, List.getElem_reverse]

theorem binaryValue_wordOfNat (n w : ℕ) (hw : w < 2 ^ n) :
    Cslib.BitString.binaryValue (List.ofFn (PCP.BenSassonSudan.wordOfNat n w)) = w := by
  rw [wordOfNat_lowBits, ← Cslib.BitString.lsbValue_eq_binaryValue_reverse]
  exact Cslib.BitString.lsbValue_lowBits hw

/-- Below `2 ^ n`, the counter step `primitiveModulusCounterNextWord` sends the `n`-bit word of
`w` to the word of `w + 1`. -/
theorem graphCandidateWord_next (n w : ℕ) (hnext : w + 1 < 2 ^ n) :
    PCP.HarshaSudan.primitiveModulusCounterNextWord (List.ofFn (PCP.BenSassonSudan.wordOfNat n w)) =
      List.ofFn (PCP.BenSassonSudan.wordOfNat n (w + 1)) := by
  simp only [primitiveModulusCounterNextWord, frontierCandidateNextWord, List.length_ofFn,
    binaryValue_wordOfNat n w (by omega)]
  exact (wordOfNat_lowBits n (w + 1)).symm

/-- Correctness of `graphCandidateAdvanceProgram` with `5 * n` layers: from the candidate
`(w, j)` it moves to `(w, j + 1)` if `j + 1 < 5 * n`, and otherwise to `(w + 1, 0)` (the hypothesis
`hnext` says that `w + 1` is still an `n`-bit number in that case). -/
theorem graphCandidateAdvanceProgram_reflect (n w j : ℕ)
    (hnext : 5 * n ≤ j + 1 → w + 1 < 2 ^ n) :
    graphCandidateAdvanceProgram
      (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n w))
        (wirePair (List.replicate j false) (List.replicate (5 * n) false))) =
      if j + 1 < 5 * n then
        wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n w)) (List.replicate (j + 1) false)
      else wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n (w + 1))) [] := by
  simp only [graphCandidateAdvanceProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_cons, List.length_replicate]
  by_cases hj : j + 1 < 5 * n
  · simp only [hj, ite_true, ite_eq_right (Nat.not_le.mpr hj), List.replicate_succ]
  · rw [ite_eq_left (Nat.le_of_not_gt hj), ite_eq_right hj, frontierCandidateNextWord_eq_legacy,
      graphCandidateWord_next n w (hnext (Nat.le_of_not_gt hj))]


end BinaryPolynomial
end
end PCP.HarshaSudan
