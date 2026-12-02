import PCP.HarshaSudan.BinaryField.FrontierCounter

/-!
# Binary counter order on candidate moduli

The candidate enumeration `(boolFunIndex e).symm` splits off the last coordinate first, so the
index of a candidate coefficient word is its big-endian value. Incrementing the fixed-width word
(`primitiveModulusCounterNextWord`) steps from the candidate with index `i` to the one with index
`i + 1` (`primitiveModulusCounter_word`).
-/

namespace PCP.HarshaSudan

/-- The next fixed-width candidate in the primitive modulus enumeration. -/
def primitiveModulusCounterNextWord : List Bool → List Bool :=
  frontierCandidateNextWord

@[simp] theorem primitiveModulusCounterNextWord_length (word : List Bool) :
    (primitiveModulusCounterNextWord word).length = word.length :=
  frontierCandidateNextWord_length word

open Turing.MultiTapeTM in
theorem primitiveModulusCounterNextWord_computableInPolyTime :
    ComputableInPolyTime primitiveModulusCounterNextWord encBits encBits :=
  frontierCandidateNextWord_computableInPolyTime

/-- The successor moves from candidate index `i` to candidate index `i + 1`. -/
theorem primitiveModulusCounter_word (e : ℕ) (i j : Fin (2 ^ e))
    (hij : j.val = i.val + 1) :
    primitiveModulusCounterNextWord (List.ofFn ((boolFunIndex e).symm i)) =
      List.ofFn ((boolFunIndex e).symm j) :=
  frontierCandidateNextWord_index e i j hij

theorem frontierCandidateNextWord_eq_legacy (word : List Bool) :
    frontierCandidateNextWord word = primitiveModulusCounterNextWord word := rfl

end PCP.HarshaSudan
