import PCP.HarshaSudan.Encoded.BinaryField.ModulusSearch
import PCP.HarshaSudan.Encoded.SourceParameters
import PCP.HarshaSudan.Encoded.ThreeSATSourceCap
import PCP.DHK.FrontierThreeSAT

/-!
# Encoded source input for the primitive modulus search

From an encoded 3SAT instance `z` of size `n = threeSATSize (decode z)`, this file builds the input
`wirePair degree cap` of `encodedPrimitiveModulusSearch`: `degree` has length
`e = ⌈⌈log₂ (C·n)⌉ / mm⌉` with `mm = ⌈log₂ (C·n)⌉ / (scale · ⌈log₂ ⌈log₂ (C·n)⌉⌉)` (the dimension
`m = ε log n / log log n` of the proof of Lemma 4 of Harsha–Sudan, with `ε = 1/scale`), and `cap`
is long enough to cover all `2 ^ e` candidates.
`encodedPrimitiveModulusSourceSearch_reflect` shows that the composed program returns the first
primitive modulus of degree `e`.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS (wirePair wirePairPrefix wirePairSuffix
  wirePairPrefix_wirePair wirePairSuffix_wirePair)

/-- The input `wirePair degree cap` of the modulus search computed from the encoded instance `z`:
`degree` has the length `e` of `encodedPrimitiveModulusSourceInput_degree`, and `cap` is the padding
word of `sourceCapProgram`. -/
def encodedPrimitiveModulusSourceInput (C scale : ℕ) (z : List Bool) : List Bool :=
  wirePair (sourceEProgram C scale (sourceSizeRuler z)) (sourceCapProgram C scale z)

/-- The modulus search `encodedPrimitiveModulusSearch` run on the input computed from `z`. -/
def encodedPrimitiveModulusSourceSearch (C scale : ℕ) (z : List Bool) : List Bool :=
  encodedPrimitiveModulusSearch (UniqueGames.DKKMS.wirePair
    (sourceEProgram C scale (sourceSizeRuler z)) (sourceCapProgram C scale z))

/-- The degree word has length `e = ⌈⌈log₂ (C·n)⌉ / mm⌉`, the field exponent of Lemma 4. -/
theorem encodedPrimitiveModulusSourceInput_degree (C scale : ℕ) (z : List Bool)
    (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) + (mm - 1)) / mm) :
    (wirePairPrefix (encodedPrimitiveModulusSourceInput C scale z)).length = e := by
  simp only [encodedPrimitiveModulusSourceInput, wirePairPrefix_wirePair]
  rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, he]

/-- The cap covers all `2 ^ e` candidates whenever
`2 ^ e ≤ 2 ^ (scale + 1) · ⌈log₂ (C·n)⌉ ^ scale`. -/
theorem encodedPrimitiveModulusSourceInput_covers (C scale e : ℕ) (z : List Bool)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode z))) ^ scale) :
    2 ^ e ≤ (wirePairSuffix (encodedPrimitiveModulusSourceInput C scale z)).length := by
  simp only [encodedPrimitiveModulusSourceInput, wirePairSuffix_wirePair]
  exact sourceCapProgram_covers C scale e z hroute

/-- The composed program returns the same first primitive modulus as the specification
`primitiveModulusSearch e`, at the degree `e` of Lemma 4, provided `0 < e` and the cap bound of
`encodedPrimitiveModulusSourceInput_covers` holds. -/
theorem encodedPrimitiveModulusSourceSearch_reflect (C scale : ℕ) (z : List Bool)
    (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) + (mm - 1)) / mm)
    (hepos : 0 < e)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode z))) ^ scale) :
    encodedPrimitiveModulusSourceSearch C scale z =
      (primitiveModulusSearch e).getD [] := by
  have hdegree := encodedPrimitiveModulusSourceInput_degree C scale z mm e hmm he
  have hcap := encodedPrimitiveModulusSourceInput_covers C scale e z hroute
  have hd : (sourceEProgram C scale (sourceSizeRuler z)).length = e := by
    simpa [encodedPrimitiveModulusSourceInput] using hdegree
  have hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler z)).length ≤
      (sourceCapProgram C scale z).length := by
    rw [hd]
    simpa [encodedPrimitiveModulusSourceInput] using hcap
  change encodedPrimitiveModulusSearch
      (UniqueGames.DKKMS.wirePair
        (sourceEProgram C scale (sourceSizeRuler z)) (sourceCapProgram C scale z)) = _
  rw [encodedPrimitiveModulusSearch_reflect _ _ (by rw [hd]; exact hepos) hc]
  simp [hd]

end
end PCP.HarshaSudan
