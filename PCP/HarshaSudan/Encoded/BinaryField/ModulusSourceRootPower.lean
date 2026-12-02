import PCP.HarshaSudan.Encoded.BinaryField.ModulusSource
import PCP.HarshaSudan.Encoded.BinaryField.RootPower
import UniqueGames.DKKMS.WirePair

/-!
# Powers of the root of the primitive modulus selected by the source

`encodedPrimitiveModulusSourceRootPower` computes, from the encoded 3SAT source and a unary
exponent `u`, the coefficient word of `X ^ u.length` modulo the primitive modulus that
`encodedPrimitiveModulusSourceSearch` selects from the source.
`encodedPrimitiveModulusSourceRootPower_reflect` identifies the output with the power of the
root in `AdjoinRoot` of that modulus.
-/

namespace PCP.HarshaSudan
section

open Polynomial
open UniqueGames.DKKMS

/-- Remove the last bit (the leading coefficient `1` of a monic modulus) from a word. -/
def stripMonicBit (word : List Bool) : List Bool :=
  word.reverse.tail.reverse

theorem stripMonicBit_primitiveModulusWord (e : ℕ) (bits : Fin e → Bool) :
    stripMonicBit (primitiveModulusWord e bits) = List.ofFn bits := by
  simp [stripMonicBit, primitiveModulusWord,
    List.reverse_append]

/-- Given `wirePair source exponent`, compute the coefficient word of `X ^ exponent.length` modulo the
primitive modulus selected from `source` by `encodedPrimitiveModulusSourceSearch`. -/
def encodedPrimitiveModulusSourceRootPower (C scale : ℕ) (input : List Bool) : List Bool :=
  let source := wirePairPrefix input
  let exponent := wirePairSuffix input
  let selected := encodedPrimitiveModulusSourceSearch C scale source
  PCP.HarshaSudan.BinaryPolynomial.frontierRootPowerWord (stripMonicBit selected) exponent.length

attribute [local irreducible] encodedPrimitiveModulusSourceSearch
  PCP.HarshaSudan.BinaryPolynomial.frontierRootPowerWord

/-- With `mm` and `e` given by the source parameter formulas, `0 < e` and
`2 ^ e ≤ 2 ^ (scale + 1) * L ^ scale` (where `L = ⌈log₂ (C · n)⌉` for the 3SAT size `n`): the
selected modulus is `primitiveModulusWord e bits` for some `bits`, and the output has length at
most `e` and decodes to `root ^ u.length` in `AdjoinRoot` of that modulus. -/
theorem encodedPrimitiveModulusSourceRootPower_reflect (C scale : ℕ)
    (z u : List Bool) (mm e : ℕ)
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
    ∃ bits : Fin e → Bool,
      encodedPrimitiveModulusSourceSearch C scale z = primitiveModulusWord e bits ∧
        (encodedPrimitiveModulusSourceRootPower C scale (wirePair z u)).length ≤ e ∧
        AdjoinRoot.mk (primitiveModulusCandidate e bits)
            (PCP.HarshaSudan.BinaryPolynomial.decode
              (encodedPrimitiveModulusSourceRootPower C scale (wirePair z u))) =
          (AdjoinRoot.root (primitiveModulusCandidate e bits)) ^ u.length := by
  have hsource := encodedPrimitiveModulusSourceSearch_reflect C scale z mm e hmm he
    hepos hroute
  obtain ⟨bits, hsearch, _, _, _, _, _⟩ := primitiveModulusSearch_spec e hepos
  have hselected : encodedPrimitiveModulusSourceSearch C scale z =
      primitiveModulusWord e bits := by
    rw [hsource, hsearch]
    rfl
  refine ⟨bits, hselected, ?_, ?_⟩
  · unfold encodedPrimitiveModulusSourceRootPower
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    rw [hselected, stripMonicBit_primitiveModulusWord]
    simpa using PCP.HarshaSudan.BinaryPolynomial.frontierRootPowerWord_length_le
      (List.ofFn bits) u.length
  ·
    unfold encodedPrimitiveModulusSourceRootPower
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    rw [hselected, stripMonicBit_primitiveModulusWord]
    rw [← PCP.HarshaSudan.modulus_ofFn_eq_candidate e bits]
    exact PCP.HarshaSudan.BinaryPolynomial.frontierRootPowerWord_reflect (List.ofFn bits) u.length

end
end PCP.HarshaSudan
