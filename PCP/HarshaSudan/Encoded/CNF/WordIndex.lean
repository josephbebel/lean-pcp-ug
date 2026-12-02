import PCP.HarshaSudan.Encoded.CNF.SourceCube
import PCP.HarshaSudan.Encoded.CNF.BoundedIndex
import PCP.BenSassonSudan.Routing.Address
import UniqueGames.DKKMS.WirePair
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Numeric indices of cube words

`boundedIndexProgram` decodes a little-endian binary word to its value in unary, saturated at a
cap, and `sourceWordIndexProgram` decodes a big-endian word of the source's routing cube to its
index `wnum`, with the cube size `sourceCubeProgram` as cap. `sourceWordRoutingProgram` and
`sourceWordInverseProgram` apply the source routing permutation and its inverse to a cube word.
The `_reflect` lemmas identify their values.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

theorem boundedIndexProgram_reflect (cap bits : List Bool) :
    boundedIndexProgram (wirePair cap bits) =
      List.replicate (min cap.length (Cslib.BitString.lsbValue bits)) true := by
  simp only [boundedIndexProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.lsbValue_eq_binaryValue_reverse]

/-- The unary index of a big-endian routing word, capped at the Frontier cube size. -/
def sourceWordIndexProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let cap := 2 ^ frontierSourceCubeDimension C scale source
  List.replicate (Cslib.BitString.boundedBinaryValue cap (wirePairSuffix z)) true

theorem sourceWordIndexProgram_reflect (C scale : ℕ) (source : List Bool)
    (word : Fin (sourceCubeDimension C scale source).length → Bool) :
    sourceWordIndexProgram C scale (wirePair source (List.ofFn word)) =
      List.replicate (PCP.BenSassonSudan.wnum word) true := by
  simp only [sourceWordIndexProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Cslib.BitString.boundedBinaryValue_eq,
    frontierSourceCubeDimension_eq_length, PCP.BenSassonSudan.binaryValue_ofFn_eq_wnum,
    Nat.min_eq_right (Nat.le_of_lt (PCP.BenSassonSudan.wnum_lt_two_pow word))]

/-- The source routing permutation `CnfAlloc.src` applied to the index of a cube word, on input
`pair source word`; the output is in unary. -/
def sourceWordRoutingProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  sourceRoutingProgram C scale (wirePair (wirePairPrefix z) (sourceWordIndexProgram C scale z))

/-- The inverse source routing permutation `CnfAlloc.srcInv` applied to the index of a cube word,
on input `pair source word`; the output is in unary. -/
def sourceWordInverseProgram (C scale : ℕ) (z : List Bool) : List Bool :=
  sourceInverseProgram C scale (wirePair (wirePairPrefix z) (sourceWordIndexProgram C scale z))

attribute [local irreducible] sourceRoutingProgram sourceInverseProgram sourceWordIndexProgram

theorem sourceWordRoutingProgram_reflect (C scale : ℕ) (source : List Bool)
    (word : Fin (sourceCubeDimension C scale source).length → Bool) :
    sourceWordRoutingProgram C scale (wirePair source (List.ofFn word)) =
      List.replicate (PCP.BenSassonSudan.CnfAlloc.src
        (frontierLayoutCNF source) (frontierSourceCubeDimension C scale source)
        (PCP.BenSassonSudan.wnum word)) true := by
  simp only [sourceWordRoutingProgram, wirePairPrefix_wirePair, sourceWordIndexProgram_reflect]
  unfold sourceRoutingProgram
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    frontierSourcePermutation_eq_layout]

theorem sourceWordInverseProgram_reflect (C scale : ℕ) (source : List Bool)
    (word : Fin (sourceCubeDimension C scale source).length → Bool) :
    sourceWordInverseProgram C scale (wirePair source (List.ofFn word)) =
      List.replicate (PCP.BenSassonSudan.CnfAlloc.srcInv
        (frontierLayoutCNF source) (frontierSourceCubeDimension C scale source)
        (PCP.BenSassonSudan.wnum word)) true := by
  simp only [sourceWordInverseProgram, wirePairPrefix_wirePair, sourceWordIndexProgram_reflect]
  unfold sourceInverseProgram
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    frontierSourceInverse_eq_layout]

end
end PCP.HarshaSudan
