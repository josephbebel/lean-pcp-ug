import PCP.HarshaSudan.Encoded.BinaryField.FrontierModulusSearch
import UniqueGames.DKKMS.WirePair

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Search for a primitive modulus from the unary degree and cap, then append its monic bit. -/
def encodedPrimitiveModulusSearch (z : List Bool) : List Bool :=
  frontierPrimitiveModulusSearch (wirePairPrefix z).length (wirePairSuffix z).length ++ [true]

theorem encodedPrimitiveModulusSearch_wirePair (degree cap : List Bool) :
    encodedPrimitiveModulusSearch (wirePair degree cap) =
      frontierPrimitiveModulusSearch degree.length cap.length ++ [true] := by
  simp only [encodedPrimitiveModulusSearch, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem encodedPrimitiveModulusSearch_length (degree cap : List Bool) :
    (encodedPrimitiveModulusSearch (wirePair degree cap)).length = degree.length + 1 := by
  simp [encodedPrimitiveModulusSearch_wirePair, frontierPrimitiveModulusSearch_length]

/-- The encoded scan returns the same word as the specification `primitiveModulusSearch`. -/
theorem encodedPrimitiveModulusSearch_reflect (degree cap : List Bool) (he : 0 < degree.length)
    (hcap : 2 ^ degree.length ≤ cap.length) :
    encodedPrimitiveModulusSearch (wirePair degree cap) =
      (primitiveModulusSearch degree.length).getD [] := by
  rw [encodedPrimitiveModulusSearch_wirePair]
  exact frontierPrimitiveModulusSearch_reflect degree.length cap.length he hcap

end PCP.HarshaSudan
