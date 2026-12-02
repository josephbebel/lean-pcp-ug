import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Unary decoding of bounded binary indices. -/

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- The value of a little-endian binary word, in unary, saturated at a cap: on input
`pair cap bits` the output is `min cap.length (Cslib.BitString.lsbValue bits)` ones
(`boundedIndexProgram_wirePair`). -/
def boundedIndexProgram (z : List Bool) : List Bool :=
  List.replicate
    (Cslib.BitString.boundedBinaryValue (wirePairPrefix z).length (wirePairSuffix z).reverse)
    true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem boundedIndexProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {cap bits : α → List Bool} (hc : ComputableInPolyTime cap enc encBits)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => boundedIndexProgram (wirePair (cap a) (bits a))) enc encBits := by
  have h := (bitsReplicate true).comp
    (bitsBoundedBinaryValueWithInput (length_bits.comp hc) (bitsReverse.comp hb))
  apply h.of_enc_eq
  intro a
  simp only [Function.comp_def, boundedIndexProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]

theorem boundedIndexProgram_wirePair (cap bits : List Bool) :
    boundedIndexProgram (wirePair cap bits) =
      List.replicate (min cap.length (Cslib.BitString.lsbValue bits)) true := by
  simp only [boundedIndexProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Cslib.BitString.boundedBinaryValue_eq, ← Cslib.BitString.lsbValue_eq_binaryValue_reverse]

end PCP.HarshaSudan
