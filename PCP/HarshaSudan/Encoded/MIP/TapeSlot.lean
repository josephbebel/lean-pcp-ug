import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import UniqueGames.DKKMS.WirePairReader

/-!
# Reading a coefficient word from the MIP random tape

`tapeFieldSlotProgram` reads the `j`-th `f`-bit word of a Boolean tape. On a tape
of `f q` bits it returns the word `mipTapeSlots f q R j` (`tapeFieldSlotProgram_reflect`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS

/-- Bits `j f, …, j f + f - 1` of the tape, on input `pair (unary f) (pair (unary j) tape)`. -/
def tapeFieldSlotProgram (z : List Bool) : List Bool :=
  let rest := wirePairSuffix z
  frontierFieldSlot (wirePairPrefix z).length (wirePairSuffix rest) (wirePairPrefix rest).length

theorem tapeFieldSlotProgram_eq_wire (z : List Bool) :
    tapeFieldSlotProgram z =
      ((wirePairSuffix (wirePairSuffix z)).drop
        ((wirePairPrefix (wirePairSuffix z)).length * (wirePairPrefix z).length)).take
          (wirePairPrefix z).length := by
  simp only [tapeFieldSlotProgram, frontierFieldSlot, Nat.mul_comm]

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem tapeFieldSlotProgram_computableInPolyTime :
    ComputableInPolyTime tapeFieldSlotProgram encBits encBits :=
  frontierFieldSlot_computableInPolyTime.comp
    ((length_bits.comp wirePairPrefix_computableInPolyTime).prod
      ((wirePairSuffix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime).prod
        (length_bits.comp (wirePairPrefix_computableInPolyTime.comp
          wirePairSuffix_computableInPolyTime))))

/-- On a tape of `f q` bits, `tapeFieldSlotProgram` returns the `j`-th word `mipTapeSlots f q R j`.
-/
theorem tapeFieldSlotProgram_reflect_wire {f q : ℕ}
    (R : RandTape (f * q)) (j : Fin q) :
    tapeFieldSlotProgram (wirePair (List.replicate f false)
      (wirePair (List.replicate j.val false) (List.ofFn R))) =
      List.ofFn (mipTapeSlots f q R j) := by
  simpa only [tapeFieldSlotProgram_eq_wire, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate,
    frontierFieldSlot, Nat.mul_comm f j.val] using frontierFieldSlot_reflect R j

end BinaryPolynomial
end
end PCP.HarshaSudan
