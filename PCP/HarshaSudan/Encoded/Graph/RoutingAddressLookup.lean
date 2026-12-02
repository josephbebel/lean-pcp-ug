import PCP.HarshaSudan.Encoded.CNF.WordIndex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

/-!
# Reading a routing column at a cube address

A column of the tabulated Linial–Tarsi routing stores one bit per address of the Boolean cube, in
numeric order. `routingAddressLookup` reads a column at a big-endian address word, capping
the index by the column's length; addresses out of range read `false`
(`routingAddressLookup_getD`).
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

/-- The bit of `column` at the numeric value of the big-endian address word, or `[false]` if the
address is out of range. The input is `pair column address`. -/
def routingAddressLookup (z : List Bool) : List Bool :=
  let rows := wirePairPrefix z
  let word := wirePairSuffix z
  [(rows.drop (Cslib.BitString.boundedBinaryValue rows.length word)).headD false]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem routingAddressLookup_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {rows word : α → List Bool} (hr : ComputableInPolyTime rows enc encBits)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => routingAddressLookup (wirePair (rows a) (word a)))
      enc encBits := by
  have hi := bitsBoundedBinaryValueWithInput (length_bits.comp hr) hw
  have h := bitsHeadDWithInput (bitsDropWithInput hr hi) (const false)
  apply h.of_enc_eq
  intro a
  simp only [routingAddressLookup, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    encBool_apply, encBits_apply, Function.comp_def]

theorem routingAddressLookup_reflect (rows word : List Bool)
    (hindex : Cslib.BitString.binaryValue word < rows.length) :
    routingAddressLookup (wirePair rows word) =
      [(rows.drop (Cslib.BitString.binaryValue word)).headD false] := by
  simp only [routingAddressLookup, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Cslib.BitString.boundedBinaryValue_eq]
  rw [Nat.min_eq_right (Nat.le_of_lt hindex)]

/-- The lookup returns `rows.getD n false`, where `n` is the value of the big-endian address word;
in particular an out-of-range address reads `false`. -/
theorem routingAddressLookup_getD (rows word : List Bool) :
    routingAddressLookup (wirePair rows word) =
      [rows.getD (Cslib.BitString.binaryValue word) false] := by
  simp only [routingAddressLookup, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Cslib.BitString.boundedBinaryValue_eq]
  by_cases h : Cslib.BitString.binaryValue word < rows.length
  · rw [Nat.min_eq_right (Nat.le_of_lt h)]
    simp [List.getD, h]
  · rw [Nat.min_eq_left (by omega)]
    have hd : rows.drop rows.length = [] := List.drop_length
    rw [hd]
    simp [List.getD, h]

end
end PCP.HarshaSudan
